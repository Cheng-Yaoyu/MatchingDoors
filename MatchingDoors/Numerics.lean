module

public import MatchingDoors.Intervals
public import MatchingDoors.Accounting
public import Mathlib.Tactic.NormNum

/-! # Numerical certificates for Figure 2 and Tables 1 and 2

Data are listed in the report's order, with prices descending. Each displayed
value has a strict half-unit rounding certificate at its own decimal precision.
The evaluator uses rational arithmetic, and the certificates are checked by the
kernel through `decide`.
-/

@[expose] public section

namespace MatchingDoors.Numerics

open MatchingDoors.NormalBounds

structure Shares where
  p11 : ℚ
  p10 : ℚ
  p01 : ℚ
  p00 : ℚ

def Shares.asFunction (p : Shares) (i : Kind) : ℝ :=
  match i with
  | (true, true) => p.p11
  | (true, false) => p.p10
  | (false, true) => p.p01
  | (false, false) => p.p00

def equalShares : Shares := ⟨0.25, 0.25, 0.25, 0.25⟩
def alignedShares : Shares := ⟨0.35, 0.15, 0.15, 0.35⟩
def crossedShares : Shares := ⟨0.10, 0.40, 0.40, 0.10⟩

def b : ℚ := 1/2

inductive Metric
  | exchangePct | diagonalPct | exchangeRatio | sameOriginPct | mixedEducationPct | theta

def mixedExpression (k : ℚ) (p : Shares) (t a : ℚ) : Quantity :=
  .scale 2 (.add (.add (.scale k (.survival t))
    (.scale (p.p11 * p.p00) (.survival (a+b))))
    (.scale (p.p10 * p.p01) (.survival |a-b|)))

def expression (m : Metric) (p : Shares) (a : ℚ) : Quantity :=
  match m with
  | .exchangePct => .scale 100 (.scale (2 * (p.p10 * p.p01)) (.survival |a-b|))
  | .diagonalPct => .scale 100 (.scale (2 * (p.p11 * p.p00)) (.survival (a+b)))
  | .exchangeRatio => .div (.survival |a-b|) (.survival (a+b))
  | .sameOriginPct => .scale 100
      (.sub (.number 1) (mixedExpression (p.p11 * p.p10 + p.p01 * p.p00) p b a))
  | .mixedEducationPct => .scale 100
      (mixedExpression (p.p11 * p.p01 + p.p10 * p.p00) p a a)
  | .theta => .div (.number (p.p11 * p.p00)) (.number (p.p10 * p.p01))

/-- The report's model quantities, with percentages expressed on a 0 to 100 scale. -/
noncomputable def model (m : Metric) (p : Shares) (a : ℝ) : ℝ :=
  let s := p.asFunction
  match m with
  | .exchangePct => 100 * exchange (s (true, false) * s (false, true)) normalTail a b
  | .diagonalPct => 100 * (2 * (s (true, true) * s (false, false)) * normalTail (a+b))
  | .exchangeRatio => ratio normalTail a b
  | .sameOriginPct => 100 * (1 -
      mixed (s (true, true) * s (true, false) + s (false, true) * s (false, false))
        (s (true, true) * s (false, false)) (s (true, false) * s (false, true)) normalTail b a b)
  | .mixedEducationPct => 100 *
      mixed (s (true, true) * s (false, true) + s (true, false) * s (false, false))
        (s (true, true) * s (false, false)) (s (true, false) * s (false, true)) normalTail a a b
  | .theta => (s (true, true) * s (false, false)) / (s (true, false) * s (false, true))

theorem exchange_model_cells (p : Shares) (a : ℝ) :
    model .exchangePct p a = 100 *
      (finalMass p.asFunction (value a b) normalTail ace heir +
       finalMass p.asFunction (value a b) normalTail heir ace) := by
  rw [exchange_eq_cells]
  rfl

theorem diagonal_model_cells (p : Shares) {a : ℝ} (ha : 0 ≤ a) :
    model .diagonalPct p a = 100 *
      (finalMass p.asFunction (value a b) normalTail both neither +
       finalMass p.asFunction (value a b) normalTail neither both) := by
  rw [final_off_diagonal _ _ _ (by decide : both ≠ neither)]
  have hb : (0 : ℝ) ≤ (b : ℝ) := by norm_num [b]
  simp only [model, value, both, neither, ite_true, Bool.false_eq_true, ite_false, add_zero,
    sub_zero, abs_of_nonneg (add_nonneg ha hb)]
  ring

theorem origin_model_cells (p : Shares) {a : ℝ} (ha : 0 ≤ a) :
    model .sameOriginPct p a = 100 *
      (1 - mixedShare Prod.snd p.asFunction (value a b) normalTail) := by
  rw [mixed_origin _ _ ha (by norm_num [b])]
  rfl

theorem education_model_cells (p : Shares) {a : ℝ} (ha : 0 ≤ a) :
    model .mixedEducationPct p a = 100 *
      mixedShare Prod.fst p.asFunction (value a b) normalTail := by
  rw [mixed_education _ _ ha (by norm_num [b])]
  rfl

theorem expression_real (m : Metric) (p : Shares) (a : ℚ) :
    (expression m p a).real = model m p a := by
  cases m <;>
    simp only [expression, model, mixedExpression, Quantity.real,
      Shares.asFunction, exchange, mixed, ratio] <;>
    push_cast <;> norm_num

structure ReportRow where
  metric : Metric
  shares : Shares
  halfUnit : ℚ
  points : List (ℚ × ℚ)

def checkPoint (r : ReportRow) (pt : ℚ × ℚ) : Bool :=
  let e := expression r.metric r.shares pt.1
  e.valid && decide (pt.2 - r.halfUnit < e.bounds.lo ∧
    e.bounds.hi < pt.2 + r.halfUnit)

def ReportRow.checked (r : ReportRow) : Bool := r.points.all (checkPoint r)

def ReportRow.Rounds (r : ReportRow) : Prop :=
  ∀ pt ∈ r.points,
    ((pt.2 - r.halfUnit : ℚ) : ℝ) < model r.metric r.shares pt.1 ∧
    model r.metric r.shares pt.1 < ((pt.2 + r.halfUnit : ℚ) : ℝ)

theorem ReportRow.sound {r : ReportRow} (h : r.checked = true) : r.Rounds := by
  intro pt hm
  have hp := List.all_eq_true.mp h pt hm
  simp only [checkPoint, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hb := Quantity.sound _ hp.1
  rw [expression_real] at hb
  exact ⟨(Rat.cast_lt.mpr hp.2.1).trans_le hb.1,
    hb.2.trans_lt (Rat.cast_lt.mpr hp.2.2)⟩

def figurePriceGrid : List ℚ :=
  [1.5, 1.45, 1.4, 1.35, 1.3, 1.25, 1.2, 1.15, 1.1, 1.05, 1, 0.95, 0.9,
   0.85, 0.8, 0.75, 0.7, 0.65, 0.6, 0.55, 0.5, 0.45, 0.4, 0.35, 0.3, 0.25,
   0.2, 0.15, 0.1, 0.05, 0]

def tableOnePrices : List ℚ := [1.50, 1.25, 1.00, 0.75, 0.50, 0.25, 0]
def tableTwoPrices : List ℚ := [1.50, 0.50, 0]

def reportRow (m : Metric) (p : Shares) (halfUnit : ℚ)
    (prices values : List ℚ) : ReportRow :=
  ⟨m, p, halfUnit, prices.zip values⟩

def fig2Exchange : ReportRow :=
  reportRow .exchangePct equalShares 0.0005 figurePriceGrid
    [1.983, 2.138, 2.301, 2.471, 2.648, 2.833, 3.025, 3.223, 3.428, 3.639, 3.857, 4.079, 4.307,
     4.540, 4.776, 5.016, 5.259, 5.505, 5.752, 6.001, 6.250, 6.001, 5.752, 5.505, 5.259, 5.016,
     4.776, 4.540, 4.307, 4.079, 3.857]

def fig2Diagonal : ReportRow :=
  reportRow .diagonalPct equalShares 0.0005 figurePriceGrid
    [0.284, 0.320, 0.359, 0.402, 0.449, 0.501, 0.557, 0.618, 0.685, 0.757, 0.835, 0.919, 1.009,
     1.106, 1.210, 1.321, 1.438, 1.563, 1.696, 1.836, 1.983, 2.138, 2.301, 2.471, 2.648, 2.833,
     3.025, 3.223, 3.428, 3.639, 3.857]

def fig2Ratio : ReportRow :=
  reportRow .exchangeRatio equalShares 0.0005 figurePriceGrid
    [6.974, 6.685, 6.410, 6.147, 5.896, 5.657, 5.429, 5.212, 5.005, 4.807, 4.618, 4.438, 4.267,
     4.103, 3.947, 3.798, 3.656, 3.521, 3.392, 3.269, 3.151, 2.806, 2.500, 2.228, 1.986, 1.771,
     1.579, 1.408, 1.256, 1.121, 1.000]

def fig2EqualOrigin : ReportRow :=
  reportRow .sameOriginPct equalShares 0.005 figurePriceGrid
    [90.02, 89.83, 89.63, 89.41, 89.19, 88.95, 88.70, 88.45, 88.17, 87.89, 87.59, 87.29, 86.97,
     86.64, 86.30, 85.95, 85.59, 85.22, 84.84, 84.45, 84.05, 84.15, 84.23, 84.31, 84.38, 84.44,
     84.49, 84.52, 84.55, 84.57, 84.57]

def fig2AlignedOrigin : ReportRow :=
  reportRow .sameOriginPct alignedShares 0.005 figurePriceGrid
    [92.25, 92.12, 91.99, 91.84, 91.69, 91.52, 91.34, 91.15, 90.94, 90.73, 90.50, 90.25, 89.99,
     89.72, 89.43, 89.13, 88.81, 88.47, 88.13, 87.76, 87.38, 87.17, 86.94, 86.70, 86.44, 86.16,
     85.87, 85.57, 85.25, 84.92, 84.57]

def table1Exchange : ReportRow :=
  reportRow .exchangePct equalShares 0.005 tableOnePrices
    [1.98, 2.83, 3.86, 5.02, 6.25, 5.02, 3.86]

def table1Diagonal : ReportRow :=
  reportRow .diagonalPct equalShares 0.005 tableOnePrices
    [0.28, 0.50, 0.84, 1.32, 1.98, 2.83, 3.86]

def table1Ratio : ReportRow :=
  reportRow .exchangeRatio equalShares 0.005 tableOnePrices
    [6.97, 5.66, 4.62, 3.80, 3.15, 1.77, 1.00]

def table1EqualOrigin : ReportRow :=
  reportRow .sameOriginPct equalShares 0.05 tableOnePrices
    [90.0, 89.0, 87.6, 85.9, 84.1, 84.4, 84.6]

def table1AlignedOrigin : ReportRow :=
  reportRow .sameOriginPct alignedShares 0.05 tableOnePrices
    [92.2, 91.5, 90.5, 89.1, 87.4, 86.2, 84.6]

def table2EqualTheta : ReportRow :=
  reportRow .theta equalShares 0.005 [0]
    [1]

def table2EqualOrigin : ReportRow :=
  reportRow .sameOriginPct equalShares 0.05 tableTwoPrices
    [90.0, 84.1, 84.6]

def table2EqualEducation : ReportRow :=
  reportRow .mixedEducationPct equalShares 0.05 tableTwoPrices
    [3.9, 15.9, 20.2]

def table2AlignedTheta : ReportRow :=
  reportRow .theta alignedShares 0.005 [0]
    [5.44]

def table2AlignedOrigin : ReportRow :=
  reportRow .sameOriginPct alignedShares 0.05 tableTwoPrices
    [92.2, 87.4, 84.6]

def table2AlignedEducation : ReportRow :=
  reportRow .mixedEducationPct alignedShares 0.05 tableTwoPrices
    [2.7, 12.6, 19.4]

def table2CrossedTheta : ReportRow :=
  reportRow .theta crossedShares 0.00005 [0]
    [0.0625]

def table2CrossedOrigin : ReportRow :=
  reportRow .sameOriginPct crossedShares 0.05 tableTwoPrices
    [89.9, 78.7, 84.6]

def table2CrossedEducation : ReportRow :=
  reportRow .mixedEducationPct crossedShares 0.05 tableTwoPrices
    [6.2, 21.3, 18.5]

/-- The veto is assigned to the partner with the larger acceptance threshold. -/
inductive Veto
  | ace | heir | neither
  deriving DecidableEq

def Veto.correct (a : ℚ) : Veto → Prop
  | .ace => b < a
  | .heir => a < b
  | .neither => a = b

instance (a : ℚ) (v : Veto) : Decidable (v.correct a) := by
  cases v <;> unfold Veto.correct <;> infer_instance

theorem Veto.thresholds {a : ℚ} {v : Veto} (h : v.correct a) :
    match v with
    | .ace => (b : ℝ) - a < (a : ℝ) - b
    | .heir => (a : ℝ) - b < (b : ℝ) - a
    | .neither => (a : ℝ) - b = (b : ℝ) - a := by
  cases v
  · have h' : (b : ℝ) < (a : ℝ) := Rat.cast_lt.mpr h
    change (b : ℝ) - a < (a : ℝ) - b
    linarith
  · have h' : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr h
    change (a : ℝ) - b < (b : ℝ) - a
    linarith
  · have h' : (a : ℝ) = (b : ℝ) := congrArg Rat.cast h
    change (a : ℝ) - b = (b : ℝ) - a
    rw [h']

def tableOneVeto : List (ℚ × Veto) :=
  tableOnePrices.zip [.ace, .ace, .ace, .ace, .neither, .heir, .heir]

theorem tableOneVeto_correct :
    ∀ pt ∈ tableOneVeto, pt.2.correct pt.1 := by decide +kernel

theorem tableTwoTheta_exact :
    model .theta equalShares 0 = 1 ∧ model .theta crossedShares 0 = 0.0625 := by
  norm_num [model, Shares.asFunction, equalShares, crossedShares]

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem fig2Exchange_rounds : fig2Exchange.Rounds := ReportRow.sound (by decide +kernel)

theorem fig2Diagonal_rounds : fig2Diagonal.Rounds := ReportRow.sound (by decide +kernel)

theorem fig2Ratio_rounds : fig2Ratio.Rounds := ReportRow.sound (by decide +kernel)

theorem fig2EqualOrigin_rounds : fig2EqualOrigin.Rounds := ReportRow.sound (by decide +kernel)

theorem fig2AlignedOrigin_rounds : fig2AlignedOrigin.Rounds := ReportRow.sound (by decide +kernel)

theorem table1Exchange_rounds : table1Exchange.Rounds := ReportRow.sound (by decide +kernel)

theorem table1Diagonal_rounds : table1Diagonal.Rounds := ReportRow.sound (by decide +kernel)

theorem table1Ratio_rounds : table1Ratio.Rounds := ReportRow.sound (by decide +kernel)

theorem table1EqualOrigin_rounds : table1EqualOrigin.Rounds := ReportRow.sound (by decide +kernel)

theorem table1AlignedOrigin_rounds : table1AlignedOrigin.Rounds := ReportRow.sound (by decide +kernel)

theorem table2EqualTheta_rounds : table2EqualTheta.Rounds := ReportRow.sound (by decide +kernel)

theorem table2EqualOrigin_rounds : table2EqualOrigin.Rounds := ReportRow.sound (by decide +kernel)

theorem table2EqualEducation_rounds : table2EqualEducation.Rounds := ReportRow.sound (by decide +kernel)

theorem table2AlignedTheta_rounds : table2AlignedTheta.Rounds := ReportRow.sound (by decide +kernel)

theorem table2AlignedOrigin_rounds : table2AlignedOrigin.Rounds := ReportRow.sound (by decide +kernel)

theorem table2AlignedEducation_rounds : table2AlignedEducation.Rounds := ReportRow.sound (by decide +kernel)

theorem table2CrossedTheta_rounds : table2CrossedTheta.Rounds := ReportRow.sound (by decide +kernel)

theorem table2CrossedOrigin_rounds : table2CrossedOrigin.Rounds := ReportRow.sound (by decide +kernel)

theorem table2CrossedEducation_rounds : table2CrossedEducation.Rounds := ReportRow.sound (by decide +kernel)

theorem figureTwo_pointCounts :
    [fig2Exchange, fig2Diagonal, fig2Ratio, fig2EqualOrigin, fig2AlignedOrigin].map
      (fun r => r.points.length) = [31, 31, 31, 31, 31] := by decide +kernel

theorem tableOne_pointCounts :
    [table1Exchange, table1Diagonal, table1Ratio, table1EqualOrigin, table1AlignedOrigin].map
      (fun r => r.points.length) = [7, 7, 7, 7, 7] ∧ tableOneVeto.length = 7 := by decide +kernel

theorem tableTwo_pointCounts :
    [table2EqualTheta, table2EqualOrigin, table2EqualEducation,
     table2AlignedTheta, table2AlignedOrigin, table2AlignedEducation,
     table2CrossedTheta, table2CrossedOrigin, table2CrossedEducation].map
      (fun r => r.points.length) = [1, 3, 3, 1, 3, 3, 1, 3, 3] := by decide +kernel

end MatchingDoors.Numerics
