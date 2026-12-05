# Matching Doors

Lean formalisation of *When a Degree Buys Less: Matching Doors in a Two-Attribute Marriage Model*. Import `MatchingDoors` to load the project. The declarations below belong to the `MatchingDoors` namespace. The numerical calculations use Python's standard library. [Lean entry point](MatchingDoors.lean) · [Numerical script](numerics/report_numbers.py)

## Build and verification

Run these commands from the repository root with elan and Python 3 installed. The toolchain pins Lean 4.36.0, which includes Lake, leanexport and con-leche. The manifest pins mathlib v4.36.0 and its dependencies. [elan](https://github.com/leanprover/elan) · [Lean](https://github.com/leanprover/lean4) · [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) · [mathlib](https://github.com/leanprover-community/mathlib4) · [Python](https://www.python.org/)

~~~sh
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
lake --no-cache --wfail build
mkdir -p .lake/verification
MATCHING_DOORS_THEOREM_LIST=.lake/verification/theorems.txt lake env lean Audit.lean
python3 numerics/report_numbers.py
~~~

The audit checks the transitive axiom dependencies of each exported project theorem and definition. It reports the axioms actually used and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. To replay every audited theorem and its dependencies with the independent checker, run the following after the audit. [Audit.lean](Audit.lean) · [leanexport](https://github.com/leanprover/lean4export) · [con-leche](https://github.com/leanprover/con-leche)

~~~sh
python3 - <<'PY'
from pathlib import Path
import os
import subprocess

directory = Path(".lake/verification")
roots = (directory / "theorems.txt").read_text().splitlines()
with (directory / "proofs.ndjson").open("wb") as stream:
    subprocess.run(
        ["lake", "env", "leanexport", "MatchingDoors", "--", *roots],
        env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"},
        stdout=stream,
        check=True,
    )
PY
lake env con-leche --verified --jobs=8 .lake/verification/proofs.ndjson
~~~

## Results in the report

An Ace has education only. An Heir has family background only. The education price is $a$ and the background price is $b$. $X$ is the share of Ace–Heir couples among all couples. A meeting probability conditions on the two types meeting.

| Report | Result | Lean entry points |
| --- | --- | --- |
| Proposition 1 · B.1 | Under the selection and tie-breaking rules, the equilibrium is unique. The man and woman both vote yes exactly when the centered spark reaches their absolute value gap. Off-diagonal final shares equal first-round shares. | `twoSided_marriage_iff`, `existsUnique_twoSidedEquilibrium`, `selected_equilibrium_distribution` in [Model](MatchingDoors/Model.lean) · `admissible_marriage_iff` in [Equilibrium](MatchingDoors/Equilibrium.lean) · `final_off_diagonal` in [Market](MatchingDoors/Market.lean) |
| Proposition 2 · §4.1 · B.2 | (i) As $a$ falls, $X$ strictly rises above $b$ and strictly falls below $b$, with its unique peak at $b$. (ii) The Ace's vote binds above $b$ and the Heir's below $b$. (iii) Reflected prices give the same share. | (i) `exchange_monotonicity_of_density`, `exchange_peak_of_density` in [PriceRange](MatchingDoors/PriceRange.lean) · (ii) `ace_heir_binding_vote` in [Model](MatchingDoors/Model.lean) · (iii) `exchange_symmetric` in [Market](MatchingDoors/Market.lean), `feasible_reflected_prices` in [PriceRange](MatchingDoors/PriceRange.lean) |
| Appendix B.2 | With price-dependent shares, one-sided log derivatives give the strict local peak test. At equality, schedules with the same value and first derivative can give different outcomes. | `hasDerivWithinAt_log_exchange_crossing`, `isLocalMax_exchange_iff_of_abs_ne` in [VaryingShares](MatchingDoors/VaryingShares.lean) · [ShareExamples](MatchingDoors/ShareExamples.lean) |
| Proposition 3 · §4.2 · B.3 | (i) A lower $a$ strictly lowers the exchange ratio below $b$. (ii) Above $b$ the hazard comparison gives the sign. A strictly increasing hazard makes $X$ rise and the ratio fall as $a$ falls. The standard normal hazard is strictly increasing. | `ratio_below_on_report_support`, `exchange_rises_ratio_falls` in [LinearResults](MatchingDoors/LinearResults.lean) · `tail_ratio_above_of_hazard_order` in [HazardOrder](MatchingDoors/HazardOrder.lean) · `strictMono_normalHazard` in [NormalHazard](MatchingDoors/NormalHazard.lean) |
| Proposition 4 · §4.3 · B.4 | (i) With positive type shares, the observed same-background share $1-M_o$ strictly falls as $a$ falls above $b$. (ii) Below $b$ the density ratio and the type-share odds determine the sign. | (i) `strictMonoOn_sameOriginShare_of_density` in [PriceRange](MatchingDoors/PriceRange.lean) · (ii) `same_origin_below_rate_iff` in [LinearResults](MatchingDoors/LinearResults.lean) |
| Proposition 5 · §4.4 · B.5 | (i) The higher contributor holds the veto. (ii) The peak and lower branch require only strict increase of $u$, given strictly decreasing survival. (iii) Both strict marginal-utility comparisons give strict, opposite derivative signs. FGK's A1 with strict concavity is sufficient for the upper-branch result. Positive affine utility recovers the linear case. | (i) `utility_individual_veto` in [UtilityEquilibrium](MatchingDoors/UtilityEquilibrium.lean) · (ii) `utility_peak`, `utility_below` in [Utility](MatchingDoors/Utility.lean) · (iii) `utility_exchange_deriv_neg_iff`, `utility_exchange_deriv_pos_of_lt`, and the sufficient case `strictAntiOn_utility_exchange_above` in [GeneralResults](MatchingDoors/GeneralResults.lean) · `affine_utility_cutoff` in [Extensions](MatchingDoors/Extensions.lean) |
| Proposition 6 · §4.4 · B.5 | Under concavity and FGK's A1, the exchange ratio strictly falls as $a$ falls below $b$. A continuous, strictly increasing hazard gives a uniform interval of small CRRA curvature above $b$. | `strictMonoOn_utilityRatio_below` in [GeneralResults](MatchingDoors/GeneralResults.lean) · `exists_small_curvature_of_density` in [SmallCurvature](MatchingDoors/SmallCurvature.lean) |
| §4.4 · B.5, high income | For each fixed $0\leq\gamma<1$, sufficiently high base income gives strict increase of the ratio in $a$ on $[b,3b]$ for a normal spark. The capped curvature bound tends to one. | `eventually_strictMonoOn_crraUtilityRatio`, `tendsto_cappedCRRACutoff_atTop` in [CutoffLimit](MatchingDoors/CutoffLimit.lean) |
| Conjecture 1 · §4.5 · B.6 | General equilibrium claim: **statement only; not proved**. B.6(i) proves that the Ace-man/Heir-woman cutoff is positive. B.6(ii) proves the conjectured direction in any equilibrium in which no Heir man and no Ace woman is left over. | `GenderConjecture` in [GenderEquilibrium](MatchingDoors/GenderEquilibrium.lean) · `gender_ace_heir_cutoff_pos_of_density`, `gender_first_round_direction_of_no_left`, `genderDirectionalClaim_of_no_left` in [GenderSorting](MatchingDoors/GenderSorting.lean) |
| §3.4 and B.3 · Additional result related to §4.6 | In §3.4 and B.3, the exchange ratio equals the observed-to-random odds ratio in Schwartz, Zeng and Xie's test 3. Comparing the Both–Heir and Both–Ace rates also identifies the price ordering in the linear benchmark (related to §4.6, not stated in the report). | `szxOdds_eq_coupleShares`, `szx_test_three` (test 3) and `observedPairRate_identifies_prices` (price ordering) in [Identities](MatchingDoors/Identities.lean) |

In Proposition 2(iii), the formula is symmetric at $b-d$ and $b+d$. For $d\geq0$, both prices are feasible exactly when $d\leq\min(b,\bar a-b)$. [PriceRange](MatchingDoors/PriceRange.lean)

The additional result related to §4.6, not stated in the report, uses two final marriage shares. Dividing each by its random-meeting share gives $S(a)$ for Both–Heir and $S(b)$ for Both–Ace. Since $S$ is strictly decreasing on the relevant interval, the first rate is lower exactly when $a>b$. [Identities](MatchingDoors/Identities.lean)

Lean verifies the rounding intervals for Table 1 at seven prices and for all five series in Figure 2 at 31 plotted prices each. The exchange-share entries are `Numerics.table1Exchange_rounds` and `Numerics.fig2Exchange_rounds`. For selected examples, `log_X_a_3_4` bounds the B.5 log-utility exchange share, `gender_example_acceptance` bounds the B.6 acceptance probabilities under own-type expectations, and `GenderExample.equal_shares_equilibrium` gives the reported cutoffs and share bounds at an equilibrium of the equal-share example. [Numerics](MatchingDoors/Numerics.lean) · [Illustrations](MatchingDoors/Illustrations.lean) · [GenderExample](MatchingDoors/GenderExample.lean)

## Price-dependent type shares

Write $\Pi(a)=p_{10}(a)p_{01}(a)$. At $a=b$, the left derivative of $\log X$ is $\Pi'(b)/\Pi(b)+h(0)$ and the right derivative is $\Pi'(b)/\Pi(b)-h(0)$. A strict local maximum follows if the absolute log derivative of $\Pi$ is less than $h(0)$. A strict reverse inequality rules out a local maximum. The equality examples use the same Laplace spark. [VaryingShares](MatchingDoors/VaryingShares.lean) · [ShareExamples](MatchingDoors/ShareExamples.lean)

## Curvature and base income

For $b=0.5$, a standard normal spark and $a\in[b,3b]$, Lean proves the inclusive bounds below for the capped curvature cutoff. The last column gives the paper's numerical estimates, computed at curvature steps of 0.002 and printed to two decimal places. [Lower bounds](MatchingDoors/CurvatureLowerBounds.lean) · [Upper bounds](MatchingDoors/CurvatureBounds.lean) · [Calculation D2](numerics/report_numbers.py)

| Base income $w_0$ | Lean-proved interval | Paper's grid estimate |
| ---: | :---: | ---: |
| 0.10 | [0.30, 0.392] | 0.39 |
| 0.25 | [0.35, 0.436] | 0.43 |
| 0.50 | [0.40, 0.486] | 0.48 |
| 1 | [0.45, 0.540] | 0.54 |
| 2 | [0.50, 0.610] | 0.61 |
| 5 | [0.55, 0.706] | 0.70 |

The bounds give four strict comparisons of cutoffs as base income increases: $0.1$ to $0.5$, $0.25$ to $1$, $0.5$ to $2$, and $1$ to $5$. Monotonicity between arbitrary finite incomes remains open. The high-income proof gives the uniform derivative bound for $w_0\geq\max(2b,1/2)$ and an eventual strict sign for each fixed $\gamma<1$ in the model's curvature range. Lean also proves the example in which the direction changes twice as curvature increases. [CurvatureLowerBounds](MatchingDoors/CurvatureLowerBounds.lean) · [CutoffLimit](MatchingDoors/CutoffLimit.lean) · [CurvatureReentry](MatchingDoors/CurvatureReentry.lean)

## Sex-specific background prices

With $0\leq b_F<a<b_M$ and own-type expectations, both partners in a Heir-man/Ace-woman meeting vote yes on an interval below the mean spark, while both partners in an Ace-man/Heir-woman meeting vote no. Under the condition in B.6(ii), the first pair's cutoff equals $\max(b_F-a,a-b_M)<0$. In the equal-share normal example, `GenderExample.equal_shares_reversal` proves that the first pair is more frequent in round one and the second pair is more frequent across both rounds. [GenderSorting](MatchingDoors/GenderSorting.lean) · [GenderExample](MatchingDoors/GenderExample.lean)

## Numerical results without Lean proofs

| Report | Computation | Output in the numerical script |
| --- | --- | --- |
| B.5, uncapped cutoff | With $b=0.5$ and spark standard deviation 0.1, the estimated cutoff falls from 1.29 at $w_0=10$ to 1.16 at $w_0=1000$. | D7 |
| B.5, capped cutoff | Across 30 price and volatility settings, the estimated cutoff is nondecreasing at 25 sampled incomes per setting. | D8 |
| B.5, finite high incomes | At $w_0=20,1000,10^6$, the estimates round to 0.80, 0.89 and 0.94. | D10 |
| B.6, random search | Of 10,000 draws, 9,990 converged. The predicted first-round ordering holds in all 9,990. | E4, E6 |
| B.6, parameter grid | All 3,416 points converged and had the stated first-round ordering. The grid includes prices outside the conjecture's range. | E3 |
| B.6, example outside the conjecture | At $a=5$, $b_M=0.5$, $b_F=0$, the Heir-man/Ace-woman cutoff is 4.500 and the Ace-man/Heir-woman cutoff is 4.472. | E5 |

The output labels refer to `python3 numerics/report_numbers.py`. Appendix B.7 compares published cohort estimates. [Numerical script](numerics/report_numbers.py)
