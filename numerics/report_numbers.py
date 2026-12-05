"""Numerical results for When a Degree Buys Less.

The calculations cover Table 1, Figure 2, and the model examples in Appendix B.
Model (linear benchmark).  Types (e,o) in {0,1}^2, value v = a*e + b*o.  A pair that
meets in round 1 marries iff q - mu >= |v_i - v_j|;  S(x) = Pr(q - mu >= x),
f = density of q - mu, h = f/S.  Everyone left marries own type in round 2.
Shares are listed in the order (p11, p10, p01, p00) = (Both, Ace, Heir, Neither).

Run:  python3 numerics/report_numbers.py      (standard library only)
"""
import math
import random

# ---------------------------------------------------------------------------
# Distributions of q - mu: each returns (S, f) as functions of x
# ---------------------------------------------------------------------------

def normal(sd=1.0):
    S = lambda x: 0.5 * math.erfc(x / (sd * math.sqrt(2)))
    f = lambda x: math.exp(-0.5 * (x / sd) ** 2) / (sd * math.sqrt(2 * math.pi))
    return S, f

def logistic(s=1.0):
    S = lambda x: 1.0 / (1.0 + math.exp(x / s))
    f = lambda x: math.exp(x / s) / (s * (1.0 + math.exp(x / s)) ** 2)
    return S, f

def laplace(s=1.0):
    # symmetric; exponential upper tail with rate 1/s (constant hazard for x >= 0)
    S = lambda x: 0.5 * math.exp(-x / s) if x >= 0 else 1 - 0.5 * math.exp(x / s)
    f = lambda x: 0.5 * math.exp(-abs(x) / s) / s
    return S, f

def lomax_q(shape=3.0, scale=2.0):
    # q itself ~ Lomax(shape, scale) >= 0, mean mu = scale/(shape-1); returns S, f of q - mu
    mu = scale / (shape - 1)
    S = lambda x: (1 + max(x + mu, 0) / scale) ** (-shape)
    f = lambda x: (shape / scale) * (1 + (x + mu) / scale) ** (-shape - 1) if x + mu >= 0 else 0.0
    return S, f

def gumbel(beta=1.0):
    # right-skewed Gumbel(max) centred at its mean (Euler gamma * beta); increasing hazard
    g = 0.5772156649015329 * beta
    F = lambda x: math.exp(-math.exp(-(x + g) / beta))
    S = lambda x: 1 - F(x)
    f = lambda x: (1 / beta) * math.exp(-(x + g) / beta) * F(x)
    return S, f

EQUAL = (0.25, 0.25, 0.25, 0.25)
POS = (0.35, 0.15, 0.15, 0.35)   # attributes positively associated
NEG = (0.10, 0.40, 0.40, 0.10)   # attributes negatively associated

# ---------------------------------------------------------------------------
# Objects of study
# ---------------------------------------------------------------------------

def X(S, a, b, p=EQUAL):          # Ace-Heir couples, share of all couples
    return 2 * p[1] * p[2] * S(abs(a - b))

def D(S, a, b, p=EQUAL):          # Both-Neither couples
    return 2 * p[0] * p[3] * S(a + b)

def rho(S, a, b):                 # exchange ratio, per meeting
    return S(abs(a - b)) / S(a + b)

def Mo(S, a, b, p=EQUAL):         # couples whose backgrounds differ
    p11, p10, p01, p00 = p
    return 2 * ((p11 * p10 + p01 * p00) * S(b) + p11 * p00 * S(a + b) + p10 * p01 * S(abs(a - b)))

def Me(S, a, b, p=EQUAL):         # couples whose education differs
    p11, p10, p01, p00 = p
    return 2 * ((p11 * p01 + p10 * p00) * S(a) + p11 * p00 * S(a + b) + p10 * p01 * S(abs(a - b)))

def veto(a, b):
    return 'Ace' if a > b + 1e-12 else ('Heir' if a < b - 1e-12 else 'neither')

def theta(p):
    return p[0] * p[3] / (p[1] * p[2])

def head(title):
    print('\n' + '=' * 78 + '\n' + title + '\n' + '=' * 78)

B = 0.5
GRID = [1.5, 1.25, 1.0, 0.75, 0.5, 0.25, 0.0]
Sn, fn = normal(1.0)

# ---------------------------------------------------------------------------
# Table 1
# ---------------------------------------------------------------------------
head('TABLE 1: normal q - mu with s.d. 1, b = 0.5; shares equal unless stated')
print('a              ' + ''.join(f'{a:8.2f}' for a in GRID))
print('X (%)          ' + ''.join(f'{100 * X(Sn, a, B):8.2f}' for a in GRID))
print('D (%)          ' + ''.join(f'{100 * D(Sn, a, B):8.2f}' for a in GRID))
print('rho            ' + ''.join(f'{rho(Sn, a, B):8.2f}' for a in GRID))
print('same-bg (%) eq ' + ''.join(f'{100 * (1 - Mo(Sn, a, B)):8.1f}' for a in GRID))
print('same-bg (%) pos' + ''.join(f'{100 * (1 - Mo(Sn, a, B, POS)):8.1f}' for a in GRID))
print('same-ed (%) eq ' + ''.join(f'{100 * (1 - Me(Sn, a, B)):8.1f}' for a in GRID))
print('veto           ' + ''.join(f'{veto(a, B):>8s}' for a in GRID))

# ---------------------------------------------------------------------------
# Figure 2 coordinates (pasted into Report.tex)
# ---------------------------------------------------------------------------
head('FIGURE 2 coordinates: (a, value)')
fig_grid = [round(1.5 - 0.025 * k, 3) for k in range(61)]
for name, fun in [('X (%)', lambda a: 100 * X(Sn, a, B)),
                  ('D (%)', lambda a: 100 * D(Sn, a, B)),
                  ('rho', lambda a: rho(Sn, a, B))]:
    print(f'{name}:')
    print(' '.join(f'({a:g},{fun(a):.3f})' for a in fig_grid))

# ---------------------------------------------------------------------------
# Examples in the text
# ---------------------------------------------------------------------------
head('TEXT EXAMPLES')
print('Proposition 3(ii), a from 3b = 1.5 to b = 0.5 (normal, equal shares):')
print(f'  D: {100*D(Sn,1.5,B):.2f}% -> {100*D(Sn,0.5,B):.2f}%  factor {D(Sn,0.5,B)/D(Sn,1.5,B):.2f}')
print(f'  X: {100*X(Sn,1.5,B):.2f}% -> {100*X(Sn,0.5,B):.2f}%  factor {X(Sn,0.5,B)/X(Sn,1.5,B):.2f}')

Sl, fl = laplace(1.0)
print('Exponential upper tail (Laplace, scale 1 => rate 1), b = 0.5: rho for a > b =',
      ' '.join(f'{rho(Sl, a, B):.3f}' for a in [1.5, 1.0, 0.75, 0.5]),
      f'; e^(2*lambda*b) = {math.exp(2 * B):.3f}')

So, fo = lomax_q(3.0, 2.0)
print('Lomax (q >= 0, shape 3, scale 2, mu = 1), b = 0.5: rho at a = 1.5, 1.0, 0.5 =',
      ' '.join(f'{rho(So, a, B):.3f}' for a in [1.5, 1.0, 0.5]),
      '| exact (5/4)^3 =', f'{(5/4)**3:.3f}', '(4/3)^3 =', f'{(4/3)**3:.3f}')
print('  Lomax hazard of q - mu at x = 0, 0.5, 1, 2:',
      ' '.join(f'{fo(x)/So(x):.3f}' for x in [0, 0.5, 1, 2]), '(decreasing)')

print(f'Odds ratio theta: equal shares {theta(EQUAL):.2f}; (0.35,0.15,0.15,0.35) {theta(POS):.2f};'
      f' (0.1,0.4,0.4,0.1) {theta(NEG):.4f}')
print('Normal s.d. 1: f(b-a)/f(a+b) vs exp(2ab):')
for a in [0.1, 0.25, 0.4]:
    print(f'  a={a}: {fn(B-a)/fn(a+B):.4f}  {math.exp(2*a*B):.4f}')
print(f'  max over a in [0,b] of exp(2ab) = exp(2b^2) = {math.exp(2*B*B):.3f} < theta(pos) = {theta(POS):.2f}'
      ' => with these shares same-background share falls throughout the background regime')

print('Same-background share (%), a = 3b, b, 0:')
for p, nm in [(EQUAL, 'equal'), (POS, '(0.35,0.15,0.15,0.35)'), (NEG, '(0.1,0.4,0.4,0.1)')]:
    print(f'  {nm:24s}', ' '.join(f'{100*(1-Mo(Sn,a,B,p)):.1f}' for a in [1.5, 0.5, 0.0]))
print('Mixed-education share M_e (%), a = 3b, b, 0:')
for p, nm in [(EQUAL, 'equal'), (POS, '(0.35,0.15,0.15,0.35)'), (NEG, '(0.1,0.4,0.4,0.1)')]:
    print(f'  {nm:24s}', ' '.join(f'{100*Me(Sn,a,B,p):.1f}' for a in [1.5, 0.5, 0.0]))

# General utility: CRRA with curvature sigma, base income w0; w = w0 + v; X = 2 p10 p01 S(T)
def crra(sig):
    return (lambda I: math.log(I)) if sig == 1 else (lambda I: I ** (1 - sig) / (1 - sig))

def T_ace_heir(u, w0, a, b):     # binding round-1 threshold for the Ace-Heir pair
    wa, wh = w0 + a, w0 + b
    hi, lo = max(wa, wh), min(wa, wh)
    return u(2 * hi) - u(hi + lo)

u3 = crra(3)
print('CRRA curvature 3, w0 = 0.1, b = 0.5, normal s.d. 1, equal shares: X (%) at a = 6, 1, 0.5:',
      ' '.join(f'{100*2*0.25*0.25*Sn(T_ace_heir(u3, 0.1, a, B)):.2f}' for a in [6, 1, 0.5]))
print('  check of condition 2u\'(2w0+2a) >= u\'(2w0+a+b) at a = 1 and a = 6 (u\' = I^-3):',
      ' '.join(f'{2*(0.2+2*a)**-3:.4f} vs {(0.2+a+B)**-3:.4f}' for a in [1, 6]))

def T_pair(u, wi, wj):           # binding threshold of a pair under general u
    hi, lo = max(wi, wj), min(wi, wj)
    return u(2 * hi) - u(hi + lo)

def rho_u(u, w0, a, b, S=Sn):
    return S(T_pair(u, w0 + a, w0 + b)) / S(T_pair(u, w0 + a + b, w0))

def same_bg_u(u, w0, a, b, p=EQUAL, S=Sn):
    p11, p10, p01, p00 = p
    w11, w10, w01, w00 = w0 + a + b, w0 + a, w0 + b, w0
    M = 2 * (p11 * p10 * S(T_pair(u, w11, w10)) + p01 * p00 * S(T_pair(u, w01, w00))
             + p11 * p00 * S(T_pair(u, w11, w00)) + p10 * p01 * S(T_pair(u, w10, w01)))
    return 1 - M

ulog = crra(1)
print('Log utility (satisfies A1), w0 = 0.1, b = 0.5, normal s.d. 1: rho at a = 1.5, 1.0, 0.5:',
      ' '.join(f'{rho_u(ulog, 0.1, a, B):.2f}' for a in [1.5, 1.0, 0.5]),
      '(rises as a falls in the degree regime)')
print('  same utility, rho at a = 0.5, 0.25, 0 (background regime):',
      ' '.join(f'{rho_u(ulog, 0.1, a, B):.2f}' for a in [0.5, 0.25, 0.0]))
for nm, u in [('log', ulog), ('CRRA 3', u3)]:
    print(f'  same-background share (%) with {nm}, w0 = 0.1, at a = 1.5, 1.0, 0.5:',
          ' '.join(f'{100*same_bg_u(u, 0.1, a, B):.1f}' for a in [1.5, 1.0, 0.5]))

# Gender example (the gender conjecture): man's background worth bM, woman's bF; degree worth a for both.
def thr_g(a, bM, bF, man, woman):
    vM = lambda t: a * t[0] + bM * t[1]
    vF = lambda t: a * t[0] + bF * t[1]
    # man accepts iff q-mu >= vF(man)-vF(woman); woman iff q-mu >= vM(woman)-vM(man)
    return max(vF(man) - vF(woman), vM(woman) - vM(man))

a, bM, bF = 0.5, 0.8, 0.2
t1 = thr_g(a, bM, bF, man=(0, 1), woman=(1, 0))   # educated wife, background husband
t2 = thr_g(a, bM, bF, man=(1, 0), woman=(0, 1))   # educated husband, background wife
print(f'Gender example a=0.5, bM=0.8, bF=0.2 (normal): thresholds {t1:.2f}, {t2:.2f};'
      f' marriage probabilities per meeting {Sn(t1):.2f}, {Sn(t2):.2f}')
types = [(1, 1), (1, 0), (0, 1), (0, 0)]
left_m = {t: 0.25 * (1 - sum(0.25 * Sn(thr_g(a, bM, bF, t, w)) for w in types)) for t in types}
left_w = {t: 0.25 * (1 - sum(0.25 * Sn(thr_g(a, bM, bF, m, t)) for m in types)) for t in types}
gap = sum(abs(left_m[t] - left_w[t]) for t in types)
print('  singles after round 1 by type (men, women):',
      ', '.join(f'{t}: {left_m[t]:.4f}/{left_w[t]:.4f}' for t in types))
print(f'  people with no own-type partner in round 2: {gap:.4f} out of 2 = {100*gap/2:.1f}% of all people')

# ---------------------------------------------------------------------------
# Numerical checks of Propositions 2–4 and the derivative formulas
# ---------------------------------------------------------------------------
head('CHECKS (True expected, except laplace: flat rho, and lomax: rising rho)')
dists = {'normal(1)': normal(1.0), 'normal(0.6)': normal(0.6), 'logistic(1)': logistic(1.0),
         'laplace(1)': laplace(1.0), 'gumbel(1)': gumbel(1.0), 'lomax_q(3,2)': lomax_q(3.0, 2.0)}
shares = [EQUAL, POS, NEG, (0.05, 0.6, 0.15, 0.2)]
grid_a = [k * 0.01 for k in range(0, 301)]   # a from 0 to 3, b = 0.5
eps = 1e-6
ok = {'Prop 2': True, 'Prop 3 bg regime': True, 'Prop 3 formula': True, 'Prop 4 degree regime': True,
      'Prop 4 formula': True, 'Me degree regime': True}
for name, (S, f) in dists.items():
    for p in shares:
        for a in grid_a:
            if abs(a - B) < 0.02 or a < 0.02:
                continue
            dX = (X(S, a + eps, B, p) - X(S, a - eps, B, p)) / (2 * eps)
            if (a > B and dX >= 0) or (a < B and dX <= 0):
                ok['Prop 2'] = False
            dlr = (math.log(rho(S, a + eps, B)) - math.log(rho(S, a - eps, B))) / (2 * eps)
            h = lambda x: f(x) / S(x)
            formula = h(B - a) + h(a + B) if a < B else h(a + B) - h(a - B)
            if abs(dlr - formula) > 1e-5:
                ok['Prop 3 formula'] = False
            if a < B and dlr <= 0:
                ok['Prop 3 bg regime'] = False
            dMo = (Mo(S, a + eps, B, p) - Mo(S, a - eps, B, p)) / (2 * eps)
            p11, p10, p01, p00 = p
            fM = (-2 * (p11 * p00 * f(a + B) + p10 * p01 * f(a - B)) if a > B
                  else 2 * (p10 * p01 * f(B - a) - p11 * p00 * f(a + B)))
            if abs(dMo - fM) > 1e-5:
                ok['Prop 4 formula'] = False
            if a > B and dMo >= 0:
                ok['Prop 4 degree regime'] = False
            dMe = (Me(S, a + eps, B, p) - Me(S, a - eps, B, p)) / (2 * eps)
            if a > B and dMe >= 0:
                ok['Me degree regime'] = False
for k, v in ok.items():
    print(f'  {k:20s} {v}')

# hazard-dependence of rho in the degree regime
def rho_falls_as_a_falls(S):
    vals = [rho(S, a, B) for a in [1.5 - 0.05 * k for k in range(21)]]  # a from 1.5 down to 0.5
    return all(vals[k + 1] < vals[k] for k in range(20)), vals[0], vals[-1]
for name in ['normal(1)', 'logistic(1)', 'gumbel(1)', 'laplace(1)', 'lomax_q(3,2)']:
    falls, r0, r1 = rho_falls_as_a_falls(dists[name][0])
    print(f'  rho falls on [b, 3b] as a falls, {name:12s}: {falls}  ({r0:.3f} -> {r1:.3f})')

# Proposition 4(ii): direction of 1 - Mo as a falls from b to 0
for p, nm in [(EQUAL, 'equal'), (POS, 'pos'), (NEG, 'neg')]:
    vals = [1 - Mo(Sn, a, B, p) for a in [0.5 - 0.05 * k for k in range(11)]]
    rises = all(vals[k + 1] > vals[k] for k in range(10))
    falls = all(vals[k + 1] < vals[k] for k in range(10))
    print(f'  same-background share as a falls from b to 0, shares {nm}: '
          f'{"rises throughout" if rises else ("falls throughout" if falls else "non-monotone")}')
for p, nm in [(EQUAL, 'equal'), (POS, 'pos'), (NEG, 'neg')]:
    vals = [Me(Sn, a, B, p) for a in [0.5 - 0.05 * k for k in range(11)]]
    rises = all(vals[k + 1] > vals[k] for k in range(10))
    falls = all(vals[k + 1] < vals[k] for k in range(10))
    print(f'  mixed-education share as a falls from b to 0, shares {nm}: '
          f'{"rises throughout" if rises else ("falls throughout" if falls else "non-monotone")}')

# General utility: Ace-Heir threshold properties for several increasing u
for nm, u in [('log', crra(1)), ('crra 0.5', crra(0.5)), ('crra 3', crra(3)), ('exp-ish', lambda I: 1 - math.exp(-I))]:
    w0 = 0.1
    Ts = [(a, T_ace_heir(u, w0, a, B)) for a in grid_a]
    peak = all(T > 0 for a, T in Ts if abs(a - B) > 1e-9) and abs(T_ace_heir(u, w0, B, B)) < 1e-12
    bg_mono = all(Ts[k + 1][1] < Ts[k][1] for k in range(len(Ts) - 1) if Ts[k + 1][0] < B)
    print(f'  general u = {nm:8s}: threshold zero only at a = b: {peak};'
          f' X increasing in a on a < b: {bg_mono}')

# Background regime: rho falls as a falls under A1 + concavity (CRRA <= 1), several F and w0
bg_ok = True
for S, _ in [normal(1.0), logistic(1.0), laplace(1.0), lomax_q(3.0, 2.0), gumbel(1.0)]:
    for sig in [0.25, 0.5, 1]:
        for w0 in [0.05, 0.5, 2.0]:
            vals = [rho_u(crra(sig), w0, a, B, S) for a in [0.5 - 0.01 * k for k in range(51)]]
            if not all(vals[k + 1] < vals[k] for k in range(50)):
                bg_ok = False
print(f'  rho falls as a falls in the background regime, CRRA <= 1, 5 distributions: {bg_ok}')
# Degree regime under log utility: rho rises as a falls for every w0 tried (normal)
rises = all(rho_u(ulog, w0, 0.5, B) > rho_u(ulog, w0, 1.5, B) for w0 in [0.1, 0.5, 1, 2, 5])
print(f'  log utility, normal: rho(b) > rho(3b) for w0 in 0.1..5: {rises}')

# Curvature bound, evidence: direction of rho on b < a <= 3b as a falls, CRRA curvature sigma, normal
print('  CRRA map, normal s.d. 1, b = 0.5, a from 3b down to b (F = rho falls throughout,'
      ' R = rises throughout, N = neither):')
for w0 in [0.1, 0.5, 1.0, 2.0]:
    row = []
    for sig in [0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.8, 1.0]:
        vals = [rho_u(crra(sig), w0, a, B) for a in [1.5 - 0.02 * k for k in range(51)]]
        tag = ('F' if all(vals[k + 1] < vals[k] for k in range(50)) else
               'R' if all(vals[k + 1] > vals[k] for k in range(50)) else 'N')
        row.append(f'{sig}:{tag}')
    print(f'    w0 = {w0}: ' + ' '.join(row))

# ---------------------------------------------------------------------------
# Additional examples and observable quantities
# ---------------------------------------------------------------------------
head('ADDITIONAL EXAMPLES AND OBSERVABLE QUANTITIES')
X_u = lambda u, w0, a, b, p=EQUAL: 2 * p[1] * p[2] * Sn(T_ace_heir(u, w0, a, b))
print('A1. Symmetry X(b+d) = X(b-d) is a linear-benchmark property. Log utility, w0 = 0.1, b = 0.5:'
      f' X (%) at a = 0.75: {100*X_u(ulog, 0.1, 0.75, B):.2f}, at a = 0.25: {100*X_u(ulog, 0.1, 0.25, B):.2f}'
      f' (linear: {100*X(Sn, 0.75, B):.2f} and {100*X(Sn, 0.25, B):.2f})')

print('C2. Figure 2 panel (c): same-background share (%), step 0.05')
fig_grid5 = [round(1.5 - 0.05 * k, 3) for k in range(31)]
for nm, p in [('four equal shares', EQUAL), ('(0.35,0.15,0.15,0.35)', POS)]:
    print(f'  {nm}:')
    print('  ' + ' '.join(f'({a:g},{100*(1-Mo(Sn, a, B, p)):.2f})' for a in fig_grid5))
print('  rho at a = 3b, b, 0:', ' '.join(f'{rho(Sn, a, B):.2f}' for a in [1.5, 0.5, 0.0]))

# Xu (2022, Table 2, p. 27): four cells by sex, in per cent, order (Both, Ace, Heir, Neither)
XU_MEN = (9.9, 2.5, 41.6, 46.0)
XU_WOMEN = (8.5, 1.2, 40.3, 50.0)
print(f'C5. theta from Xu (2022) Table 2: men {theta(XU_MEN):.2f}, women {theta(XU_WOMEN):.2f};'
      f' e^(2 b^2) = {math.exp(2*B*B):.2f}')
for nm, p in [('men', XU_MEN), ('women', XU_WOMEN)]:
    pp = tuple(x / 100 for x in p)
    vals = [1 - Mo(Sn, a, B, pp) for a in [1.5 - 0.05 * k for k in range(31)]]
    falls = all(vals[k + 1] < vals[k] for k in range(30))
    print(f'  with {nm}\'s shares (normalised), same-background share falls throughout a = 3b..0: {falls};'
          f' values at 3b, b, 0: ' + ' '.join(f'{100*(1-Mo(Sn,a,B,pp)):.1f}' for a in [1.5, 0.5, 0.0]))

# A11: the exchange ratio equals Schwartz, Zeng and Xie's test 3 (their eq. 3a)
def couples(S, a, b, p):
    """Joint distribution of (husband type, wife type) in equilibrium (linear benchmark)."""
    v = {(1, 1): a + b, (1, 0): a, (0, 1): b, (0, 0): 0.0}
    ps = dict(zip([(1, 1), (1, 0), (0, 1), (0, 0)], p))
    P = {}
    for m in ps:
        for w in ps:
            P[(m, w)] = ps[m] * ps[w] * S(abs(v[m] - v[w]))
    for t in ps:   # second round: own type
        P[(t, t)] += ps[t] * (1 - sum(ps[w] * S(abs(v[t] - v[w])) for w in ps))
    return P

def szx_cells(P):
    """SZX Table 1 cells: row = husband's relative education (1: HE<WE, 2: =, 3: HE>WE),
    column = husband's relative origin (1: HO<WO, 2: =, 3: HO>WO)."""
    cell = {}
    for (m, w), x in P.items():
        r = 1 if m[0] < w[0] else (2 if m[0] == w[0] else 3)
        c = 1 if m[1] < w[1] else (2 if m[1] == w[1] else 3)
        cell[(r, c)] = cell.get((r, c), 0) + x
    return cell

for p, nm in [(EQUAL, 'equal'), (POS, 'pos'), (NEG, 'neg')]:
    ok3 = True
    for a in [1.5, 1.0, 0.75, 0.25, 0.0]:
        P = couples(Sn, a, B, p)
        Pr = couples(lambda x: 1.0, 0, 0, p)            # random matching: everyone accepts
        c, cr = szx_cells(P), szx_cells(Pr)
        odds = (c[(3, 1)] / c[(1, 1)]) / (c[(3, 2)] / c[(1, 2)])
        odds_r = (cr[(3, 1)] / cr[(1, 1)]) / (cr[(3, 2)] / cr[(1, 2)])
        if abs(odds - X(Sn, a, B, p) / D(Sn, a, B, p)) > 1e-12 or abs(odds / odds_r - rho(Sn, a, B)) > 1e-12:
            ok3 = False
    print(f'A11. SZX odds ratio (2a) = X/D and test 3 (3a) = rho, shares {nm}: {ok3}')

# B4: with fixed shares, the correlation of spouses' education is 1 - Me / (2 lam (1 - lam))
okc = True
for p in [EQUAL, POS, NEG]:
    lam = p[0] + p[1]
    for a in [1.5, 0.75, 0.25]:
        P = couples(Sn, a, B, p)
        e11 = sum(x for (m, w), x in P.items() if m[0] == 1 and w[0] == 1)
        corr = (e11 - lam * lam) / (lam * (1 - lam))
        if abs(corr - (1 - Me(Sn, a, B, p) / (2 * lam * (1 - lam)))) > 1e-12:
            okc = False
print(f'B4. correlation of spouses\' education = 1 - Me/(2 lam(1-lam)) in equilibrium: {okc}')

# C6: the intermediate CRRA case (curvature 0.4, w0 = 0.1), rho as a falls from 3b to b
print('C6. CRRA curvature 0.4, w0 = 0.1: rho at a = 1.5, 1.25, 1.0, 0.75, 0.6, 0.5:',
      ' '.join(f'{rho_u(crra(0.4), 0.1, a, B):.3f}' for a in [1.5, 1.25, 1.0, 0.75, 0.6, 0.5]))
vals = [rho_u(crra(0.4), 0.1, a, B) for a in [1.5 - 0.02 * k for k in range(51)]]
kmin = min(range(51), key=lambda k: vals[k])
print(f'  minimum of rho on [b, 3b] at a = {1.5 - 0.02*kmin:.2f} (value {vals[kmin]:.3f})')
print(f'  log utility reversal: rho {rho_u(ulog, 0.1, 1.5, B):.2f} at a = 3b -> {rho_u(ulog, 0.1, 0.5, B):.2f} at a = b')

# A9: gender thresholds differ by exactly bM - bF for every a
okg = all(abs(thr_g(a_, bM, bF, (1, 0), (0, 1)) - thr_g(a_, bM, bF, (0, 1), (1, 0)) - (bM - bF)) < 1e-12
          for a_ in [k * 0.05 for k in range(41)])
print(f'A9. Ace-husband/Heir-wife threshold minus Heir-husband/Ace-wife threshold = bM - bF for all a: {okg}')

# ---------------------------------------------------------------------------
# Proposition 6 and the curvature bound
# ---------------------------------------------------------------------------
head('PROPOSITION 6 / APPENDIX B.5: curvature that the ratio result tolerates')

def falls_throughout(sig, w0, b=B, S=Sn, abar=None, n=1500):
    """True if rho is strictly increasing in a on [b, abar], i.e. rho falls as a falls."""
    abar = 3 * b if abar is None else abar
    u = crra(sig) if sig > 0 else (lambda I: I)
    vals = [math.log(rho_u(u, w0, b + (abar - b) * k / n, b, S)) for k in range(n + 1)]
    return all(vals[k + 1] > vals[k] for k in range(n))

def gamma_bar(w0, b=B, S=Sn, step=0.002):
    """Largest curvature (on a grid of width `step`) below which rho falls throughout [b, 3b]."""
    g = 0.0
    while falls_throughout(g + step, w0, b, S):
        g += step
    return g

# D1: small curvature keeps the linear result (Proposition 6(ii)), several base incomes
print('D1. rho falls throughout [b, 3b] for curvature 0.01, 0.05, 0.1 and w0 = 0.05, 0.1, 0.5, 1, 2, 5:',
      all(falls_throughout(g, w0) for g in [0.01, 0.05, 0.1] for w0 in [0.05, 0.1, 0.5, 1, 2, 5]))
# D2: the curvature bound, the largest tolerated curvature rises with base income
gb = [(w0, gamma_bar(w0)) for w0 in [0.1, 0.25, 0.5, 1.0, 2.0, 5.0]]
print('D2. largest curvature with "rho falls throughout [b, 3b]" for all smaller curvatures (grid 0.002):')
print('    ' + '  '.join(f'w0={w0}: {g:.2f}' for w0, g in gb),
      '| increasing in w0:', all(gb[k + 1][1] > gb[k][1] for k in range(len(gb) - 1)))
# D3: above that bound the direction need not change only once (b = w0 = 0.001, s.d. 0.04)
S_small, _ = normal(0.04)
tags = []
for g in [0.05, 0.30, 0.50]:
    u = crra(g)
    n = 1500
    vals = [math.log(rho_u(u, 0.001, 0.001 + 0.002 * k / n, 0.001, S_small)) for k in range(n + 1)]
    tag = ('falls' if all(vals[k + 1] > vals[k] for k in range(n)) else
           'rises' if all(vals[k + 1] < vals[k] for k in range(n)) else 'neither')
    tags.append(f'curvature {g}: rho(3b) = {math.exp(vals[-1]):.5f}, rho(b) = {math.exp(vals[0]):.5f}, {tag} as a falls')
print('D3. b = w0 = 0.001, normal s.d. 0.04:')
for s in tags:
    print('    ' + s)
print('    A1 holds for CRRA curvature <= 1: 2u\'(2x) >= u\'(x) iff 2^(1-curvature) >= 1')

# D4: where the result first fails as curvature passes the bound: at an end of [b, 3b]
def dlogrho(sig, w0, a, b=B, S=Sn, eps=1e-6):
    """Derivative of log rho with respect to a (central difference; one-sided at a = b)."""
    u = crra(sig)
    lo = max(a - eps, b)
    return (math.log(rho_u(u, w0, a + eps, b, S)) - math.log(rho_u(u, w0, lo, b, S))) / (a + eps - lo)

def min_slope(sig, w0, b=B, n=2000):
    """Smallest slope of log rho on a grid over [b, 3b], and the grid point where it occurs."""
    return min((dlogrho(sig, w0, b + 2 * b * k / n, b), b + 2 * b * k / n) for k in range(n + 1))

print('D4. bound by bisection on the smallest slope of log rho over [b, 3b], and where that slope is zero:')
ends = []
for w0, _ in gb:
    lo, hi = 0.05, 0.95
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if min_slope(mid, w0)[0] > 0 else (lo, mid)
    at = min_slope(hi, w0)[1] / B
    where = 'a = b' if at < 1.01 else 'a = 3b' if at > 2.99 else 'interior'
    ends.append(where != 'interior')
    print(f'    w0={w0}: bound {lo:.4f}, first failure at a/b = {at:.3f}  ->  {where}')
print('    first failure at an end of the interval in every case:', all(ends))

# D5: Proposition 4(i) under curvature: same-background share on [b, 3b], w0 = 0.1, equal shares
def same_bg_monotone(u, w0=0.1, n=1500):
    vals = [same_bg_u(u, w0, B + 2 * B * k / n, B) for k in range(n + 1)]
    return all(vals[k + 1] > vals[k] for k in range(n))
print('D5. same-background share falls as a falls throughout [b, 3b] (w0 = 0.1, equal shares):',
      f'log utility: {same_bg_monotone(ulog)};  CRRA 3: {same_bg_monotone(u3)}')
POS_ = (0.35, 0.15, 0.15, 0.35)
vals = [same_bg_u(ulog, 0.1, B + 2 * B * k / 1500, B, POS_) for k in range(1501)]
print('    log utility, shares (0.35,0.15,0.15,0.35):', all(vals[k + 1] > vals[k] for k in range(1500)))

# ---------------------------------------------------------------------------
# Further checks on the curvature bound (exact slope of log rho, normal spark of any s.d.)
# ---------------------------------------------------------------------------
def nhaz(x, sd):
    """Hazard rate of a normal with mean 0 and s.d. `sd` (asymptotic form far in the tail)."""
    z = x / sd
    Q = 0.5 * math.erfc(z / math.sqrt(2))
    if Q < 1e-300:
        return (z + 1 / z) / sd
    return math.exp(-0.5 * z * z) / math.sqrt(2 * math.pi) / (sd * Q)

def ucrra(I, g):
    return math.log(I) if abs(g - 1) < 1e-12 else I ** (1 - g) / (1 - g)

def slope_exact(g, a, w0, b, sd):
    """d log rho / da for a >= b: h(T_BN) T'_BN - h(T_AH) T'_AH with u'(I) = I^-g."""
    TAH = ucrra(2 * w0 + 2 * a, g) - ucrra(2 * w0 + a + b, g)
    TBN = ucrra(2 * w0 + 2 * a + 2 * b, g) - ucrra(2 * w0 + a + b, g)
    dAH = 2 * (2 * w0 + 2 * a) ** -g - (2 * w0 + a + b) ** -g
    dBN = 2 * (2 * w0 + 2 * a + 2 * b) ** -g - (2 * w0 + a + b) ** -g
    return nhaz(TBN, sd) * dBN - nhaz(TAH, sd) * dAH

def min_slope_exact(g, w0, b, sd, n=400):
    return min(slope_exact(g, b + 2 * b * k / n, w0, b, sd) for k in range(n + 1))

def bound(w0, b, sd, cap, step=0.02):
    """Largest curvature <= cap below which rho falls throughout [b, 3b] (scan upward, then bisect)."""
    g = 0.0
    while g + step <= cap + 1e-12 and min_slope_exact(g + step, w0, b, sd) > 0:
        g += step
    if g + step > cap + 1e-12:
        return cap
    lo, hi = g, g + step
    for _ in range(30):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if min_slope_exact(mid, w0, b, sd) > 0 else (lo, mid)
    return lo

# D6: the reversal under log utility is not general (s.d. 0.1, w0 = 2, b = 0.5)
S01 = lambda x: 0.5 * math.erfc(x / 0.1 / math.sqrt(2))
print('D6. log utility, normal s.d. 0.1, w0 = 2: rho at a = 3b, b:',
      ' '.join(f'{rho_u(ulog, 2.0, a, B, S01):.1f}' for a in [1.5, 0.5]),
      '| rho falls throughout [b, 3b] as a falls:', min_slope_exact(1.0, 2.0, B, 0.1) > 0)
# D7: without the cap at curvature 1 the bound is not monotone in w0 (s.d. 0.1)
print('D7. bound without the cap, normal s.d. 0.1, b = 0.5: w0 = 10:',
      f'{bound(10.0, B, 0.1, cap=3.0, step=0.01):.2f};  w0 = 1000: {bound(1000.0, B, 0.1, cap=3.0, step=0.01):.2f}')
# D8: with the cap the bound is non-decreasing in w0 in 30 settings (takes about a minute)
W_GRID = [10 ** (-3 + 6 * k / 24) for k in range(25)]
viol = []
for b_ in [0.001, 0.01, 0.1, 0.5, 2.0, 5.0]:
    for sd_ in [0.04, 0.1, 0.3, 1.0, 3.0]:
        vals = [bound(w0, b_, sd_, cap=1.0) for w0 in W_GRID]
        if not all(vals[k + 1] >= vals[k] - 1e-4 for k in range(len(vals) - 1)):
            viol.append((b_, sd_))
print('D8. bound capped at 1, 30 settings (b = 0.001..5, s.d. = 0.04..3), 25 values of w0 from 0.001 to 1000:',
      'non-decreasing in w0 in every setting:', not viol)
# D9 (background check, not cited in the note): first-order sign rule for large w0: h\'(0) - 2 g h(0) (2 w0)^(g-1); normal: h(0) = 0.798/sd, h\'(0) = h(0)^2
for sd_ in [0.3, 0.5]:
    h0 = math.sqrt(2 / math.pi) / sd_
    print(f'D9. log utility, w0 = 50, s.d. {sd_}: sign rule h\'(0) - 2 h(0) = {h0 * h0 - 2 * h0:+.3f};'
          f' exact smallest slope on [b, 3b] = {min_slope_exact(1.0, 50.0, B, sd_):+.2e}')

# D10: the limit of the capped bound as base income grows (Appendix B.5, "The limit"); Figure 2 setting
print('D10. capped bound, b = 0.5, s.d. 1:',
      '  '.join(f'w0 = {w:g}: {bound(w, B, 1.0, cap=1.0, step=0.01):.3f}' for w in [20.0, 100.0, 1000.0, 1e4, 1e6]))
# the inequality used in the proof: d log rho/da >= (T_BN - T_AH) (m V^-g / 2 - 2 M / U) once w0 >= max(2b, 1/2),
# with m the smallest slope and M the largest value of the hazard rate on [0, 4b]
def limit_proof_check(b, sd, n_h=4000):
    xs = [4 * b * k / n_h for k in range(n_h + 1)]
    m = min((nhaz(x + 1e-6, sd) - nhaz(x - 1e-6, sd)) / 2e-6 for x in xs)
    M = max(nhaz(x, sd) for x in xs)
    n = bad = 0
    for w0 in [max(2 * b, 0.5) * 10 ** (k / 2) for k in range(13)]:
        for g in [0.0, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99, 1.0]:
            for k in range(41):
                a = b + 2 * b * k / 40
                U, V, I = 2 * w0 + 2 * a, 2 * w0 + 2 * a + 2 * b, 2 * w0 + a + b
                gap = ucrra(V, g) - ucrra(U, g)                   # T_BN - T_AH
                lower = gap * (m * V ** -g / 2 - 2 * M / U)
                n += 1
                bad += not (I >= 1 and slope_exact(g, a, w0, b, sd) >= lower - 1e-12)
    return n, bad, m, M
for b_, sd_ in [(0.5, 1.0), (0.5, 0.3), (2.0, 1.0), (0.1, 3.0)]:
    n_, bad_, m_, M_ = limit_proof_check(b_, sd_)
    print(f'     proof inequality, b = {b_}, s.d. {sd_} (m = {m_:.4f}, M = {M_:.4f}): fails at {bad_} of {n_} points')

# ---------------------------------------------------------------------------
# The gender conjecture with a second round for those left over (Appendix B.6)
# ---------------------------------------------------------------------------
head('CONJECTURE 1: fixed point with left-over singles matched at random')
G_TYPES = [(1, 1), (1, 0), (0, 1), (0, 0)]            # Both, Ace, Heir, Neither

def gender_eq(a, bM, bF, p, iters=5000):
    """Linear utility, normal spark s.d. 1.  Returns thresholds, first-round and total couple shares
    for (Ace husband, Heir wife) and (Heir husband, Ace wife), and the left-over masses."""
    vM = [a * e + bM * o for e, o in G_TYPES]
    vF = [a * e + bF * o for e, o in G_TYPES]
    EM, EF = vF[:], vM[:]                             # start: an own-type partner for sure
    for _ in range(iters):
        T = [[max(EM[i] - vF[j], EF[j] - vM[i]) for j in range(4)] for i in range(4)]
        m = [p[i] * (1 - sum(p[j] * Sn(T[i][j]) for j in range(4))) for i in range(4)]
        f = [p[j] * (1 - sum(p[i] * Sn(T[i][j]) for i in range(4))) for j in range(4)]
        LM = [max(m[i] - f[i], 0.0) for i in range(4)]
        LF = [max(f[i] - m[i], 0.0) for i in range(4)]
        L = sum(LM)
        vbF = sum(LF[j] * vF[j] for j in range(4)) / L if L > 1e-15 else 0.0
        vbM = sum(LM[i] * vM[i] for i in range(4)) / L if L > 1e-15 else 0.0
        nEM = [min(1.0, f[i] / m[i]) * vF[i] + (1 - min(1.0, f[i] / m[i])) * vbF for i in range(4)]
        nEF = [min(1.0, m[i] / f[i]) * vM[i] + (1 - min(1.0, m[i] / f[i])) * vbM for i in range(4)]
        err = max(abs(x - y) for x, y in zip(nEM + nEF, EM + EF))
        EM = [0.5 * x + 0.5 * y for x, y in zip(nEM, EM)]
        EF = [0.5 * x + 0.5 * y for x, y in zip(nEF, EF)]
        if err < 1e-13:
            break
    r1 = (p[1] * p[2] * Sn(T[1][2]), p[2] * p[1] * Sn(T[2][1]))
    r2 = (LM[1] * LF[2] / L, LM[2] * LF[1] / L) if L > 1e-15 else (0.0, 0.0)
    return dict(err=err, T=(T[1][2], T[2][1]), r1=r1, tot=(r1[0] + r2[0], r1[1] + r2[1]), LM=LM, LF=LF, L=L)

# own-type expectations (not an equilibrium): thresholds and the mass without an own-type partner
vM_ = [0.5 * e + 0.8 * o for e, o in G_TYPES]; vF_ = [0.5 * e + 0.2 * o for e, o in G_TYPES]
T0 = [[max(vF_[i] - vF_[j], vM_[j] - vM_[i]) for j in range(4)] for i in range(4)]
m0 = [0.25 * (1 - sum(0.25 * Sn(T0[i][j]) for j in range(4))) for i in range(4)]
f0 = [0.25 * (1 - sum(0.25 * Sn(T0[i][j]) for i in range(4))) for j in range(4)]
print(f'E1. own-type expectations, a = 0.5, bM = 0.8, bF = 0.2, equal shares: thresholds Heir man/Ace woman {T0[2][1]:.1f},'
      f' Ace man/Heir woman {T0[1][2]:.1f}; mass without an own-type partner {sum(abs(x - y) for x, y in zip(m0, f0)):.4f} of 2')
r = gender_eq(0.5, 0.8, 0.2, EQUAL)
print(f"E2. fixed point (error {r['err']:.0e}): thresholds Heir man/Ace woman {r['T'][1]:.2f}, Ace man/Heir woman {r['T'][0]:.2f};"
      f" first-round couples {100*r['r1'][1]:.2f}% and {100*r['r1'][0]:.2f}%; totals {100*r['tot'][1]:.2f}% and {100*r['tot'][0]:.2f}%")
print('    left-over men (Both, Ace, Heir, Neither):', ' '.join(f'{x:.4f}' for x in r['LM']),
      '| women:', ' '.join(f'{x:.4f}' for x in r['LF']), f"| share of people left over {100*r['L']:.1f}%",
      f"| second-round Ace husband/Heir wife couples {100*(r['tot'][0]-r['r1'][0]):.2f}%")
G_SHARES = [EQUAL, (0.35, 0.15, 0.15, 0.35), (0.10, 0.40, 0.40, 0.10), (0.099, 0.025, 0.416, 0.460),
            (0.05, 0.60, 0.05, 0.30), (0.02, 0.02, 0.48, 0.48), (0.45, 0.45, 0.05, 0.05)]
G_B = [(0.8, 0.2), (0.5, 0.4), (0.5, 0.0), (1.5, 0.5), (3.0, 0.1), (0.3, 0.29), (2.0, 1.9), (0.1, 0.0)]
n_pts = n_r1 = n_more = n_equal = n_fewer = n_bad = 0
for p_ in G_SHARES:
    for bM_, bF_ in G_B:
        for k in range(61):
            r = gender_eq(3.0 * k / 60, bM_, bF_, p_)
            n_pts += 1
            n_bad += r['err'] > 1e-9
            n_r1 += r['T'][1] < r['T'][0]                 # Heir man/Ace woman has the strictly lower threshold
            d = r['tot'][0] - r['tot'][1]                 # Ace husband/Heir wife minus Heir husband/Ace wife
            n_more += d > 1e-12; n_equal += abs(d) <= 1e-12; n_fewer += d < -1e-12
print(f'E3. grid of {n_pts} cases (7 share vectors, 8 pairs (bM, bF), a = 0..3 step 0.05); not converged: {n_bad}')
print(f'    Heir man/Ace woman has the strictly lower first-round threshold in {n_r1} cases;')
print(f'    Ace husband/Heir wife couples in total: more numerous in {n_more}, equal in {n_equal} (the cases with a = 0), fewer in {n_fewer}')

# E4: random search restricted to 0 <= bF < a < bM (the gender conjecture as stated); about 15 seconds
# E6 (same cases): who is left over.  The partial result in Appendix B.6 reduces the conjecture to
# 'no Heir man and no Ace woman is left over'; it also shows the Ace man/Heir woman threshold is positive.
import random
random.seed(7)
n4 = conv4 = viol4 = rev4 = 0
short6 = long6 = pos6 = own6 = 0
for trial in range(10000):
    kind = trial % 4
    if kind == 0:
        w_ = [random.random() for _ in range(4)]
    elif kind == 1:
        w_ = [random.expovariate(1) for _ in range(4)]
    elif kind == 2:
        w_ = [10 ** random.uniform(-4, 0) for _ in range(4)]
    else:
        w_ = [10 ** random.uniform(-2, 0) for _ in range(4)]
    p_ = tuple(x / sum(w_) for x in w_)
    bM_ = 10 ** random.uniform(-2, 1.3)
    bF_ = bM_ * random.choice([0.0, random.random(), 1 - 10 ** random.uniform(-4, -1)])
    a_ = bF_ + (bM_ - bF_) * random.choice([random.random(), 10 ** random.uniform(-3, 0), 1 - 10 ** random.uniform(-3, 0)])
    if not (bF_ < a_ < bM_):
        continue
    r = gender_eq(a_, bM_, bF_, p_, iters=4000)
    n4 += 1
    if r['err'] > 1e-8:
        continue
    conv4 += 1
    viol4 += not (r['T'][1] < r['T'][0])
    rev4 += r['tot'][0] > r['tot'][1] + 1e-12
    short6 += r['LM'][2] == 0.0 and r['LF'][1] == 0.0            # no Heir man, no Ace woman left over
    long6 += r['LM'][1] > 0.0 and r['LF'][2] > 0.0               # Ace men and Heir women are left over
    pos6 += r['T'][0] > 0.0                                      # Ace man/Heir woman need a spark above its mean
    own6 += abs(r['T'][1] - max(bF_ - a_, a_ - bM_)) < 1e-7      # Heir man/Ace woman keep the own-type threshold
print(f'E4. random cases with bF < a < bM (shares random, bM from 0.01 to 20): {n4} cases, converged {conv4};')
print(f'    threshold ordering fails in {viol4}; Ace husband/Heir wife couples more numerous in total in {rev4}')
print(f'E6. in the {conv4} converged cases: no Heir man and no Ace woman left over in {short6}; Ace men and Heir women'
      f' both left over in {long6};')
print(f'    Ace man/Heir woman threshold positive in {pos6}; Heir man/Ace woman threshold equal to max(bF - a, a - bM) in {own6}')
# E5: outside that range the ordering can fail (large a, few Aces)
r = gender_eq(5.0, 0.5, 0.0, (0.6, 0.02, 0.18, 0.2), iters=20000)
print(f"E5. shares (0.6, 0.02, 0.18, 0.2), bM = 0.5, bF = 0, a = 5 (error {r['err']:.0e}): thresholds Heir man/Ace woman"
      f" {r['T'][1]:.3f}, Ace man/Heir woman {r['T'][0]:.3f}")

# ---------------------------------------------------------------------------
# Monte Carlo of the two-round game (checks Proposition 1 and the share formula)
# ---------------------------------------------------------------------------
head('MONTE CARLO of the two-round game (normal, s.d. 1, b = 0.5, a = 1.0, equal shares)')
random.seed(1)
N = 400_000
a = 1.0
p = EQUAL
v = {(1, 1): a + B, (1, 0): a, (0, 1): B, (0, 0): 0.0}
types = [(1, 1), (1, 0), (0, 1), (0, 0)]
men = [t for t, s in zip(types, p) for _ in range(int(round(s * N)))]
women = list(men)
random.shuffle(women)                           # random first-round meetings
pairs = {}
single_m = {t: 0 for t in types}
single_w = {t: 0 for t in types}
for m, w in zip(men, women):
    q = random.gauss(0.0, 1.0)                  # q - mu
    yes_m = q >= v[m] - v[w]                    # each says yes iff marrying beats 2v_self + mu
    yes_w = q >= v[w] - v[m]
    if yes_m and yes_w:
        key = tuple(sorted([m, w], reverse=True))
        pairs[key] = pairs.get(key, 0) + 1
    else:
        single_m[m] += 1
        single_w[w] += 1
for t in types:                                  # round 2: own type
    pairs[(t, t)] = pairs.get((t, t), 0) + min(single_m[t], single_w[t])
total = sum(pairs.values())
print(f'  couples formed: {total} of {len(men)} possible; unmatched by sampling noise: '
      f'{sum(abs(single_m[t]-single_w[t]) for t in types)}')
ace_heir = pairs.get(((1, 0), (0, 1)), 0) / total
both_nei = pairs.get(((1, 1), (0, 0)), 0) / total
print(f'  Ace-Heir share: simulated {100*ace_heir:.3f}%  formula {100*X(Sn, a, B):.3f}%')
print(f'  Both-Neither share: simulated {100*both_nei:.3f}%  formula {100*D(Sn, a, B):.3f}%')
diff_bg = sum(n for (i, j), n in pairs.items() if i[1] != j[1]) / total
print(f'  different-background share: simulated {100*diff_bg:.3f}%  formula {100*Mo(Sn, a, B):.3f}%')
