# Unconditional Eventual Super-Positivity, Monotonicity, and Log-Convexity of Central Derivatives of Quadratic Dirichlet $L$-Functions

This repository contains the manuscript (`paper.tex` / `paper.pdf`) and standalone zero-dependency Lean 4.16.0 formalization (`lean/`) proving unconditional eventual super-positivity, strict monotonicity (Part 1 of Sheth–Voo's Conjecture 1.5, `arXiv:2611.12152`), **unconditional eventual strict log-convexity**, variation-diminishing turning-point bounds & zero-turning-point criteria, and consecutive-derivative asymptotics for completed quadratic Dirichlet $L$-functions.

## Relation to Independent Work

Independently of this work, Gaurang Kumar (`hapybeing/sheth-voo-conjecture-1-5-proof`, Zenodo DOI `10.5281/zenodo.25092990`, 2026) proved Part 1 of Sheth–Voo's Conjecture 1.5 at $m_0(N) = \max(115, \lceil 2(\log N + 5)^2 \rceil)$, derived the Lambert-$W$ asymptotic, proved Part 2 under GRH, and noted numerically that global log-convexity fails at small $m$ (e.g., $D = -43, 173$). Our distinct, non-overlapping contributions are:
1. **Unconditional Eventual Strict Log-Convexity** $\Lambda^{(2m+2)}(\tfrac{1}{2},\chi)\Lambda^{(2m-2)}(\tfrac{1}{2},\chi) > (\Lambda^{(2m)}(\tfrac{1}{2},\chi))^2$ for all $m \ge M_{\mathrm{lc}}(q) = O((\log q)^2)$ via an elementary double-integral Cauchy–Schwarz factorization (directly complementing Kumar's observation that global log-convexity fails at small $m$);
2. **Self-contained Laguerre–Pólya–Schoenberg variation-diminishing turning-point bound** ($\le r+1$) and **single-integral zero-turning-point criterion** valid for arbitrary sign-change counts $r \ge 1$;
3. **Standalone zero-dependency Lean 4.16.0 formalization** (23 audited theorems, 0 `sorry`, 0 `Classical.choice`), complementing Kumar's Python/`mpmath` verification.

## Main Results

Let $\chi$ be a primitive quadratic Dirichlet character of conductor $q \ge 3$ and parity $\kappa \in \{0, 1\}$, with completed $L$-function $\Lambda(s,\chi) = (q/\pi)^{(s+\kappa)/2}\Gamma((s+\kappa)/2)L(s,\chi)$ and Dirichlet theta function $\theta(t,\chi) = \sum_{n=1}^{\infty} \chi(n) n^\kappa e^{-\pi n^2 t/q}$.

1. **Universal Positivity Cutoff and Head Bound (Theorem 1.2):**
   - For all $t \ge t_0(q) := q/\pi$,
     $$\frac{1}{2}\, e^{-\pi t/q} < \frac{287}{324}\, e^{-\pi t/q} \le \theta(t,\chi) \le \frac{361}{324}\, e^{-\pi t/q} < \frac{3}{2}\, e^{-\pi t/q}.$$
   - For all $t \ge 1$, $|\theta(t,\chi)| \le \frac{1}{2} q^{(1+\kappa)/2}$.

2. **Unconditional Resolution of Part 1 of Sheth–Voo's Conjecture (Theorem 1.3):**
   With explicit polylogarithmic thresholds $M_{\mathrm{pos}}(q,\kappa) \le M_{\mathrm{mon}}(q,\kappa) \le M_{\mathrm{lc}}(q,\kappa) = O((\log q)^2)$, for every primitive quadratic character $\chi$ of conductor $q \ge 3$:
   - **Eventual super-positivity:** $\Lambda^{(2m)}(\tfrac{1}{2},\chi) > 0$ for all $m \ge M_{\mathrm{pos}}(q,\kappa)$;
   - **Eventual strict monotonicity (Part 1 of Sheth–Voo's Conjecture):** $\Lambda^{(2m+2)}(\tfrac{1}{2},\chi) > \Lambda^{(2m)}(\tfrac{1}{2},\chi)$ for all $m \ge M_{\mathrm{mon}}(q,\kappa)$;
   - **Eventual strict log-convexity:** $\Lambda^{(2m+2)}(\tfrac{1}{2},\chi)\,\Lambda^{(2m-2)}(\tfrac{1}{2},\chi) > \bigl(\Lambda^{(2m)}(\tfrac{1}{2},\chi)\bigr)^2$ for all $m \ge M_{\mathrm{lc}}(q,\kappa)$.

3. **Variation-Diminishing Turning-Point Bounds and Zero-Turning-Point Criterion (Theorem 1.5):**
   - If $\theta(t,\chi)$ has $r$ sign changes on $(1,\infty)$, then $\{\Lambda^{(2m)}(\tfrac{1}{2},\chi)\}_{m \ge 0}$ has at most $r + 1$ turning points (and at most $r - 1$ if $r \ge 1$ and $t = e^2$ is a sign change of $\theta$).
   - **Generalized zero-turning-point criterion:** With $v_* := \max(1, \tfrac{1}{2}\log t_{\mathrm{last}})$ and $g_\chi(u) = 4 f_\chi(u)(u^2-1) = g_\chi^+(u) - g_\chi^-(u)$, the single $m = 0$ integral check $\int_{v_*}^\infty g_\chi(u)\,du > \int_0^{v_*} g_\chi^-(u)\,du$ certifies $\Delta_m(\chi) > 0$ for all $m \ge 0$ (zero turning points).
   - Verified numerically across ten negative-theta fundamental discriminants ($D = -67, -163, 173, 293, 437, -683, -1387, 2477, -3523, 5717$, spanning $r = 1, 2, 3$ sign changes), certifying zero turning points in every case while also documenting genuine failure of log-convexity at small $m$ ($m < m_{\mathrm{lc}} \in \{2, 3, 4\}$).

4. **Asymptotic Growth Ratio (Theorem 1.6):**
   $$\frac{\Lambda^{(2m+2)}(\tfrac{1}{2},\chi)}{\Lambda^{(2m)}(\tfrac{1}{2},\chi)} = \left(\frac{1}{2}\log\frac{2mq}{\pi}\right)^{\!2} \left(1 + O_\chi\!\left(\frac{\log\log m}{\log m}\right)\right) \qquad (m \to \infty).$$

## Lean 4.16.0 Formalization

The standalone zero-dependency Lean 4.16.0 project under `lean/` (`lean-toolchain`: `leanprover/lean4:v4.16.0`) formalizes 23 theorems covering all core discrete, rational, Bernoulli scaling, Cauchy–Schwarz, perturbation, and rescaled-monotonicity arguments. All 23 theorems compile with **0 `sorry`**, **0 `Classical.choice`**, **0 `Lean.ofReduceBool`**, and **0 custom axioms** (pure `[propext, Quot.sound]` or no axioms at all), verified by `lean/DirichletTheta/Audit.lean`.

| Paper Result | Lean 4 Theorem | Axioms |
| :--- | :--- | :--- |
| Thm. 1.2(1) | `DirichletTheta.square_minus_one_ge_three_mul` | `[propext, Quot.sound]` |
| Thm. 1.2(1) | `DirichletTheta.rational_e_cubed_gt_19` | none |
| Thm. 1.2(1) | `DirichletTheta.geom_sum_19_identity` | `[propext, Quot.sound]` |
| Thm. 1.2(1) | `DirichletTheta.tail_bound_kappa0` | `[propext, Quot.sound]` |
| Thm. 1.2(1) | `DirichletTheta.tail_bound_kappa0_half` | `[propext, Quot.sound]` |
| Thm. 1.2(1) | `DirichletTheta.arith_geom_sum_19_identity` | `[propext, Quot.sound]` |
| Thm. 1.2(1) | `DirichletTheta.tail_bound_kappa1` | `[propext, Quot.sound]` |
| Thm. 1.2(1) | `DirichletTheta.tail_bound_kappa1_half` | `[propext, Quot.sound]` |
| Thm. 1.2(1) | `DirichletTheta.theta_cutoff_lower_margin` | none |
| Thm. 1.3 (scaling) | `DirichletTheta.bernoulli_nat` | `[propext, Quot.sound]` |
| Thm. 1.3 (scaling) | `DirichletTheta.bernoulli_doubling` | `[propext, Quot.sound]` |
| Thm. 1.3 (scaling) | `DirichletTheta.bernoulli_iterated_doubling` | `[propext, Quot.sound]` |
| Thm. 1.3 (scaling) | `DirichletTheta.polylog_threshold_scaling` | `[propext, Quot.sound]` |
| Thm. 1.3 (scaling) | `DirichletTheta.polylog_even_scaling` | `[propext, Quot.sound]` |
| Thm. 1.3 (scaling) | `DirichletTheta.polylog_overtaking` | `[propext, Quot.sound]` |
| Thm. 1.3 (scaling) | `DirichletTheta.bernoulli_exponential_domination` | `[propext, Quot.sound]` |
| Thm. 1.3(1) | `DirichletTheta.signed_moment_eventual_positivity` | `[propext, Quot.sound]` |
| Thm. 1.3(2) | `DirichletTheta.signed_moment_eventual_monotonicity` | `[propext, Quot.sound]` |
| Thm. 1.3(3) | `DirichletTheta.discrete_cauchy_schwarz_identity` | `[propext, Quot.sound]` |
| Thm. 1.3(3) | `DirichletTheta.discrete_log_convexity_cauchy_schwarz` | `[propext, Quot.sound]` |
| Thm. 1.3(3) | `DirichletTheta.perturbed_signed_log_convexity` | `[propext, Quot.sound]` |
| Thm. 1.3(3) | `DirichletTheta.signed_moment_eventual_log_convexity_polylog` | `[propext, Quot.sound]` |
| Thm. 1.5(3) | `DirichletTheta.ztp_monotonicity_criterion` | `[propext, Quot.sound]` |

## Build Instructions

### Lean 4.16.0 Verification & Axiom Audit
```powershell
cd lean
lake build
```
On Windows with `elan` installed under `%USERPROFILE%\.elan\bin`:
```powershell
$env:PATH = "$env:USERPROFILE\.elan\bin;" + $env:PATH
cd lean
lake build
```
Building `DirichletTheta.Audit` prints the exact axiom list for every theorem above.

### LaTeX Manuscript
```powershell
pdflatex paper.tex
pdflatex paper.tex
pdflatex paper.tex
```

## Directory Layout

- `paper.tex` — LaTeX source (`amsart`, zero warnings, zero overfull/underfull hboxes)
- `paper.pdf` — Compiled 15-page manuscript
- `README.md` — Summary, theorem table, and build instructions
- `lean/lean-toolchain` — `leanprover/lean4:v4.16.0`
- `lean/lakefile.toml` — Zero-dependency Lake project configuration
- `lean/DirichletTheta.lean` — Complete Lean 4.16.0 formalization (23 theorems)
- `lean/DirichletTheta/Audit.lean` — `#print axioms` audit for all 23 theorems
