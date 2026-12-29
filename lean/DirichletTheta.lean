/-
  DirichletTheta.lean
  Standalone zero-dependency Lean 4.16.0 formalization of the algebraic,
  combinatorial, and analytic inequalities underlying:
    "Unconditional Eventual Super-Positivity, Monotonicity, and Log-Convexity
     of Derivatives of Quadratic Dirichlet L-Functions"

  Zero external dependencies, zero `sorry`, zero `Classical.choice`,
  zero `Lean.ofReduceBool`.
-/

namespace DirichletTheta

/-! ## Elementary Auxiliary Lemmas -/

private theorem nat_pow_pos {a : Nat} (ha : 0 < a) (k : Nat) : 0 < a ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

private theorem int_pow_two (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem int_pow_add (x : Int) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero =>
    rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.ofNat_nonneg (n * n)
  | negSucc n =>
    have : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := rfl
    rw [this]
    exact Int.ofNat_nonneg _

private theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by
  induction k with
  | zero => exact Int.le_of_lt Int.zero_lt_one
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx

private theorem int_pow_ge_one {x : Int} (hx : 1 ≤ x) (k : Nat) : 1 ≤ x ^ k := by
  induction k with
  | zero => exact Int.le_refl 1
  | succ n ih =>
    rw [Int.pow_succ]
    have h := Int.mul_le_mul ih hx (by omega) (by omega)
    omega

/-! ## Section 1: Exponent Comparison & Rational Geometric Tail Bounds (Theorem 1) -/

/-- Exact exponent comparison `n^2 - 1 ≥ 3 * (n - 1)` for all `n ≥ 2`. -/
theorem square_minus_one_ge_three_mul (n : Nat) (hn : n ≥ 2) :
    n * n - 1 ≥ 3 * (n - 1) := by
  have h1 : n * n = (n - 1) * (n + 1) + 1 := by
    generalize hk : n - 1 = k
    have hnk : n = k + 1 := by omega
    subst hnk
    calc
      (k + 1) * (k + 1) = k * (k + 1) + 1 * (k + 1) := Nat.add_mul k 1 (k + 1)
      _ = (k * k + k * 1) + (k + 1) := by rw [Nat.mul_add, Nat.one_mul]
      _ = (k * k + k * 2) + 1 := by omega
      _ = k * (k + 2) + 1 := by rw [Nat.mul_add]
  have h2 : n * n - 1 = (n - 1) * (n + 1) := by omega
  rw [h2]
  have h3 : 3 ≤ n + 1 := by omega
  have h4 : (n - 1) * 3 ≤ (n - 1) * (n + 1) := Nat.mul_le_mul_left (n - 1) h3
  rw [Nat.mul_comm] at h4
  exact h4

/-- Exact rational verification that `(27/10)^3 > 19` (used with `e > 27/10` to get `e^3 > 19`). -/
theorem rational_e_cubed_gt_19 : (27 : Int) ^ 3 > 19 * (10 : Int) ^ 3 := by
  decide

/-- Cleared-denominator partial sum `∑_{k=1}^N 19^(N-k)` for `∑_{k=1}^N (1/19)^k`. -/
def geomSum19 : Nat → Nat
  | 0 => 0
  | n + 1 => 19 * geomSum19 n + 1

/-- Exact closed-form identity `18 * ∑_{k=1}^N 19^(N-k) + 1 = 19^N`. -/
theorem geom_sum_19_identity (N : Nat) :
    18 * geomSum19 N + 1 = 19 ^ N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [geomSum19, Nat.pow_succ]
    omega

/-- For all `N`, `∑_{k=1}^N (1/19)^k < 1/18` in cleared integer form. -/
theorem tail_bound_kappa0 (N : Nat) : 18 * geomSum19 N < 19 ^ N := by
  have h := geom_sum_19_identity N
  omega

/-- For all `N`, `∑_{k=1}^N (1/19)^k < 1/2` in cleared integer form. -/
theorem tail_bound_kappa0_half (N : Nat) : 2 * geomSum19 N < 19 ^ N := by
  have h := tail_bound_kappa0 N
  omega

/-- Cleared-denominator partial sum `∑_{k=1}^N (k+1) * 19^(N-k)` for `∑_{k=1}^N (k+1)*(1/19)^k`. -/
def arithGeomSum19 : Nat → Nat
  | 0 => 0
  | n + 1 => 19 * arithGeomSum19 n + (n + 2)

/-- Exact closed-form identity `324 * ∑_{k=1}^N (k+1) 19^(N-k) + 18*(N+1) + 19 = 37 * 19^N`. -/
theorem arith_geom_sum_19_identity (N : Nat) :
    324 * arithGeomSum19 N + 18 * (N + 1) + 19 = 37 * 19 ^ N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [arithGeomSum19, Nat.pow_succ]
    omega

/-- For all `N`, `∑_{k=1}^N (k+1)*(1/19)^k < 37/324` in cleared integer form. -/
theorem tail_bound_kappa1 (N : Nat) : 324 * arithGeomSum19 N < 37 * 19 ^ N := by
  have h := arith_geom_sum_19_identity N
  omega

/-- For all `N`, `∑_{k=1}^N (k+1)*(1/19)^k < 1/2` in cleared integer form. -/
theorem tail_bound_kappa1_half (N : Nat) : 2 * arithGeomSum19 N < 19 ^ N := by
  have h := tail_bound_kappa1 N
  omega

/-- Exact margin `1 - 37/324 = 287/324 > 1/2` certifying `θ(t, χ) ≥ (1/2) e^{-πt/q}`. -/
theorem theta_cutoff_lower_margin : (324 : Nat) - 37 > 324 / 2 := by
  decide

/-! ## Section 2: Bernoulli Inequality & Polylogarithmic Domination (Theorem 2 Core) -/

/-- Cleared-denominator Bernoulli inequality: `u^k + k * d * u^(k-1) ≤ (u + d)^k`. -/
theorem bernoulli_nat (u d k : Nat) :
    u ^ k + k * d * u ^ (k - 1) ≤ (u + d) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      simp [Nat.pow_one]
    | succ m =>
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at ih
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub2]
      have hmul : (u + d) * (u ^ (m + 1) + (m + 1) * d * u ^ m) ≤
          (u + d) * (u + d) ^ (m + 1) :=
        Nat.mul_le_mul_left (u + d) ih
      have hstep : (u + d) * (u + d) ^ (m + 1) = (u + d) ^ (m + 2) := by
        rw [Nat.pow_succ (u + d) (m + 1), Nat.mul_comm]
      rw [hstep] at hmul
      have hu2 : u * u ^ (m + 1) = u ^ (m + 2) := by
        rw [Nat.pow_succ u (m + 1), Nat.mul_comm]
      have h1 : u * ((m + 1) * d * u ^ m) = (m + 1) * d * u ^ (m + 1) := by
        calc
          u * ((m + 1) * d * u ^ m) = ((m + 1) * d) * (u * u ^ m) := by
            rw [Nat.mul_left_comm, Nat.mul_assoc]
          _ = (m + 1) * d * u ^ (m + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm u (u ^ m)]
      have h3 : (m + 2) * d * u ^ (m + 1) =
          (m + 1) * d * u ^ (m + 1) + d * u ^ (m + 1) := by
        calc
          (m + 2) * d * u ^ (m + 1) = ((m + 1) + 1) * d * u ^ (m + 1) := rfl
          _ = ((m + 1) * d + 1 * d) * u ^ (m + 1) := by rw [Nat.add_mul]
          _ = (m + 1) * d * u ^ (m + 1) + d * u ^ (m + 1) := by
            rw [Nat.one_mul, Nat.add_mul]
      have hle : u ^ (m + 2) + (m + 2) * d * u ^ (m + 1) ≤
          (u + d) * (u ^ (m + 1) + (m + 1) * d * u ^ m) := by
        rw [Nat.mul_add, Nat.add_mul u d (u ^ (m + 1)),
            Nat.add_mul u d ((m + 1) * d * u ^ m), hu2, h1, h3]
        omega
      exact Nat.le_trans hle hmul

/-- Doubling from Bernoulli: `2 * u^u ≤ (u + 1)^u` for every `u ≥ 1`. -/
theorem bernoulli_doubling (u : Nat) (hu : u ≥ 1) :
    2 * u ^ u ≤ (u + 1) ^ u := by
  have hb := bernoulli_nat u 1 u
  have hpow : u * 1 * u ^ (u - 1) = u ^ u := by
    rw [Nat.mul_one]
    have h1 : u = (u - 1) + 1 := by omega
    conv => rhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
    rw [← h1]
  rw [hpow] at hb
  omega

/-- Auxiliary monotonicity of powers on `Nat`. -/
theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Iterated doubling: `2^r * u^(r*u) ≤ (u + 1)^(r*u)` for all `u ≥ 1`, `r : Nat`. -/
theorem bernoulli_iterated_doubling (u r : Nat) (hu : u ≥ 1) :
    2 ^ r * u ^ (r * u) ≤ (u + 1) ^ (r * u) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hru : (k + 1) * u = k * u + u := by rw [Nat.add_mul, Nat.one_mul]
    rw [hru, Nat.pow_succ, Nat.pow_add, Nat.pow_add]
    have hd := bernoulli_doubling u hu
    have hmul := Nat.mul_le_mul ih hd
    have hrearr : (2 ^ k * u ^ (k * u)) * (2 * u ^ u) =
        2 ^ k * 2 * (u ^ (k * u) * u ^ u) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (u ^ (k * u)) 2, ← Nat.mul_assoc]
    rw [hrearr] at hmul
    exact hmul

/-- Polylogarithmic threshold scaling: whenever `k ≥ r * u` (with `u ≥ 1`),
    `2^r * u^k ≤ (u + 1)^k`. Applied with `u = O(log q)` and `r = O(log q)`,
    this yields the explicit `O((log q)^2)` threshold of Theorem 2. -/
theorem polylog_threshold_scaling (u r k : Nat) (hu : u ≥ 1) (hk : k ≥ r * u) :
    2 ^ r * u ^ k ≤ (u + 1) ^ k := by
  have hsplit : k = r * u + (k - r * u) := by omega
  rw [hsplit, Nat.pow_add, Nat.pow_add]
  have h1 := bernoulli_iterated_doubling u r hu
  have h2 : u ^ (k - r * u) ≤ (u + 1) ^ (k - r * u) :=
    nat_pow_le_pow_left (Nat.le_succ u) (k - r * u)
  have h3 := Nat.mul_le_mul h1 h2
  rw [Nat.mul_assoc] at h3
  exact h3

/-- Even-power polylogarithmic scaling: whenever `2 * m ≥ r * u0` and `u1 ≥ u0 + 1`,
    `2^r * u0^(2*m) ≤ u1^(2*m)`. -/
theorem polylog_even_scaling (u0 u1 r m : Nat) (hu : u0 ≥ 1) (hstep : u1 ≥ u0 + 1)
    (hm : 2 * m ≥ r * u0) :
    2 ^ r * u0 ^ (2 * m) ≤ u1 ^ (2 * m) := by
  have h1 := polylog_threshold_scaling u0 r (2 * m) hu hm
  have h2 : (u0 + 1) ^ (2 * m) ≤ u1 ^ (2 * m) := nat_pow_le_pow_left hstep (2 * m)
  exact Nat.le_trans h1 h2

/-- Polylogarithmic overtaking: if `C < 2^r` and `2 * m ≥ r * u0`, then
    `C * u0^(2*m) < u1^(2*m)` for any `u1 ≥ u0 + 1`, `u0 ≥ 1`. -/
theorem polylog_overtaking (u0 u1 C r m : Nat) (hu : u0 ≥ 1) (hstep : u1 ≥ u0 + 1)
    (hC : C < 2 ^ r) (hm : 2 * m ≥ r * u0) :
    C * u0 ^ (2 * m) < u1 ^ (2 * m) := by
  have hpos : 0 < u0 ^ (2 * m) := nat_pow_pos (by omega) (2 * m)
  have hlt : C * u0 ^ (2 * m) < 2 ^ r * u0 ^ (2 * m) :=
    Nat.mul_lt_mul_of_pos_right hC hpos
  exact Nat.lt_of_lt_of_le hlt (polylog_even_scaling u0 u1 r m hu hstep hm)

/-- Explicit Bernoulli overtaking: for all `u ≥ 1`, `d ≥ 1`, `C : Nat`,
    `C * u^k < (u + d)^k` holds for every `k ≥ C * u / d + 1`. -/
theorem bernoulli_exponential_domination (u d C k : Nat) (hu : u ≥ 1) (hd : d ≥ 1)
    (hk : k ≥ C * u / d + 1) :
    C * u ^ k < (u + d) ^ k := by
  have hk1 : k ≥ 1 := Nat.le_trans (Nat.le_add_left 1 (C * u / d)) hk
  have hb := bernoulli_nat u d k
  have hdiv : C * u < k * d := by
    have hq : C * u / d * d + C * u % d = C * u := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (C * u) d
    have hmod : C * u % d < d := Nat.mod_lt (C * u) hd
    have hkd : (C * u / d + 1) * d ≤ k * d := Nat.mul_le_mul_right d hk
    rw [Nat.add_mul, Nat.one_mul] at hkd
    omega
  have hpos : 0 < u ^ (k - 1) := nat_pow_pos (by omega) (k - 1)
  have hmul : C * u * u ^ (k - 1) < k * d * u ^ (k - 1) :=
    Nat.mul_lt_mul_of_pos_right hdiv hpos
  have hpow : u * u ^ (k - 1) = u ^ k := by
    have h1 : k = (k - 1) + 1 := by omega
    conv => rhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
  rw [Nat.mul_assoc, hpow] at hmul
  omega

/-! ## Section 3: Abstract Signed-Moment Eventual Positivity & Monotonicity (Theorem 2 Parts 1 & 2) -/

private theorem int_ofNat_lt {a b : Nat} (h : a < b) : (a : Int) < (b : Int) :=
  Int.ofNat_lt.mpr h

private theorem int_ofNat_pow (a k : Nat) : ((a ^ k : Nat) : Int) = (a : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.ofNat_mul, ih]

/-- Abstract signed-moment eventual positivity with polylogarithmic threshold:
    if `L m = P m + E m` with `P m ≥ B * u1^(2m)` and `E m ≥ -A * u0^(2m)`,
    and `A < B * 2^r`, then `P m + E m > 0` for all `2 * m ≥ r * u0`. -/
theorem signed_moment_eventual_positivity
    (P E : Nat → Int) (u0 u1 A B r m : Nat)
    (hu0 : u0 ≥ 1) (hstep : u1 ≥ u0 + 1)
    (hP : P m ≥ (B : Int) * (u1 : Int) ^ (2 * m))
    (hE : -((A : Int) * (u0 : Int) ^ (2 * m)) ≤ E m)
    (hAB : A < B * 2 ^ r) (hm : 2 * m ≥ r * u0) :
    P m + E m > 0 := by
  have hscale := polylog_even_scaling u0 u1 r m hu0 hstep hm
  have hpos : 0 < u0 ^ (2 * m) := nat_pow_pos (by omega) (2 * m)
  have h1 : A * u0 ^ (2 * m) < B * 2 ^ r * u0 ^ (2 * m) :=
    Nat.mul_lt_mul_of_pos_right hAB hpos
  have h2 : B * (2 ^ r * u0 ^ (2 * m)) ≤ B * u1 ^ (2 * m) :=
    Nat.mul_le_mul_left B hscale
  rw [Nat.mul_assoc] at h1
  have hnat : A * u0 ^ (2 * m) < B * u1 ^ (2 * m) := Nat.lt_of_lt_of_le h1 h2
  have hint : (A : Int) * (u0 : Int) ^ (2 * m) < (B : Int) * (u1 : Int) ^ (2 * m) := by
    rw [← int_ofNat_pow, ← int_ofNat_pow, ← Int.ofNat_mul, ← Int.ofNat_mul]
    exact int_ofNat_lt hnat
  omega

/-- Abstract signed-moment eventual strict monotonicity (Part 1 of Sheth–Voo's Conjecture):
    if `L (m + 1) - L m = P_diff m + E_diff m` with `P_diff m ≥ B * u1^(2m)` and
    `E_diff m ≥ -A * u0^(2m)`, and `A < B * 2^r`, then `L (m + 1) > L m` for all `2 * m ≥ r * u0`. -/
theorem signed_moment_eventual_monotonicity
    (L P_diff E_diff : Nat → Int) (u0 u1 A B r m : Nat)
    (hu0 : u0 ≥ 1) (hstep : u1 ≥ u0 + 1)
    (hdecomp : L (m + 1) - L m = P_diff m + E_diff m)
    (hP : P_diff m ≥ (B : Int) * (u1 : Int) ^ (2 * m))
    (hE : -((A : Int) * (u0 : Int) ^ (2 * m)) ≤ E_diff m)
    (hAB : A < B * 2 ^ r) (hm : 2 * m ≥ r * u0) :
    L (m + 1) > L m := by
  have hpos := signed_moment_eventual_positivity P_diff E_diff u0 u1 A B r m
    hu0 hstep hP hE hAB hm
  omega

/-! ## Section 4: Discrete Cauchy–Schwarz & Perturbed Log-Convexity (Theorem 2 Part 3) -/

/-- Zero-dependency finite sum over `Fin n → Int`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

private theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

private theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

private theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih, Int.mul_add]

private theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih, Int.add_mul]

private theorem finSum_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last k)
    omega

/-- Exact discrete Lagrange / Cauchy–Schwarz double-sum identity:
    `2 * (∑ w_i a_i^2)(∑ w_j) - 2 * (∑ w_i a_i)^2 = ∑_{i,j} w_i w_j (a_i - a_j)^2`. -/
theorem discrete_cauchy_schwarz_identity (n : Nat) (w a : Fin n → Int) :
    2 * finSum n (fun i => w i * a i * a i) * finSum n w -
      2 * (finSum n (fun i => w i * a i)) ^ 2 =
    finSum n (fun i => finSum n (fun j => w i * w j * (a i - a j) ^ 2)) := by
  have hterm : ∀ i j : Fin n,
      w i * w j * (a i - a j) ^ 2 =
      (w i * a i * a i) * w j - 2 * (w i * a i) * (w j * a j) + w i * (w j * a j * a j) := by
    intro i j
    have hsq : (a i - a j) ^ 2 = a i * a i - 2 * a i * a j + a j * a j := by
      rw [int_pow_two]
      have h1 : (a i - a j) * (a i - a j) =
          a i * a i - a i * a j - (a j * a i - a j * a j) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [h1]
      have hcomm : a j * a i = a i * a j := Int.mul_comm (a j) (a i)
      rw [hcomm]
      have h2 : 2 * a i * a j = a i * a j + a i * a j := by
        rw [Int.mul_assoc]
        omega
      omega
    rw [hsq, Int.mul_add, Int.mul_sub]
    have t1 : w i * w j * (a i * a i) = w i * a i * a i * w j := by
      calc
        w i * w j * (a i * a i) = w i * (w j * (a i * a i)) := Int.mul_assoc _ _ _
        _ = w i * ((a i * a i) * w j) := by rw [Int.mul_comm (w j) (a i * a i)]
        _ = w i * (a i * a i) * w j := (Int.mul_assoc (w i) (a i * a i) (w j)).symm
        _ = w i * a i * a i * w j := by rw [← Int.mul_assoc (w i) (a i) (a i)]
    have t2 : w i * w j * (2 * a i * a j) = 2 * (w i * a i) * (w j * a j) := by
      calc
        w i * w j * (2 * a i * a j) = w i * w j * (2 * (a i * a j)) := by rw [Int.mul_assoc 2]
        _ = 2 * (w i * w j * (a i * a j)) := Int.mul_left_comm _ 2 _
        _ = 2 * (w i * (w j * (a i * a j))) := by rw [Int.mul_assoc (w i)]
        _ = 2 * (w i * (a i * (w j * a j))) := by rw [Int.mul_left_comm (w j) (a i)]
        _ = 2 * ((w i * a i) * (w j * a j)) := by rw [← Int.mul_assoc (w i) (a i)]
        _ = 2 * (w i * a i) * (w j * a j) := (Int.mul_assoc 2 (w i * a i) (w j * a j)).symm
    have t3 : w i * w j * (a j * a j) = w i * (w j * a j * a j) := by
      calc
        w i * w j * (a j * a j) = w i * (w j * (a j * a j)) := Int.mul_assoc _ _ _
        _ = w i * (w j * a j * a j) := by rw [← Int.mul_assoc (w j) (a j) (a j)]
    rw [t1, t2, t3]
  have hrhs :
      finSum n (fun i => finSum n (fun j => w i * w j * (a i - a j) ^ 2)) =
      finSum n (fun i =>
        finSum n (fun j => (w i * a i * a i) * w j) -
        finSum n (fun j => 2 * (w i * a i) * (w j * a j)) +
        finSum n (fun j => w i * (w j * a j * a j))) := by
    congr 1
    funext i
    rw [← finSum_sub, ← finSum_add]
    congr 1
    funext j
    exact hterm i j
  rw [hrhs, finSum_add, finSum_sub]
  have s1 : finSum n (fun i => finSum n (fun j => (w i * a i * a i) * w j)) =
      finSum n (fun i => w i * a i * a i) * finSum n w := by
    have : (fun i => finSum n (fun j => (w i * a i * a i) * w j)) =
        (fun i => (w i * a i * a i) * finSum n w) := by
      funext i; exact finSum_mul_left n (w i * a i * a i) w
    rw [this, finSum_mul_right]
  have s2 : finSum n (fun i => finSum n (fun j => 2 * (w i * a i) * (w j * a j))) =
      2 * (finSum n (fun i => w i * a i)) ^ 2 := by
    have : (fun i => finSum n (fun j => 2 * (w i * a i) * (w j * a j))) =
        (fun i => 2 * (w i * a i) * finSum n (fun j => w j * a j)) := by
      funext i; exact finSum_mul_left n (2 * (w i * a i)) (fun j => w j * a j)
    rw [this, finSum_mul_right, finSum_mul_left, Int.mul_assoc, int_pow_two]
  have s3 : finSum n (fun i => finSum n (fun j => w i * (w j * a j * a j))) =
      finSum n w * finSum n (fun j => w j * a j * a j) := by
    have : (fun i => finSum n (fun j => w i * (w j * a j * a j))) =
        (fun i => w i * finSum n (fun j => w j * a j * a j)) := by
      funext i; exact finSum_mul_left n (w i) (fun j => w j * a j * a j)
    rw [this, finSum_mul_right]
  rw [s1, s2, s3]
  have hcomm : finSum n w * finSum n (fun j => w j * a j * a j) =
      finSum n (fun i => w i * a i * a i) * finSum n w :=
    Int.mul_comm _ _
  rw [hcomm]
  have h2 : 2 * finSum n (fun i => w i * a i * a i) * finSum n w =
      finSum n (fun i => w i * a i * a i) * finSum n w +
      finSum n (fun i => w i * a i * a i) * finSum n w := by
    rw [Int.mul_assoc]
    omega
  omega

/-- Discrete weighted Cauchy–Schwarz log-convexity inequality:
    for nonnegative weights `w`, `(∑ w_i a_i)^2 ≤ (∑ w_i a_i^2)(∑ w_i)`. -/
theorem discrete_log_convexity_cauchy_schwarz (n : Nat) (w a : Fin n → Int)
    (hw : ∀ i, 0 ≤ w i) :
    (finSum n (fun i => w i * a i)) ^ 2 ≤
      finSum n (fun i => w i * a i * a i) * finSum n w := by
  have hid := discrete_cauchy_schwarz_identity n w a
  have hnn : 0 ≤ finSum n (fun i => finSum n (fun j => w i * w j * (a i - a j) ^ 2)) := by
    apply finSum_nonneg
    intro i
    apply finSum_nonneg
    intro j
    have hwij : 0 ≤ w i * w j := Int.mul_nonneg (hw i) (hw j)
    have hsq : 0 ≤ (a i - a j) ^ 2 := by
      rw [int_pow_two]
      exact int_mul_self_nonneg (a i - a j)
    exact Int.mul_nonneg hwij hsq
  rw [← hid] at hnn
  have h2 : 2 * (finSum n (fun i => w i * a i)) ^ 2 ≤
      2 * (finSum n (fun i => w i * a i * a i) * finSum n w) := by
    rw [← Int.mul_assoc]
    omega
  omega

/-- Helper: integer power monotonicity for `u0 ≥ 1`. -/
private theorem int_pow_mono {u0 : Int} (hu0 : 1 ≤ u0) {a b : Nat} (hab : a ≤ b) :
    u0 ^ a ≤ u0 ^ b := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, int_pow_add]
  have h1 : 1 ≤ u0 ^ (b - a) := int_pow_ge_one hu0 (b - a)
  have ha : 0 ≤ u0 ^ a := int_pow_nonneg (by omega) a
  have hmul := Int.mul_le_mul_of_nonneg_left h1 ha
  omega

/-- Helper: absolute-value bound for product `x * y`. -/
private theorem abs_mul_bound {x y B C : Int}
    (hx1 : -B ≤ x) (hx2 : x ≤ B) (hy1 : -C ≤ y) (hy2 : y ≤ C) :
    -(B * C) ≤ x * y ∧ x * y ≤ B * C := by
  have hB : 0 ≤ B := by omega
  have hC : 0 ≤ C := by omega
  have h1 : 0 ≤ (B - x) * (C - y) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (B + x) * (C + y) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (B - x) * (C + y) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (B + x) * (C - y) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (B - x) * (C - y) + (B + x) * (C + y) = 2 * (B * C + x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e2 : (B - x) * (C + y) + (B + x) * (C - y) = 2 * (B * C - x * y) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_sub]
    omega
  exact ⟨by omega, by omega⟩

/-- Perturbed signed-measure strict log-convexity theorem (exact algebraic core of Theorem 2(3)):
    When the positive-tail Cauchy–Schwarz gap dominates `6 * A * u0^(2m+2) * P_{m+1}`,
    the perturbed signed moments satisfy `(P_{m+1} + E_{m+1})(P_{m-1} + E_{m-1}) > (P_m + E_m)^2`. -/
theorem perturbed_signed_log_convexity
    (Pm1 Pm Pp1 Em1 Em Ep1 A c u0 u1 : Int) (m : Nat)
    (hm : m ≥ 1) (hA : 0 ≤ A) (hu0 : 1 ≤ u0)
    (hPm1_pos : 0 < Pm1) (hP_mono1 : Pm1 ≤ Pm) (hP_mono2 : Pm ≤ Pp1)
    (hEm1_lo : -(A * u0 ^ (2 * (m - 1))) ≤ Em1) (hEm1_hi : Em1 ≤ A * u0 ^ (2 * (m - 1)))
    (hEm_lo : -(A * u0 ^ (2 * m)) ≤ Em) (hEm_hi : Em ≤ A * u0 ^ (2 * m))
    (hEp1_lo : -(A * u0 ^ (2 * (m + 1))) ≤ Ep1) (hEp1_hi : Ep1 ≤ A * u0 ^ (2 * (m + 1)))
    (hdomP : A * u0 ^ (2 * (m + 1)) ≤ Pp1)
    (hgap : Pp1 * Pm1 - Pm ^ 2 ≥ c * u1 ^ (2 * (m - 1)) * Pp1)
    (hwin : c * u1 ^ (2 * (m - 1)) > 6 * A * u0 ^ (2 * (m + 1))) :
    (Pp1 + Ep1) * (Pm1 + Em1) > (Pm + Em) ^ 2 := by
  have hPp1_pos : 0 < Pp1 := by omega
  have hPm_pos : 0 < Pm := by omega
  let M := A * u0 ^ (2 * (m + 1))
  have hp1 : u0 ^ (2 * (m - 1)) ≤ u0 ^ (2 * (m + 1)) := int_pow_mono hu0 (by omega)
  have hp2 : u0 ^ (2 * m) ≤ u0 ^ (2 * (m + 1)) := int_pow_mono hu0 (by omega)
  have hM1 : A * u0 ^ (2 * (m - 1)) ≤ M := Int.mul_le_mul_of_nonneg_left hp1 hA
  have hM2 : A * u0 ^ (2 * m) ≤ M := Int.mul_le_mul_of_nonneg_left hp2 hA
  have hEm1_M : -M ≤ Em1 ∧ Em1 ≤ M := ⟨by omega, by omega⟩
  have hEm_M : -M ≤ Em ∧ Em ≤ M := ⟨by omega, by omega⟩
  have hEp1_M : -M ≤ Ep1 ∧ Ep1 ≤ M := ⟨hEp1_lo, hEp1_hi⟩
  have hM_nonneg : 0 ≤ M := by
    have : 0 ≤ u0 ^ (2 * (m + 1)) := by
      have := int_pow_mono hu0 (Nat.zero_le (2 * (m + 1)))
      simp only [Int.pow_zero] at this
      omega
    exact Int.mul_nonneg hA this
  have t1 : -(M * Pp1) ≤ Pp1 * Em1 := by
    have h := Int.mul_le_mul_of_nonneg_left hEm1_M.1 (by omega : 0 ≤ Pp1)
    rw [Int.mul_neg, Int.mul_comm Pp1 M] at h
    exact h
  have t2 : -(M * Pp1) ≤ Pm1 * Ep1 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hEp1_M.1 (by omega : 0 ≤ Pm1)
    have h2 : M * Pm1 ≤ M * Pp1 := Int.mul_le_mul_of_nonneg_left (by omega) hM_nonneg
    rw [Int.mul_neg, Int.mul_comm Pm1 M] at h1
    omega
  have t3 : -(2 * (M * Pp1)) ≤ -(2 * Pm * Em) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hEm_M.2 (by omega : 0 ≤ Pm)
    have h2 : M * Pm ≤ M * Pp1 := Int.mul_le_mul_of_nonneg_left hP_mono2 hM_nonneg
    rw [Int.mul_comm Pm M] at h1
    have h3 : 2 * Pm * Em = 2 * (Pm * Em) := Int.mul_assoc 2 Pm Em
    omega
  have t4 : -(M * Pp1) ≤ Ep1 * Em1 := by
    have hprod := abs_mul_bound hEp1_M.1 hEp1_M.2 hEm1_M.1 hEm1_M.2
    have hMM : M * M ≤ M * Pp1 := Int.mul_le_mul_of_nonneg_left hdomP hM_nonneg
    omega
  have t5 : -(M * Pp1) ≤ -(Em ^ 2) := by
    have hprod := abs_mul_bound hEm_M.1 hEm_M.2 hEm_M.1 hEm_M.2
    have hsq : Em ^ 2 = Em * Em := int_pow_two Em
    have hMM : M * M ≤ M * Pp1 := Int.mul_le_mul_of_nonneg_left hdomP hM_nonneg
    omega
  have hstrict : 6 * M * Pp1 < c * u1 ^ (2 * (m - 1)) * Pp1 := by
    have h6 : 6 * M = 6 * A * u0 ^ (2 * (m + 1)) := by
      dsimp only [M]
      rw [Int.mul_assoc]
    rw [h6]
    exact Int.mul_lt_mul_of_pos_right hwin hPp1_pos
  have hexp : (Pp1 + Ep1) * (Pm1 + Em1) - (Pm + Em) ^ 2 =
      (Pp1 * Pm1 - Pm ^ 2) + Pp1 * Em1 + Pm1 * Ep1 - 2 * Pm * Em + Ep1 * Em1 - Em ^ 2 := by
    have hsq1 : (Pm + Em) ^ 2 = Pm ^ 2 + 2 * Pm * Em + Em ^ 2 := by
      rw [int_pow_two, int_pow_two, int_pow_two]
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hcomm : Em * Pm = Pm * Em := Int.mul_comm Em Pm
      have h2 : 2 * Pm * Em = Pm * Em + Pm * Em := by
        rw [Int.mul_assoc]; omega
      omega
    have hprod1 : (Pp1 + Ep1) * (Pm1 + Em1) =
        Pp1 * Pm1 + Pp1 * Em1 + Pm1 * Ep1 + Ep1 * Em1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Ep1 Pm1]
      omega
    omega
  have h6M : 6 * M * Pp1 = 6 * (M * Pp1) := Int.mul_assoc 6 M Pp1
  omega

/-- Polylogarithmic threshold theorem for perturbed strict log-convexity:
    combining `perturbed_signed_log_convexity` with `polylog_even_scaling` proves
    `(P_{m+1} + E_{m+1})(P_{m-1} + E_{m-1}) > (P_m + E_m)^2` once `2*(m-1) ≥ r * u0`
    and `6 * A * u0^4 < c * 2^r` (an explicit `O((log q)^2)` threshold). -/
theorem signed_moment_eventual_log_convexity_polylog
    (Pm1 Pm Pp1 Em1 Em Ep1 : Int) (A c u0 u1 r m : Nat)
    (hm : m ≥ 1) (hu0 : u0 ≥ 1) (hstep : u1 ≥ u0 + 1)
    (hPm1_pos : 0 < Pm1) (hP_mono1 : Pm1 ≤ Pm) (hP_mono2 : Pm ≤ Pp1)
    (hEm1_lo : -((A : Int) * (u0 : Int) ^ (2 * (m - 1))) ≤ Em1)
    (hEm1_hi : Em1 ≤ (A : Int) * (u0 : Int) ^ (2 * (m - 1)))
    (hEm_lo : -((A : Int) * (u0 : Int) ^ (2 * m)) ≤ Em)
    (hEm_hi : Em ≤ (A : Int) * (u0 : Int) ^ (2 * m))
    (hEp1_lo : -((A : Int) * (u0 : Int) ^ (2 * (m + 1))) ≤ Ep1)
    (hEp1_hi : Ep1 ≤ (A : Int) * (u0 : Int) ^ (2 * (m + 1)))
    (hdomP : (A : Int) * (u0 : Int) ^ (2 * (m + 1)) ≤ Pp1)
    (hgap : Pp1 * Pm1 - Pm ^ 2 ≥ (c : Int) * (u1 : Int) ^ (2 * (m - 1)) * Pp1)
    (hAC : 6 * A * u0 ^ 4 < c * 2 ^ r)
    (hpoly : 2 * (m - 1) ≥ r * u0) :
    (Pp1 + Ep1) * (Pm1 + Em1) > (Pm + Em) ^ 2 := by
  have hscale := polylog_even_scaling u0 u1 r (m - 1) hu0 hstep hpoly
  have hpos : 0 < u0 ^ (2 * (m - 1)) := nat_pow_pos (by omega) (2 * (m - 1))
  have h1 : 6 * A * u0 ^ 4 * u0 ^ (2 * (m - 1)) < c * 2 ^ r * u0 ^ (2 * (m - 1)) :=
    Nat.mul_lt_mul_of_pos_right hAC hpos
  have h2 : c * (2 ^ r * u0 ^ (2 * (m - 1))) ≤ c * u1 ^ (2 * (m - 1)) :=
    Nat.mul_le_mul_left c hscale
  rw [Nat.mul_assoc c] at h1
  have hnat : 6 * A * u0 ^ 4 * u0 ^ (2 * (m - 1)) < c * u1 ^ (2 * (m - 1)) :=
    Nat.lt_of_lt_of_le h1 h2
  have hexp : 2 * (m + 1) = 4 + 2 * (m - 1) := by omega
  have hpow : u0 ^ 4 * u0 ^ (2 * (m - 1)) = u0 ^ (2 * (m + 1)) := by
    rw [← Nat.pow_add, hexp]
  rw [Nat.mul_assoc (6 * A), hpow] at hnat
  have hwin : (c : Int) * (u1 : Int) ^ (2 * (m - 1)) >
      6 * (A : Int) * (u0 : Int) ^ (2 * (m + 1)) := by
    have hint := int_ofNat_lt hnat
    rw [Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, int_ofNat_pow, int_ofNat_pow] at hint
    exact hint
  exact perturbed_signed_log_convexity Pm1 Pm Pp1 Em1 Em Ep1 (A : Int) (c : Int)
    (u0 : Int) (u1 : Int) m hm (Int.ofNat_nonneg A) (by omega)
    hPm1_pos hP_mono1 hP_mono2 hEm1_lo hEm1_hi hEm_lo hEm_hi hEp1_lo hEp1_hi
    hdomP hgap hwin

/-! ## Section 5: Zero-Turning-Point Criterion (Theorem 3 Core) -/

/-- Abstract zero-turning-point criterion: if for every `m`, the forward difference
    decomposes as `Delta m = PosHead m + PosTail m - NegMid m` with `PosHead m ≥ 0`,
    `PosTail m ≥ T * v^(2m)`, `NegMid m ≤ N * v^(2m)`, and `T > N`, then `Delta m > 0`
    for ALL `m : Nat` (zero turning points!). -/
theorem ztp_monotonicity_criterion
    (Delta PosHead PosTail NegMid : Nat → Int) (T N v : Int)
    (hv : v ≥ 1) (hTN : T > N)
    (hdecomp : ∀ m, Delta m = PosHead m + PosTail m - NegMid m)
    (hhead : ∀ m, 0 ≤ PosHead m)
    (htail : ∀ m, PosTail m ≥ T * v ^ (2 * m))
    (hmid : ∀ m, NegMid m ≤ N * v ^ (2 * m)) :
    ∀ m, Delta m > 0 := by
  intro m
  have hvpos : 0 < v ^ (2 * m) := by
    have := int_pow_mono hv (Nat.zero_le (2 * m))
    simp only [Int.pow_zero] at this
    omega
  have hlt : N * v ^ (2 * m) < T * v ^ (2 * m) :=
    Int.mul_lt_mul_of_pos_right hTN hvpos
  have hd := hdecomp m
  have hh := hhead m
  have ht := htail m
  have hm := hmid m
  omega

end DirichletTheta
