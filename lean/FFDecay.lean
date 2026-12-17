module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Finite decay bounds for the projection recurrence

The number of labels `a` may be smaller than the order of the full line.
All inequalities use a finite integer cutoff `m`. No logarithms or limiting
arguments enter the estimates.
-/

public section

namespace FFDecay

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Numerical hypotheses for `m` cycles of the recurrence in E2.
`R` is the upper envelope of the component dimensions, `Φ` the mean loss.
The ambient size `N` is independent of the number of labels `a`. -/
structure Cycles (a m : ℕ) (N r : K) (R Φ : ℕ → K) : Prop where
  labels : 3 ≤ a
  ambient : 0 < N
  rank : 0 ≤ r
  bound : ∀ s ≤ a * m, 0 ≤ R s ∧ R s ≤ r * 2 ^ (s - s / a)
  step : ∀ s < a * m, Φ s ≤ Φ (s+1) / 2 + ((a : K) - 1) / (2 * N) * R s ^ 2
  terminal : Φ (a*m) ≤ a * R (a*m)

variable {a m : ℕ} {N r : K} {R Φ : ℕ → K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem geometric_identity (x : K) (n : ℕ) :
    (x - 1) * ∑ i ∈ range n, x ^ i = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem telescope (f : ℕ → K) (C x : K) (n : ℕ)
    (step : ∀ i < n, f i ≤ f (i+1) + C * x ^ i) :
    f 0 ≤ f n + C * ∑ i ∈ range n, x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    exact (ih (fun i hi => step i (Nat.lt_succ_of_lt hi))).trans
      (by linarith only [step n (Nat.lt_succ_self n)])

private theorem exponent_split (ha : 3 ≤ a) (i j : ℕ) (hj : j < a) :
    2 * (a*i + j - (a*i + j)/a) = a*i + j + ((a-2)*i + j) := by
  have hmul : 2*i ≤ a*i := Nat.mul_le_mul_right i (by omega)
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.sub_mul]
  omega

/-- The factor of two is absorbed at each individual step. -/
theorem Cycles.normalized_step (h : Cycles a m N r R Φ)
    {i j : ℕ} (hi : i < m) (hj : j < a) :
    Φ (a*i + j) / (a * 2 ^ (a*i + j)) ≤
      Φ (a*i + j + 1) / (a * 2 ^ (a*i + j + 1)) +
        r ^ 2 / (2 * N) * (2 ^ (a-2)) ^ i * 2 ^ j := by
  have ha := h.labels
  have hN := h.ambient
  have hap : (0 : K) < a := Nat.cast_pos.mpr (by omega)
  have hs : a*i+j < a*m := by
    have hm := Nat.mul_le_mul_left a hi
    rw [Nat.mul_succ] at hm
    omega
  obtain ⟨hpos, hsize⟩ := h.bound _ hs.le
  have hsq := pow_le_pow_left₀ hpos hsize 2
  have hx : ((2 : K) ^ (a*i+j - (a*i+j)/a)) ^ 2 =
      2 ^ (a*i+j) * (2 ^ (a-2)) ^ i * 2 ^ j := by
    rw [← pow_mul', exponent_split ha i j hj, pow_add, pow_add _ ((a-2)*i), pow_mul _ (a-2)]
    ring
  rw [mul_pow, hx] at hsq
  have hstep := h.step _ hs
  have hscale : ((a : K) - 1) / (2 * N) ≤ a / (2 * N) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have herr := mul_le_mul hscale hsq (sq_nonneg _) (by positivity)
  rw [pow_succ]
  apply (div_le_div_of_nonneg_right (hstep.trans (add_le_add le_rfl herr))
    (by positivity : (0 : K) ≤ a * 2 ^ (a*i+j))).trans
  apply le_of_eq
  field_simp

/-- Summing one cycle leaves the factor `2^a - 1`. -/
theorem Cycles.normalized_cycle (h : Cycles a m N r R Φ)
    {i : ℕ} (hi : i < m) :
    Φ (a*i) / (a * 2 ^ (a*i)) ≤
      Φ (a*(i+1)) / (a * 2 ^ (a*(i+1))) +
        (r ^ 2 / (2 * N) * (2 ^ a - 1)) * (2 ^ (a-2)) ^ i := by
  have ht := telescope (fun j => Φ (a*i+j) / (a * 2 ^ (a*i+j)))
    (r ^ 2 / (2 * N) * (2 ^ (a-2)) ^ i) 2 a
    (fun _ hj => h.normalized_step hi hj)
  have hg := geometric_identity (2 : K) a
  rw [show (2 : K) - 1 = 1 by ring, one_mul] at hg
  rw [Nat.mul_succ, ← hg]
  simpa only [Nat.add_zero, mul_right_comm] using ht

private theorem terminal_bound (h : Cycles a m N r R Φ) :
    Φ (a*m) / (a * 2 ^ (a*m)) ≤ r / 2 ^ m := by
  have ha := h.labels
  have hap : (0 : K) < a := Nat.cast_pos.mpr (by omega)
  have hsize := (h.bound _ le_rfl).2
  rw [Nat.mul_div_cancel_left m (by omega)] at hsize
  have hpow : (2 : K) ^ (a*m) = 2 ^ (a*m - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m (by omega))]
  refine (div_le_div_of_nonneg_right (h.terminal.trans
    (mul_le_mul_of_nonneg_left hsize hap.le)) (by positivity)).trans ?_
  rw [hpow]
  exact le_of_eq (by field_simp)

/-- Finite geometric sum in E3, before choosing the cutoff. -/
theorem Cycles.finite_bound (h : Cycles a m N r R Φ) :
    Φ 0 / a ≤ r / 2 ^ m +
      r ^ 2 / (2 * N) * (2 ^ a - 1) *
        ∑ i ∈ range m, ((2 : K) ^ (a-2)) ^ i := by
  have ht := telescope (fun i => Φ (a*i) / (a * 2 ^ (a*i)))
    (r ^ 2 / (2 * N) * (2 ^ a - 1)) (2 ^ (a-2)) m
    (fun _ hi => h.normalized_cycle hi)
  simp only [Nat.mul_zero, pow_zero, mul_one] at ht
  exact ht.trans (add_le_add (terminal_bound h) le_rfl)

private theorem two_le_ratio (ha : 3 ≤ a) : (2 : K) ≤ 2 ^ (a-2) := by
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : K) ≤ 2)
    (show 1 ≤ a - 2 by omega)

/-- Closed form. All powers have natural exponents. -/
theorem Cycles.closed_form (h : Cycles a m N r R Φ) :
    Φ 0 / a ≤ r / 2 ^ m +
      r ^ 2 / (2 * N) * ((2 ^ a - 1) *
        (2 ^ ((a-2)*m) - 1) / (2 ^ (a-2) - 1)) := by
  have ha : (2 : K) ≤ 2 ^ (a-2) := two_le_ratio h.labels
  have hpos : (0 : K) < 2 ^ (a-2) - 1 := by linarith
  refine h.finite_bound.trans (le_of_eq ?_)
  congr 1
  rw [pow_mul _ (a-2), ← geometric_identity _ m]
  field_simp

/-- The geometric factor is bounded uniformly down to three labels. -/
theorem geometric_bound (ha : 3 ≤ a) (m : ℕ) :
    ((2 : K) ^ a - 1) * (∑ i ∈ range m, (2 ^ (a-2)) ^ i) ≤
      7 * 2 ^ ((a-2)*m) := by
  have hb : (2 : K) ≤ 2 ^ (a-2) := two_le_ratio ha
  have hpow : (2 : K) ^ a = 2 ^ (a-2) * 4 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hratio : (2 : K) ^ a - 1 ≤ 7 * (2 ^ (a-2) - 1) := by
    rw [hpow]
    linarith only [hb]
  refine (mul_le_mul_of_nonneg_right hratio (by positivity)).trans ?_
  rw [mul_assoc, geometric_identity, pow_mul _ (a-2)]
  linarith

/-- Roundoff is absorbed without replacing both terms by separate
worst-case estimates. The interval for `t` comes from the dyadic cutoff. -/
private theorem cutoff_inequality {t : K} (ha : 3 ≤ a)
    (hlo : 1 ≤ 2*t) (hhi : t ≤ 1) :
    1 + 7/2 * t ^ (a-1) ≤ 5*t := by
  have ht : 0 ≤ t := by linarith
  have hpow : t ^ (a-1) ≤ t ^ 2 :=
    pow_le_pow_of_le_one ht hhi (by omega)
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  nlinarith only [ht, hhi, hpow, hprod]

/-- If `θ` is an upper bound for the density to the power `1/(a-1)`,
choose `m` with `1/2 ≤ θ·2^m ≤ 1`. This gives the constant five in E3. -/
theorem Cycles.loss_le (h : Cycles a m N r R Φ) {θ : K}
    (hdensity : r ≤ N * θ ^ (a-1))
    (hlo : 1 ≤ 2 * (θ * 2 ^ m)) (hhi : θ * 2 ^ m ≤ 1) :
    Φ 0 / a ≤ 5 * r * θ := by
  have hN := h.ambient
  have hr := h.rank
  have hgeo := geometric_bound (K := K) h.labels m
  have hterm : r ^ 2 / (2 * N) ≤ r * θ ^ (a-1) / 2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hdensity hr]
  have hsplit : ((2 : K) ^ ((a-2)*m)) * 2 ^ m = (2 ^ m) ^ (a-1) := by
    rw [← pow_add, ← pow_mul', show (a-2)*m + m = (a-1)*m by
      rw [← Nat.succ_mul, show (a-2).succ = a-1 by have := h.labels; omega]]
  refine h.finite_bound.trans ?_
  rw [mul_assoc (r ^ 2 / (2*N))]
  refine (add_le_add le_rfl (mul_le_mul hterm hgeo
    (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity))
      (hterm.trans' (by positivity)))).trans ?_
  apply (mul_le_mul_iff_left₀ (by positivity : (0 : K) < 2 ^ m)).mp
  have hc := mul_le_mul_of_nonneg_left (cutoff_inequality h.labels hlo hhi) hr
  rw [mul_pow] at hc
  rw [← hsplit] at hc
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [hc]

/-- Integer-cutoff version requiring only the upper bound on `r/N`. -/
theorem Cycles.dyadic_loss (h : Cycles a m N r R Φ)
    (hdensity : r * 2 ^ ((a-1)*m) ≤ N) :
    Φ 0 / a ≤ 5 * r / 2 ^ m := by
  have hd : r ≤ N * ((1 : K) / 2 ^ m) ^ (a-1) := by
    rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), ← pow_mul']
    exact hdensity
  rw [← mul_one_div (5 * r)]
  exact h.loss_le hd (by field_simp; norm_num) (by field_simp; exact le_rfl)

/-- A dyadic interval containing a prescribed positive integer. -/
theorem dyadic_interval (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 2 ^ m ≤ n ∧ n ≤ 2 * 2 ^ m := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by decide, by decide⟩
  | succ n _ ih =>
    obtain ⟨m, hlo, hhi⟩ := ih
    by_cases h : n + 1 ≤ 2 * 2 ^ m
    · exact ⟨m, by omega, h⟩
    · exact ⟨m+1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

/-- With the cutoff used in E3 and J2 the loss before conditioning
is at most `r/(48H)`. Existence of such an `m` follows from
`dyadic_interval (240*H)`. -/
theorem Cycles.grid_loss (h : Cycles a m N r R Φ)
    {H : ℕ} (hH : 0 < H) (hsize : r * (240 * (H : K)) ^ (a-1) ≤ N)
    (hl : 2 ^ m ≤ 240 * H) (hu : 240 * H ≤ 2 * 2 ^ m) :
    Φ 0 / a ≤ r / (48 * H) := by
  have hp : (0 : K) < H := Nat.cast_pos.mpr hH
  have hl' : (2 : K) ^ m ≤ 240 * H := by exact_mod_cast hl
  have hu' : (240 : K) * H ≤ 2 * 2 ^ m := by exact_mod_cast hu
  have hd : r ≤ N * ((1 : K) / (240 * H)) ^ (a-1) := by
    rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    exact hsize
  have hlo : 1 ≤ 2 * ((1 : K) / (240 * H) * 2 ^ m) := by
    field_simp
    linarith only [hu']
  have hhi : (1 : K) / (240 * H) * 2 ^ m ≤ 1 := by
    field_simp
    linarith only [hl']
  exact (h.loss_le hd hlo hhi).trans (le_of_eq (by field_simp; ring))

/-- Conditioning on at least half the directions costs a factor of at most
two. Here `small x` counts the span for the labels in the subset. -/
theorem Cycles.conditional_loss (h : Cycles a m N r R Φ) {θ : K}
    (hdensity : r ≤ N * θ ^ (a-1))
    (hlo : 1 ≤ 2 * (θ * 2 ^ m)) (hhi : θ * 2 ^ m ≤ 1)
    {Ω : Type*} {all good : Finset Ω} (hsub : good ⊆ all)
    (hhalf : all.card ≤ 2 * good.card) (small : Ω → K)
    (hsize : ∀ x ∈ all, small x ≤ a * r)
    (hmean : ∑ x ∈ all, (a * r - small x) ≤ (all.card : K) * Φ 0) :
    ∑ x ∈ good, (a * r - small x) ≤ (good.card : K) * a * (10 * r * θ) := by
  have ha := h.labels
  have hap : (0 : K) < a := Nat.cast_pos.mpr (by omega)
  have ht : 0 ≤ θ := by
    by_contra! hn
    have hl := mul_neg_of_neg_of_pos hn (by positivity : (0 : K) < 2 ^ m)
    linarith
  have hr := h.rank
  have hcard : (all.card : K) ≤ 2 * good.card := by exact_mod_cast hhalf
  have he := (div_le_iff₀ hap).mp (h.loss_le hdensity hlo hhi)
  calc
    _ ≤ ∑ x ∈ all, (a * r - small x) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => sub_nonneg.mpr (hsize x hx))
    _ ≤ (all.card : K) * Φ 0 := hmean
    _ ≤ (all.card : K) * (5 * r * θ * a) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (2 * good.card : K) * (5 * r * θ * a) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- The J2 bound. `a` labels from a line of size `A` suffice. For each
good direction, `kept` is the mean projected dimension over the full
line's characters. Its only required property is the comparison with
the span from the subset. -/
theorem Cycles.subset_bound (h : Cycles a m N r R Φ) {θ : K}
    (hdensity : r ≤ N * θ ^ (a-1))
    (hlo : 1 ≤ 2 * (θ * 2 ^ m)) (hhi : θ * 2 ^ m ≤ 1)
    {Ω : Type*} {all good : Finset Ω} (hsub : good ⊆ all)
    (hgood : good.Nonempty) (hhalf : all.card ≤ 2 * good.card)
    (small kept : Ω → K) (hsize : ∀ x ∈ all, small x ≤ a * r)
    (hmean : ∑ x ∈ all, (a * r - small x) ≤ (all.card : K) * Φ 0)
    {A : ℕ} (hA : a ≤ A)
    (hcmp : ∀ x ∈ good, small x ≤ A * kept x) :
    (a : K) / A * r * (1 - 10 * θ) ≤ (∑ x ∈ good, kept x) / good.card := by
  have ha := h.labels
  have hAp : (0 : K) < A := Nat.cast_pos.mpr (by omega)
  have hgp : (0 : K) < good.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hgood)
  have hl := h.conditional_loss hdensity hlo hhi hsub hhalf small hsize hmean
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hl
  have hc := sum_le_sum hcmp
  rw [← Finset.mul_sum] at hc
  field_simp
  linarith only [hl, hc]

private theorem one_sub_pow {x : K} (hx' : x ≤ 1) (n : ℕ) :
    1 - n * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx'))
    have hx2 : 0 ≤ (n : K) * x ^ 2 := by positivity
    linarith only [hx2]

private theorem iterate_lower (u : ℕ → K) (n : ℕ) {z : K} (hz : 0 ≤ z)
    (hstep : ∀ i < n, z * u i ≤ u (i+1)) :
    z ^ n * u 0 ≤ u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (ih (fun i hi => hstep _ (Nat.lt_succ_of_lt hi))) hz).trans
        (hstep n (Nat.lt_succ_self n))

/-- One block of at most `6H` projections keeps a fraction at least
`(3/4)·α^(6H)` of the starting mean dimension. For J2 take `α=a/A`.
For E3 take `α=1`. -/
theorem block_retention {H n : ℕ} (hH : 0 < H) (hn : n ≤ 6 * H)
    {α : K} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (u : ℕ → K) (hu : 0 ≤ u 0)
    (hstep : ∀ i < n, α * (1 - 1 / (24 * H)) * u i ≤ u (i+1)) :
    3 / 4 * α ^ (6 * H) * u 0 ≤ u n := by
  have hpos : (0 : K) < H := Nat.cast_pos.mpr hH
  have hone : (1 : K) ≤ H := by exact_mod_cast hH
  have hx : (1 : K) / (24 * H) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hg := iterate_lower u n (mul_nonneg ha (sub_nonneg.mpr hx)) hstep
  rw [mul_pow, mul_comm (α ^ n)] at hg
  have hc : (3 : K) / 4 ≤ (1 - 1 / (24 * H)) ^ n := by
    refine le_trans ?_ (one_sub_pow hx n)
    have hnk : (n : K) ≤ 6 * H := by exact_mod_cast hn
    field_simp
    linarith only [hnk]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (pow_le_pow_of_le_one ha ha' hn) (by positivity)
      (by positivity)) hu) hg

/-- After stacking `n` blocks the remaining mean kernel dimension decays
geometrically, provided the conditional retention estimate holds at each step. -/
theorem stacked_kernel (u : ℕ → K) (n : ℕ) {σ : K} (hs : σ ≤ 1)
    (hstep : ∀ i < n, u (i+1) ≤ (1 - σ) * u i) :
    u n ≤ (1 - σ) ^ n * u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (hstep n (Nat.lt_succ_self n)).trans
      (mul_le_mul_of_nonneg_left (ih (fun i hi => hstep _ (Nat.lt_succ_of_lt hi)))
        (sub_nonneg.mpr hs))

end FFDecay
