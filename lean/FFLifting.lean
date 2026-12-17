module
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact identities used in finite-field interpolation and lifting

The operator ring in D2 need not be commutative. Integer scalars act by
repeated addition, so all identities apply to square integer matrices.
No theorem here asserts a running time or a probability of success.
-/

namespace FFLifting

section D2
variable {R : Type*} [Ring R]

/-- The preliminary Newton step squares the residual on the same side. -/
theorem newton_residual (A D : R) :
    1 - A * (D * (2 - A * D)) = (1 - A * D) ^ 2 := by
  noncomm_ring

/-- If T is a reduction of D₁ R² modulo X, the next residual is divisible
by X. The quotient is exhibited without dividing in the operator ring. -/
theorem residual_exact {A D₁ R₁ Rk T C : R} {X : ℤ}
    (inv : A * D₁ = 1 - X • R₁) (red : D₁ * Rk ^ 2 - T = X • C) :
    Rk ^ 2 - A * T = X • (R₁ * Rk ^ 2 + A * C) := by
  have h := congrArg (fun Z => A * Z) red
  change A * (D₁ * Rk ^ 2 - T) = A * (X • C) at h
  rw [mul_sub, ← mul_assoc, inv, sub_mul, one_mul, smul_mul_assoc, mul_smul_comm] at h
  rw [smul_add, ← h]
  abel

/-- The precision index k advances to 2k+1. This is an exact equality
before any further reduction. -/
theorem double_plus_one {A D Rk T Rnext : R} {X : ℤ} {k : ℕ}
    (inv : A * D = 1 - X ^ k • Rk)
    (res : Rk ^ 2 - A * T = X • Rnext) :
    A * (D * (1 + X ^ k • Rk) + X ^ (2*k) • T) =
      1 - X ^ (2*k+1) • Rnext := by
  have hsq : (X ^ k • Rk) ^ 2 = X ^ (2*k) • Rk ^ 2 := by
    rw [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
        two_mul, pow_two]
  have hmul (Z : R) : (1 - Z) * (1 + Z) = 1 - Z ^ 2 := by noncomm_ring
  rw [mul_add, ← mul_assoc, inv, hmul, hsq, mul_smul_comm, pow_succ X (2*k),
      mul_smul, ← res, smul_sub]
  abel

end D2

section H1
variable {V : Type*} [AddCommGroup V]

/-- If b and the selected digit v agree modulo p, and A acts on v as
the identity modulo p, the next carry exists over the integers. -/
theorem digit_exact {p : ℤ} {b v u c : V} {A : V →+ V}
    (hb : b - v = p • u) (hv : A v - v = p • c) :
    b - A v = p • (u - c) := by
  rw [smul_sub, ← hb, ← hv]
  abel

/-- Telescoping for a finite string of digits. The assumption on t is
explicit: the supplied e digits represent t, not a longer expansion. -/
theorem digit_telescope {p t : ℤ} {A : V →+ V} {y : V}
    {v r : ℕ → V} {d : ℕ → ℤ} {e : ℕ}
    (base : r 0 = 0)
    (step : ∀ j < e, r j + d j • y - A (v j) = p • r (j+1))
    (digits : ∑ j ∈ Finset.range e, p ^ j * d j = t) :
    A (∑ j ∈ Finset.range e, p ^ j • v j) = t • y - p ^ e • r e := by
  rw [← digits]
  clear digits t
  induction e with
  | zero => simp [base]
  | succ e ih =>
    have hstep := congrArg (fun z => p ^ e • z) (step e (Nat.lt_succ_self e))
    change p ^ e • (r e + d e • y - A (v e)) = p ^ e • p • r (e+1) at hstep
    rw [smul_sub, smul_add] at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_zsmul,
        ih (fun j hj => step j (Nat.lt_succ_of_lt hj)), add_smul, pow_succ, mul_smul,
        mul_smul, ← hstep]
    abel

/-- Coordinate bound for each carry, given the bound on the new increment. -/
theorem carry_bound {p M r δ r' : ℤ}
    (hp : 0 < p) (hr : |r| ≤ M) (hδ : |δ| ≤ (p-1) * M)
    (step : p * r' = r + δ) : |r'| ≤ M := by
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    p * |r'| = |p * r'| := by rw [abs_mul, abs_of_pos hp]
    _ = |r + δ| := by rw [step]
    _ ≤ |r| + |δ| := abs_add_le _ _
    _ ≤ M + (p-1) * M := add_le_add hr hδ
    _ = p * M := by ring

end H1

section H2

/-- The signed determinant of two adjacent Euclidean states bounds the
new coefficient. The initial state, with previous coefficient zero,
also satisfies the sign hypothesis. -/
theorem euclid_coefficient_bound {B P v v₀ t t₀ : ℤ}
    (hv : 0 ≤ v) (prev : 2 * B < v₀)
    (sign : t₀ * t ≤ 0) (det : |v₀ * t - v * t₀| = P) :
    2 * B * |t| ≤ P := by
  apply (mul_le_mul_of_nonneg_right prev.le (abs_nonneg t)).trans
  rcases lt_trichotomy t 0 with hn | hz | hp
  · have h := mul_nonneg hv (nonneg_of_mul_nonpos_left sign hn)
    rw [abs_of_neg hn, ← det]
    linarith only [h, neg_le_abs (v₀ * t - v * t₀)]
  · rw [hz, abs_zero, mul_zero, ← det]
    exact abs_nonneg _
  · have h := mul_nonpos_of_nonneg_of_nonpos hv (nonpos_of_mul_nonpos_left sign hp)
    rw [abs_of_pos hp, ← det]
    linarith only [h, le_abs_self (v₀ * t - v * t₀)]

/-- Cross multiplication converts two congruences into an exact equality.
The proof uses only the size bounds on the Euclidean remainder and its
coefficient. No coprimality assumption is needed for this implication. -/
theorem reconstruction_cross {B P x a b v t : ℤ}
    (prec : 16 * B ^ 2 < P) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hv : |v| ≤ 2 * B) (ht : 2 * B * |t| ≤ P)
    (target : a ≡ b * x [ZMOD P]) (remainder : v ≡ t * x [ZMOD P]) :
    b * v = a * t := by
  have hmod : a * t ≡ b * v [ZMOD P] := by
    apply (target.mul_right t).trans
    rw [show b * x * t = b * (t * x) by ring]
    exact (remainder.mul_left b).symm
  have hB := (abs_nonneg a).trans ha
  have hsmall : |b * v - a * t| < P := by
    calc
      _ ≤ |b * v| + |a * t| := abs_sub _ _
      _ = |b| * |v| + |a| * |t| := by rw [abs_mul, abs_mul]
      _ ≤ B * (2 * B) + B * |t| :=
        add_le_add (mul_le_mul hb hv (abs_nonneg v) hB)
          (mul_le_mul_of_nonneg_right ha (abs_nonneg t))
      _ < P := by nlinarith only [prec, ht, sq_nonneg B]
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hmod) hsmall)

/-- The Euclidean fraction recovers the target as an element of ℚ. -/
theorem rational_reconstruction {B P x a b v t : ℤ}
    (prec : 16 * B ^ 2 < P) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hv : |v| ≤ 2 * B) (ht : 2 * B * |t| ≤ P)
    (target : a ≡ b * x [ZMOD P]) (remainder : v ≡ t * x [ZMOD P])
    (b0 : b ≠ 0) (t0 : t ≠ 0) :
    (v : ℚ) / t = (a : ℚ) / b := by
  apply (div_eq_div_iff (Int.cast_ne_zero.mpr t0) (Int.cast_ne_zero.mpr b0)).mpr
  rw [mul_comm (v : ℚ)]
  exact_mod_cast reconstruction_cross prec ha hb hv ht target remainder

/-- The Euclidean stopping conditions imply that the coefficient is
nonzero as well as small. The initial case is covered by taking
v₀ = P, t₀ = 0, v = x, t = 1. -/
theorem euclidean_reconstruction {B P x a b v v₀ t t₀ : ℤ}
    (prec : 16 * B ^ 2 < P) (ha : |a| ≤ B) (hb : |b| ≤ B) (b0 : b ≠ 0)
    (hv : 0 ≤ v) (stop : v ≤ 2 * B) (prev : 2 * B < v₀)
    (sign : t₀ * t ≤ 0) (det : |v₀ * t - v * t₀| = P)
    (target : a ≡ b * x [ZMOD P]) (remainder : v ≡ t * x [ZMOD P]) :
    t ≠ 0 ∧ (v : ℚ) / t = (a : ℚ) / b := by
  have hB : 1 ≤ B := by
    have hbpos := (abs_pos.mpr b0).trans_le hb
    omega
  have hvabs : |v| ≤ 2 * B := by rwa [abs_of_nonneg hv]
  have hvP : |v| < P := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hB)]
  have ht : t ≠ 0 := by
    intro hz
    have hdvd : P ∣ v := Int.modEq_zero_iff_dvd.mp (by simpa [hz] using remainder)
    have zv := Int.eq_zero_of_abs_lt_dvd hdvd hvP
    simp [hz, zv] at det
    have hp := (abs_nonneg v).trans_lt hvP
    omega
  have bound := euclid_coefficient_bound hv prev sign det
  exact ⟨ht, rational_reconstruction prec ha hb hvabs bound target remainder b0 ht⟩

end H2

section I2
open Polynomial
variable {K : Type*} [Field K]

/-- At the first Euclidean remainder below degree m, the adjacent
determinant has degree 2m. The two products have unequal degrees, so
the denominator degree is 2m minus the preceding remainder degree. -/
theorem pade_degree {m : ℕ} {N₀ D₀ N D : K[X]} {c : K}
    (prev : m ≤ N₀.natDegree) (stop : N.natDegree < m)
    (mono : D₀.natDegree ≤ D.natDegree) (dn : D ≠ 0) (cn : c ≠ 0)
    (det : N₀ * D - N * D₀ = C c * X ^ (2*m)) :
    N₀.natDegree + D.natDegree = 2*m ∧ D.natDegree ≤ m := by
  have nz : N₀ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at prev
    omega
  have lt : (N * D₀).natDegree < (N₀ * D).natDegree := by
    rw [natDegree_mul nz dn]
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have h := congrArg Polynomial.natDegree det
  rw [natDegree_sub_eq_left_of_natDegree_lt lt, natDegree_mul nz dn,
      natDegree_C_mul cn, natDegree_X_pow] at h
  exact ⟨h, by omega⟩

/-- Two Padé pairs with numerator degrees below m and denominator degrees
at most m, both matching S through precision 2m, agree by cross multiplication.
Neither denominator needs to be invertible modulo X at this stage. -/
theorem pade_cross {m : ℕ} {S N D N' D' : K[X]}
    (num : N.natDegree < m) (den : D.natDegree ≤ m)
    (num' : N'.natDegree < m) (den' : D'.natDegree ≤ m)
    (match₁ : X ^ (2*m) ∣ D * S - N)
    (match₂ : X ^ (2*m) ∣ D' * S - N') :
    D * N' = D' * N := by
  have hdvd : X ^ (2*m) ∣ D * N' - D' * N := by
    rw [show D * N' - D' * N = (D * S - N) * D' - (D' * S - N') * D by ring]
    exact dvd_sub (dvd_mul_of_dvd_left match₁ D') (dvd_mul_of_dvd_left match₂ D)
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt hdvd
  rw [natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt natDegree_mul_le (by omega)
  · exact lt_of_le_of_lt natDegree_mul_le (by omega)

/-- Once both fractions have been reduced, normalization by the constant
coefficient removes the last nonzero scalar ambiguity. -/
theorem pade_normalized {N D N' D' : K[X]} (cross : D * N' = D' * N)
    (red : IsCoprime D N) (red' : IsCoprime D' N')
    (norm : D.coeff 0 = 1) (norm' : D'.coeff 0 = 1) :
    D = D' ∧ N = N' := by
  have zd : D ≠ 0 := by intro h; simp [h] at norm
  have zd' : D' ≠ 0 := by intro h; simp [h] at norm'
  have dvd₁ : D ∣ D' := by
    apply red.dvd_of_dvd_mul_right
    rw [← cross]
    exact dvd_mul_right D N'
  have dvd₂ : D' ∣ D := by
    apply red'.dvd_of_dvd_mul_right
    rw [cross]
    exact dvd_mul_right D' N
  have le := natDegree_le_of_dvd dvd₂ zd
  have deq : D' = D := by
    obtain ⟨Q, hQ⟩ := dvd₁
    rw [hQ] at zd' le norm'
    have zq := right_ne_zero_of_mul zd'
    rw [natDegree_mul zd zq] at le
    have qdeg : Q.natDegree = 0 := by omega
    rw [mul_coeff_zero, norm, one_mul] at norm'
    rw [hQ, eq_C_of_natDegree_eq_zero qdeg, norm', C_1, mul_one]
  rw [deq] at cross
  exact ⟨deq.symm, (mul_left_cancel₀ zd cross).symm⟩

end I2

end FFLifting
