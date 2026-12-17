module
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The transfer block and local comparison for the quartic grid

The coefficient ring is a subring O of a field K. The intended instance is
the rational numbers with denominators prime to a fixed prime, inside ℚ.
Membership in L·O is expressed with a witness in O, so no cancellation in a
residue ring is required. Both point vectors remain arbitrary K-vectors.

The exact geometric Gram identity is a hypothesis. The local comparison
below proves the algebraic steps from that identity to proportionality.
-/

noncomputable section
open Finset

namespace FFGram

section Transfer

variable {R S X : Type} [CommRing R] [CommRing S]

/-- Matrix evaluation with finite column index. -/
def mv {T : Type} [Fintype X] (A : T → X → R) (v : X → R) (t : T) : R :=
  ∑ x, A t x * v x

variable [DecidableEq X]

/-- The integer coefficient formula in B3, also interpreted over residue rings. -/
def transfer (q : R) (A : X → X → R) (t x : X) : R :=
  (if t = x then q ^ 3 + 1 else 0) - q * A t x

theorem transfer_kills [Fintype X] (q qInv : R) (A : X → X → R) (v : X → R)
    (hq : q * qInv = 1)
    (h : ∀ t, mv A v t = (qInv + q ^ 2) * v t) (t : X) :
    mv (transfer q A) v t = 0 := by
  calc
    _ = (q ^ 3 + 1) * v t - q * mv A v t := by
      simp only [mv, transfer, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
        sum_ite_eq, mem_univ, ite_true, mul_assoc, mul_sum]
    _ = 0 := by rw [h]; linear_combination -v t * hq

theorem transfer_maps_to_identity (φ : R →+* S) (q : R) (A : X → X → R)
    (hq : φ q = 0) (t x : X) :
    φ (transfer q A t x) = if t = x then 1 else 0 := by
  by_cases h : t = x <;> simp [transfer, h, hq]

end Transfer

section Local

variable {K I T X : Type} [Field K]

/-- The principal fractional ideal L·O as a predicate on the ambient field. -/
def Multiple (O : Subring K) (L x : K) : Prop :=
  ∃ y : K, y ∈ O ∧ x = L * y

/-- Exact valuation of x relative to L, witnessed by an invertible local factor. -/
def UnitTimes (O : Subring K) (L x : K) : Prop :=
  ∃ u v : K, u ∈ O ∧ v ∈ O ∧ u * v = 1 ∧ x = L * u

variable {O : Subring K} {L x y : K}

lemma Multiple.sub (hx : Multiple O L x) (hy : Multiple O L y) :
    Multiple O L (x - y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u - v, O.sub_mem hu hv, (mul_sub L u v).symm⟩

lemma Multiple.mul_left (hx : x ∈ O) (hy : Multiple O L y) :
    Multiple O L (x * y) := by
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨x * v, O.mul_mem hx hv, by ring⟩

lemma Multiple.mul (hx : Multiple O L x) (hy : Multiple O L y) :
    Multiple O (L * L) (x * y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u * v, O.mul_mem hu hv, by ring⟩

lemma Multiple.sum [Fintype T] (f : T → K) (h : ∀ t, Multiple O L (f t)) :
    Multiple O L (∑ t, f t) := by
  let g := fun t => Classical.choose (h t)
  have hg (t : T) : g t ∈ O ∧ f t = L * g t := Classical.choose_spec (h t)
  refine ⟨∑ t, g t, O.sum_mem fun t _ => (hg t).1, ?_⟩
  rw [mul_sum]
  exact sum_congr rfl fun t _ => (hg t).2

/-- Cancel just one factor L from an error known to be in L²·O. -/
theorem cancel_once (hL : L ≠ 0) (hx : UnitTimes O L x)
    (h : Multiple O (L * L) (y * x)) : Multiple O L y := by
  obtain ⟨u, v, _, hv, huv, rfl⟩ := hx
  obtain ⟨z, hz, hz'⟩ := h
  refine ⟨z * v, O.mul_mem hz hv, mul_left_cancel₀ hL ?_⟩
  calc
    L * y = y * (L * u) * v := by
      rw [show y * (L * u) * v = L * y * (u * v) by ring, huv, mul_one]
    _ = L * (L * (z * v)) := by rw [hz']; ring

/-- The telescoping part of the closed scalar chain. -/
theorem chain_error {s : K} (hs : s ∈ O) (w : ℕ → K) (n : ℕ)
    (he : ∀ j < n, w j - s * w (j+1) ∈ O) : w 0 - s ^ n * w n ∈ O := by
  induction n with
  | zero => simp [O.zero_mem]
  | succ n ih =>
    have h := ih fun j hj => he j (Nat.lt_succ_of_lt hj)
    have h' := O.mul_mem (O.pow_mem hs n) (he n (Nat.lt_succ_self n))
    rw [show w 0 - s ^ (n+1) * w (n+1) =
      w 0 - s ^ n * w n + s ^ n * (w n - s * w (n+1)) by ring]
    exact O.add_mem h h'

theorem chain_integral {s : K} (hs : s ∈ O) (w : ℕ → K) (n : ℕ)
    (he : ∀ j < n, w j - s * w (j+1) ∈ O) (hc : w n = w 0)
    (hu : UnitTimes O L (s ^ n - 1)) : L * w 0 ∈ O := by
  obtain ⟨u, v, _, hv, huv, hu⟩ := hu
  have h := chain_error hs w n he
  rw [hc, show w 0 - s ^ n * w 0 = -(s ^ n - 1) * w 0 by ring, hu] at h
  have h' := O.neg_mem (O.mul_mem h hv)
  rwa [show -(-(L * u) * w 0 * v) = L * w 0 * (u * v) by ring, huv, mul_one] at h'

theorem chain_residue {s sInv : K} (hs : s ∈ O) (hsInv : sInv ∈ O)
    (hss : sInv * s = 1) (w : ℕ → K) (n : ℕ)
    (he : ∀ j < n, w j - s * w (j+1) ∈ O) :
    w n - sInv ^ n * w 0 ∈ O := by
  have h := O.neg_mem (O.mul_mem (O.pow_mem hsInv n) (chain_error hs w n he))
  rwa [mul_sub, ← mul_assoc, ← mul_pow, hss, one_pow, one_mul, neg_sub] at h


section Pairing

variable [Fintype T] [Fintype X]

/-- Weighted grid pairing with field-valued entries. -/
def pair (W a b : T → K) : K := ∑ t, W t * (a t * b t)

theorem pair_comm (W a b : T → K) : pair W a b = pair W b a := by
  unfold pair
  exact sum_congr rfl fun t _ => by rw [mul_comm (a t) (b t)]

theorem pair_multiple {W a b : T → K} (hW : ∀ t, W t ∈ O)
    (ha : ∀ t, Multiple O L (a t)) (hb : ∀ t, Multiple O L (b t)) :
    Multiple O (L * L) (pair W a b) :=
  Multiple.sum _ fun t => ((ha t).mul (hb t)).mul_left (hW t)

/-- Orthogonality follows from constant row and column sums and an exactly
zero sum of the chosen lifts. The two constants need not be equal. -/
theorem grid_orthogonal {D : Type} [Fintype D] (W c ψ : D × D → K) (h : D → K)
    (hh : ∑ i, h i = 0) (hψ : ∀ i j, W (i,j) * ψ (i,j) = h i + h j)
    (r s : K) (hr : ∀ i, ∑ j, c (i,j) = r) (hs : ∀ j, ∑ i, c (i,j) = s) :
    pair W c ψ = 0 := by
  calc
    _ = ∑ i, ∑ j, (h i * c (i,j) + h j * c (i,j)) := by
      rw [pair, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← add_mul, ← hψ]; ring
    _ = (∑ i, h i * ∑ j, c (i,j)) + (∑ j, h j * ∑ i, c (i,j)) := by
      simp only [sum_add_distrib, mul_sum]
      exact congrArg (_ + ·) sum_comm
    _ = 0 := by simp only [hr, hs, ← sum_mul, hh, zero_mul, add_zero]

def col (M : T → X → K) (x : X) : T → K := fun t => M t x

theorem pair_mv (W : T → K) (M : T → X → K) (v : X → K) (b : T → K) :
    pair W (mv M v) b = ∑ x, v x * pair W (col M x) b := by
  simp only [pair, mv, col, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by ring

theorem pair_mv_right (W : T → K) (M : T → X → K) (v : X → K) (b : T → K) :
    pair W b (mv M v) = ∑ x, v x * pair W b (col M x) := by
  rw [pair_comm, pair_mv]
  exact sum_congr rfl fun x _ => by rw [pair_comm]

theorem image_orthogonal {W ψ : T → K} {M : T → X → K} (v : X → K)
    (h : ∀ x, pair W (col M x) ψ = 0) :
    pair W (mv M v) ψ = 0 := by simp [pair_mv, h]

/-- Entrywise exact Gram symmetry extends to arbitrary point vectors. -/
theorem image_gram {W : T → K} {A B : T → X → K} (v z : X → K)
    (h : ∀ x y, pair W (col A x) (col B y) = pair W (col B x) (col A y)) :
    pair W (mv A v) (mv B z) = pair W (mv B v) (mv A z) := by
  simp only [pair_mv, pair_mv_right, h]

/-- Expansion after both mixed terms vanish, entirely in the field. -/
theorem pair_errors {W a b ψ : T → K} (u v : K)
    (ha : pair W a ψ = 0) (hb : pair W b ψ = 0) :
    pair W (fun t => a t - u * ψ t) (fun t => b t - v * ψ t) =
      pair W a b + (u * v) * pair W ψ ψ := by
  calc
    _ = pair W a b - v * pair W a ψ - u * pair W b ψ + (u * v) * pair W ψ ψ := by
      simp only [pair, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    _ = _ := by rw [ha, hb]; ring

/-- The determinant of two lifted scalar entries lies in L·O. No condition
on the denominators of v or z is made, even after multiplication by L. -/
theorem comparison_minor {W ψ : T → K} {A B : T → X → K} {v z : X → K}
    {u₁ u₂ d₁ d₂ : K}
    (hL : L ≠ 0) (hW : ∀ t, W t ∈ O) (hnorm : UnitTimes O L (pair W ψ ψ))
    (hA : ∀ x, pair W (col A x) ψ = 0) (hB : ∀ x, pair W (col B x) ψ = 0)
    (hgram : ∀ x y, pair W (col A x) (col B y) = pair W (col B x) (col A y))
    (ea : ∀ t, Multiple O L (mv A v t - u₁ * ψ t))
    (eb : ∀ t, Multiple O L (mv B v t - u₂ * ψ t))
    (fa : ∀ t, Multiple O L (mv A z t - d₁ * ψ t))
    (fb : ∀ t, Multiple O L (mv B z t - d₂ * ψ t)) :
    Multiple O L (u₁ * d₂ - u₂ * d₁) := by
  have h := (pair_multiple hW ea fb).sub (pair_multiple hW eb fa)
  rw [pair_errors u₁ d₂ (image_orthogonal v hA) (image_orthogonal z hB),
      pair_errors u₂ d₁ (image_orthogonal v hB) (image_orthogonal z hA),
      image_gram v z hgram, add_sub_add_left_eq_sub, ← sub_mul] at h
  exact cancel_once hL hnorm h

end Pairing


section Proportionality

variable [Fintype I]

/-- A primitive reference vector admits a common scalar, even when no
individual reference coordinate was specified as a unit modulo L. -/
theorem proportional_of_minors {u d a : I → K} (hu : ∀ i, u i ∈ O)
    (ha : ∀ i, a i ∈ O) (hprim : Multiple O L ((∑ i, a i * d i) - 1))
    (hmin : ∀ i j, Multiple O L (u i * d j - u j * d i)) :
    ∃ c : K, c ∈ O ∧ ∀ i, Multiple O L (u i - c * d i) := by
  refine ⟨∑ j, a j * u j, O.sum_mem (fun j _ => O.mul_mem (ha j) (hu j)), ?_⟩
  intro i
  have h := Multiple.sum (fun j => a j * (u i * d j - u j * d i))
    (fun j => (hmin i j).mul_left (ha j))
  have hsum : (∑ j, a j * (u i * d j - u j * d i)) =
      u i * (∑ j, a j * d j) - (∑ j, a j * u j) * d i := by
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hsum] at h
  have he := h.sub (hprim.mul_left (hu i))
  rwa [show u i * (∑ j, a j * d j) - (∑ j, a j * u j) * d i -
      u i * ((∑ j, a j * d j) - 1) = u i - (∑ j, a j * u j) * d i by ring] at he

variable [Fintype T] [Fintype X]

/-- C2, with the two errors in L·O given explicitly. -/
theorem gram_comparison {W ψ : T → K} {M : I → T → X → K} {v z : X → K}
    {u d a : I → K} (hL : L ≠ 0) (hW : ∀ t, W t ∈ O)
    (hnorm : UnitTimes O L (pair W ψ ψ))
    (horth : ∀ i x, pair W (col (M i) x) ψ = 0)
    (hgram : ∀ i j x y,
      pair W (col (M i) x) (col (M j) y) = pair W (col (M j) x) (col (M i) y))
    (hu : ∀ i, u i ∈ O) (ha : ∀ i, a i ∈ O)
    (hprim : Multiple O L ((∑ i, a i * d i) - 1))
    (e : ∀ i t, Multiple O L (mv (M i) v t - u i * ψ t))
    (f : ∀ i t, Multiple O L (mv (M i) z t - d i * ψ t)) :
    ∃ c : K, c ∈ O ∧ ∀ i, Multiple O L (u i - c * d i) := by
  apply proportional_of_minors hu ha hprim
  intro i j
  exact comparison_minor hL hW hnorm (horth i) (horth j) (hgram i j) (e i) (e j) (f i) (f j)

end Proportionality

section ChainRows

variable {s sInv : K} {n : ℕ}

/-- The row coefficients encode the occurrences of the scalar chain in one
grid cell, including any multiplicities. The common row unit has been removed.
The true lift ψ need only agree with the chain evaluation modulo L·O. -/
theorem lift_chain_row {w : ℕ → K} {a : Fin n → K} {p ψ : K}
    (hs : s ∈ O) (hsInv : sInv ∈ O) (hss : sInv * s = 1)
    (hu : L * w 0 ∈ O) (he : ∀ j < n, w j - s * w (j+1) ∈ O)
    (ha : ∀ j, a j ∈ O) (hp : p - (∑ j : Fin n, a j * w j.val) ∈ O)
    (hψ : Multiple O L (ψ - ∑ j : Fin n, a j * sInv ^ j.val)) :
    Multiple O L (L * p - (L * w 0) * ψ) := by
  have hh : (∑ j : Fin n, a j * (w j.val - sInv ^ j.val * w 0)) ∈ O := by
    refine O.sum_mem fun j _ => O.mul_mem (ha j) ?_
    exact chain_residue hs hsInv hss w j.val (fun i hi => he i (Nat.lt_trans hi j.isLt))
  have h0 : p - (∑ j : Fin n, a j * sInv ^ j.val) * w 0 ∈ O := by
    simp only [mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul] at hh
    have hsum := O.add_mem hp hh
    rwa [sub_add_sub_cancel] at hsum
  have hm : Multiple O L (L * (p - (∑ j : Fin n, a j * sInv ^ j.val) * w 0)) :=
    ⟨_, h0, rfl⟩
  convert hm.sub (hψ.mul_left hu) using 1
  ring

theorem mv_scale [Fintype X] (M : T → X → K) (v : X → K) (t : T) (k : K) :
    mv M (fun x => k * v x) t = k * mv M v t := by
  simp only [mv, mul_sum]
  exact sum_congr rfl fun x _ => by ring

variable [Fintype I] [Fintype T] [Fintype X]

/-- C1 and C2 together. The first point vector v is unscaled. The conclusions
include local integrality of L·wᵢ₀ and a single proportionality factor modulo L.
No integrality assumption is imposed on v, L·v, or the reference point z. -/
theorem local_comparison {W ψ : T → K} {M : I → T → X → K} {v z : X → K}
    {w : I → ℕ → K} {coeff : I → T → Fin n → K} {d a : I → K}
    (hL : L ≠ 0) (hs : s ∈ O) (hsInv : sInv ∈ O) (hss : sInv * s = 1)
    (hchain : UnitTimes O L (s ^ n - 1))
    (he : ∀ i j, j < n → w i j - s * w i (j+1) ∈ O)
    (hc : ∀ i, w i n = w i 0)
    (hcoeff : ∀ i t j, coeff i t j ∈ O)
    (hrow : ∀ i t, mv (M i) v t - (∑ j : Fin n, coeff i t j * w i j.val) ∈ O)
    (hlift : ∀ i t, Multiple O L (ψ t - ∑ j : Fin n, coeff i t j * sInv ^ j.val))
    (hW : ∀ t, W t ∈ O) (hnorm : UnitTimes O L (pair W ψ ψ))
    (horth : ∀ i x, pair W (col (M i) x) ψ = 0)
    (hgram : ∀ i j x y,
      pair W (col (M i) x) (col (M j) y) = pair W (col (M j) x) (col (M i) y))
    (ha : ∀ i, a i ∈ O) (hprim : Multiple O L ((∑ i, a i * d i) - 1))
    (href : ∀ i t, Multiple O L (mv (M i) z t - d i * ψ t)) :
    (∀ i, L * w i 0 ∈ O) ∧
      ∃ c : K, c ∈ O ∧ ∀ i, Multiple O L (L * w i 0 - c * d i) := by
  have hu (i : I) : L * w i 0 ∈ O := chain_integral hs (w i) n (he i) (hc i) hchain
  refine ⟨hu, gram_comparison (v := fun x => L * v x) hL hW hnorm horth hgram
    hu ha hprim ?_ href⟩
  intro i t
  rw [mv_scale]
  exact lift_chain_row hs hsInv hss (hu i) (he i) (hcoeff i t) (hrow i t) (hlift i t)

end ChainRows

end Local

end FFGram

