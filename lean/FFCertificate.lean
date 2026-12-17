module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! Unit-scale certification in logarithmic coordinates, corresponding to C4. -/

@[expose] public section
open Finset

namespace FFCertificate
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- In logarithmic coordinates, t lists the true projections and candidate
beta must span the unit ideal and satisfy the exponentiation checks. -/
def certifies (t beta : ι → R) : Prop :=
    ∃ a : ι → R, (∑ i, a i * beta i) = 1 ∧
      ∀ j, beta j * (∑ i, a i * t i) = t j

theorem exact_criterion (t beta : ι → R)
    (primitive : ∃ b : ι → R, (∑ i, b i * t i) = 1) :
    certifies t beta ↔ ∃ u : R, IsUnit u ∧ ∀ i, beta i = u * t i := by
  obtain ⟨b, hb⟩ := primitive
  constructor
  · rintro ⟨a, _, check⟩
    let v := ∑ i, a i * t i
    let w := ∑ i, b i * beta i
    have hw : w * v = 1 := by
      change (∑ i, b i * beta i) * v = 1
      rw [sum_mul, ← hb]
      apply sum_congr rfl
      intro i _
      rw [mul_assoc, show beta i * v = t i from check i]
    refine ⟨w, isUnit_iff_exists_inv.mpr ⟨v, hw⟩, ?_⟩
    intro i
    calc
      _ = beta i * (w*v) := by rw [hw, mul_one]
      _ = w * (beta i * v) := by ring
      _ = w * t i := by rw [show beta i * v = t i from check i]
  · rintro ⟨u, hu, he⟩
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨fun i => v * b i, ?_, ?_⟩
    · calc
        _ = (u*v) * (∑ i, b i * t i) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [he]
          ring
        _ = 1 := by rw [hv, hb, one_mul]
    · intro j
      have h : ∑ i, v * b i * t i = v := by
        simp_rw [mul_assoc, ← mul_sum, hb, mul_one]
      rw [h, he]
      change u * t j * v = t j
      rw [mul_right_comm, hv, one_mul]

theorem scale_cancels {u a b x : R} (hu : IsUnit u) :
    u*a*x = u*b ↔ a*x = b := by
  rw [mul_assoc]
  exact ⟨hu.mul_left_cancel, congrArg (fun z => u * z)⟩

end FFCertificate
