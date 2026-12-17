module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Lower-set interpolation over a commutative ring, J4

All nodes need only have pairwise unit differences within the range in use.
In particular the proof applies to finite local rings with zero divisors.
The columns of the Newton matrix expand into the original monomials on a
finite down-set. A determinant identity then proves every coefficient is
a fixed linear combination of the values on that same lower set.
-/
noncomputable section
open Finset Matrix Polynomial
namespace FFNewton
variable {R σ I : Type*} [CommRing R] [Fintype σ] [Fintype I] [DecidableEq I]

/-- Products of units remain units, even without an integral domain. -/
theorem unit_product {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def Npoly (z : ℕ → R) (m : ℕ) : R[X] := ∏ k ∈ range m, (X - C (z k))

theorem degree_Npoly [Nontrivial R] (z : ℕ → R) (m : ℕ) :
    (Npoly z m).natDegree = m := by
  unfold Npoly
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))]
  simp

theorem eval_Npoly (z : ℕ → R) (m : ℕ) (x : R) :
    (Npoly z m).eval x = ∏ k ∈ range m, (x - z k) := by
  simp [Npoly, eval_prod]

theorem zero_Npoly (z : ℕ → R) {i m : ℕ} (hi : i < m) :
    (Npoly z m).eval (z i) = 0 := by
  rw [eval_Npoly]
  exact prod_eq_zero (mem_range.mpr hi) (sub_self _)

def Newton (z : ℕ → R) (e : I → σ → ℕ) : Matrix I I R :=
  Matrix.of fun i j => ∏ s, (Npoly z (e j s)).eval (z (e i s))

def MonoEval (z : ℕ → R) (e : I → σ → ℕ) : Matrix I I R :=
  Matrix.of fun i j => ∏ s, z (e i s) ^ e j s

def Coeffs (z : ℕ → R) (e : I → σ → ℕ) : Matrix I I R :=
  Matrix.of fun i j => ∏ s, (Npoly z (e j s)).coeff (e i s)

omit [Fintype I] [DecidableEq I] in
theorem zero_entry (z : ℕ → R) (e : I → σ → ℕ) {i j : I}
    (h : ¬ e j ≤ e i) : Newton z e i j = 0 := by
  change ¬∀ s, e j s ≤ e i s at h
  obtain ⟨s, hs⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ s) (zero_Npoly z (lt_of_not_ge hs))

/- A nonidentity permutation must strictly decrease some coordinate. -/
omit [DecidableEq I] [Fintype σ] in
theorem descent (e : I → σ → ℕ) (hinj : Function.Injective e)
    (π : Equiv.Perm I) (hne : π ≠ 1) : ∃ i, ¬ e i ≤ e (π i) := by
  by_contra! h
  apply hne
  apply Equiv.ext
  intro i
  apply hinj
  funext s
  have hle : ∀ j ∈ (univ : Finset I), e j s ≤ e (π j) s := fun j _ => h j s
  have heq := (sum_eq_sum_iff_of_le hle).mp (Equiv.sum_comp π (fun j => e j s)).symm
  exact (heq i (mem_univ i)).symm

theorem det_Newton (z : ℕ → R) (e : I → σ → ℕ) (hinj : Function.Injective e) :
    (Newton z e).det = ∏ i, Newton z e i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp
  · intro π _ hπ
    obtain ⟨i, hi⟩ := descent e hinj π hπ
    rw [prod_eq_zero (f := fun j => Newton z e (π j) j) (mem_univ i) (zero_entry z e hi), smul_zero]
  · simp

theorem unit_det_Newton (z : ℕ → R) (e : I → σ → ℕ) (hinj : Function.Injective e)
    (hu : ∀ i s k, k < e i s → IsUnit (z (e i s) - z k)) :
    IsUnit (Newton z e).det := by
  rw [det_Newton z e hinj]
  apply unit_product
  intro i _
  apply unit_product
  intro s _
  rw [eval_Npoly]
  exact unit_product _ _ (fun k hk => hu i s k (mem_range.mp hk))


/-- No conditions on the order of the multi-indices are needed. -/
def Lower (e : I → σ → ℕ) : Prop :=
  ∀ i α, α ≤ e i → ∃ j, e j = α

omit [DecidableEq I] in
theorem expansion [Nontrivial R] (z : ℕ → R) (e : I → σ → ℕ)
    (hinj : Function.Injective e) (hl : Lower e) :
    Newton z e = MonoEval z e * Coeffs z e := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [Newton, MonoEval, Coeffs, Matrix.of_apply,
    Polynomial.eval_eq_sum_range, degree_Npoly]
  rw [Finset.prod_univ_sum (fun s => range (e j s + 1))
    (fun s l => (Npoly z (e j s)).coeff l * z (e i s) ^ l)]
  symm
  apply Eq.trans (Finset.sum_subset (show {k ∈ (univ : Finset I) | e k ≤ e j} ⊆ univ
    from filter_subset _ _) (f := fun k =>
      (∏ s, z (e i s) ^ e k s) * ∏ s, (Npoly z (e j s)).coeff (e k s)) ?_).symm
  · refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
    · intro k hk
      exact Fintype.mem_piFinset.mpr (fun s =>
        mem_range.mpr (Nat.lt_succ_of_le ((mem_filter.mp hk).2 s)))
    · intro k _ l _ h
      exact hinj h
    · intro β hβ
      have hb : β ≤ e j := fun s =>
        Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hβ s))
      obtain ⟨k, rfl⟩ := hl j β hb
      exact ⟨k, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
    · intro k _
      rw [prod_mul_distrib, mul_comm]
  · intro k hk h
    have he : ¬∀ s, e k s ≤ e j s := fun he => h (mem_filter.mpr ⟨hk, he⟩)
    obtain ⟨s, hs⟩ := not_forall.mp he
    have hc : (Npoly z (e j s)).coeff (e k s) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [degree_Npoly]; exact lt_of_not_ge hs)
    rw [prod_eq_zero (f := fun l => (Npoly z (e j l)).coeff (e k l)) (mem_univ s) hc,
      mul_zero]

theorem det_MonoEval_unit [Nontrivial R] (z : ℕ → R) (e : I → σ → ℕ)
    (hinj : Function.Injective e) (hl : Lower e)
    (hu : ∀ i s k, k < e i s → IsUnit (z (e i s) - z k)) :
    IsUnit (MonoEval z e).det := by
  have h := unit_det_Newton z e hinj hu
  rw [expansion z e hinj hl, Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- One row of the inverse supplies weights independent of the coefficients. -/
theorem extract_coefficient [Nontrivial R] (z : ℕ → R) (e : I → σ → ℕ)
    (hinj : Function.Injective e) (hl : Lower e)
    (hu : ∀ i s k, k < e i s → IsUnit (z (e i s) - z k)) (j : I) :
    ∃ w : I → R, ∀ c : I → R,
      ∑ i, w i * (∑ l, (∏ s, z (e i s) ^ e l s) * c l) = c j := by
  refine ⟨fun i => (MonoEval z e)⁻¹ j i, fun c => ?_⟩
  change ((MonoEval z e)⁻¹ *ᵥ (MonoEval z e *ᵥ c)) j = c j
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (det_MonoEval_unit z e hinj hl hu),
    Matrix.one_mulVec]

end FFNewton
