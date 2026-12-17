module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Orbit loss for projective translation families (E2 and J2)

T is an arbitrary finite set of labels. An injective map from T into F
can enumerate the full field or any subset. D is the finite direction space
over F, whereas all ranks are taken over a separate coefficient field K.
Sums and dimensions are natural numbers. All inequalities about averages
are stated after clearing their denominators.
-/

@[expose] public section
noncomputable section
namespace FFOrbit
open Module Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {T : Type*} [Fintype T]

/-- Sum of the separately transformed components. -/
def sumMap (e : T → V ≃ₗ[K] V) (U : T → Submodule K V) :
    ((t : T) → U t) →ₗ[K] V where
  toFun w := ∑ t, e t (w t)
  map_add' u v := by simp [sum_add_distrib]
  map_smul' c u := by simp [smul_sum]

/-- The image is the subspace sum of the individually transformed spaces. -/
def image (e : T → V ≃ₗ[K] V) (U : T → Submodule K V) : Submodule K V :=
  ⨆ t, (U t).map (e t).toLinearMap

theorem range_sumMap (e : T → V ≃ₗ[K] V) (U : T → Submodule K V) :
    (sumMap e U).range = image e U := by
  classical
  apply le_antisymm
  · intro v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    change (∑ t, e t (w t)) ∈ image e U
    apply Submodule.sum_mem
    intro t _
    exact (le_iSup (fun s => (U s).map (e s).toLinearMap) t)
      (Submodule.mem_map.mpr ⟨w t, (w t).property, rfl⟩)
  · apply iSup_le
    intro t v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    let u : (s : T) → U s := Pi.single t (⟨w, hw⟩ : U t)
    refine LinearMap.mem_range.mpr ⟨u, ?_⟩
    change (∑ s, e s (u s)) = e t w
    rw [sum_eq_single t]
    · simp [u]
    · intro s _ hs
      simp [u, hs]
    · simp

variable [FiniteDimensional K V]

def mass (U : T → Submodule K V) : ℕ := ∑ t, finrank K (U t)

/-- Loss is an honest nullity, so natural subtraction does not truncate. -/
def loss (e : T → V ≃ₗ[K] V) (U : T → Submodule K V) : ℕ :=
  finrank K (sumMap e U).ker

theorem image_add_loss (e : T → V ≃ₗ[K] V) (U : T → Submodule K V) :
    finrank K (image e U) + loss e U = mass U := by
  rw [← range_sumMap, loss, LinearMap.finrank_range_add_finrank_ker, finrank_pi_fintype]
  rfl

theorem loss_formula (e : T → V ≃ₗ[K] V) (U : T → Submodule K V) :
    loss e U = (∑ t, finrank K (U t)) - finrank K ↥(⨆ t, (U t).map (e t).toLinearMap) := by
  change loss e U = mass U - finrank K (image e U)
  have := image_add_loss e U
  omega

theorem mass_modular (U W : T → Submodule K V) :
    mass (U ⊔ W) + mass (U ⊓ W) = mass U + mass W := by
  unfold mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => Submodule.finrank_sup_add_finrank_inf_eq (U t) (W t)

omit [Fintype T] [FiniteDimensional K V] in
theorem image_sup (e : T → V ≃ₗ[K] V) (U W : T → Submodule K V) :
    image e (U ⊔ W) = image e U ⊔ image e W := by
  simp only [image, Pi.sup_apply, Submodule.map_sup, iSup_sup_eq]

omit [Fintype T] [FiniteDimensional K V] in
theorem image_mono (e : T → V ≃ₗ[K] V) {U W : T → Submodule K V} (h : U ≤ W) :
    image e U ≤ image e W :=
  iSup_mono fun t => Submodule.map_mono (h t)

/-- Joint supermodularity in the full product lattice. -/
theorem loss_supermodular (e : T → V ≃ₗ[K] V) (U W : T → Submodule K V) :
    loss e U + loss e W ≤ loss e (U ⊔ W) + loss e (U ⊓ W) := by
  have h1 := image_add_loss e U
  have h2 := image_add_loss e W
  have h3 := image_add_loss e (U ⊔ W)
  have h4 := image_add_loss e (U ⊓ W)
  rw [image_sup] at h3
  have h5 := mass_modular U W
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq (image e U) (image e W)
  have h7 := Submodule.finrank_mono (show image e (U ⊓ W) ≤ image e U ⊓ image e W from
    le_inf (image_mono e inf_le_left) (image_mono e inf_le_right))
  omega

/-- The image contains any given transformed component. The remaining
component dimensions therefore bound the entire nullity. -/
theorem loss_le_others [DecidableEq T] (e : T → V ≃ₗ[K] V) (U : T → Submodule K V) (i : T) :
    loss e U ≤ ∑ t ∈ univ.erase i, finrank K (U t) := by
  have h1 := image_add_loss e U
  have h2 := Submodule.finrank_mono (show (U i).map (e i).toLinearMap ≤ image e U from
    le_iSup (fun t => (U t).map (e t).toLinearMap) i)
  rw [LinearEquiv.finrank_map_eq] at h2
  unfold mass at h1
  have h3 := sum_erase_add univ (fun t => finrank K (U t)) (mem_univ i)
  omega


variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable (g : D → V ≃ₗ[K] V)

/-- Multiplication of the linear lifts need only hold up to a scalar. -/
def Projective (g : D → V ≃ₗ[K] V) : Prop :=
  ∀ x y, ∃ c : K, c ≠ 0 ∧
    (g x).toLinearMap.comp (g y).toLinearMap = c • (g (x + y)).toLinearMap

omit [FiniteDimensional K V] in
theorem projective_map (hg : Projective g) (x y : D) (U : Submodule K V) :
    (U.map (g y).toLinearMap).map (g x).toLinearMap = U.map (g (x + y)).toLinearMap := by
  obtain ⟨c, hc, h⟩ := hg x y
  rw [← Submodule.map_comp, h]
  exact Submodule.map_smul _ _ _ hc

omit [FiniteDimensional K V] in
theorem projective_zero (hg : Projective g) (U : Submodule K V) :
    U.map (g 0).toLinearMap = U := by
  apply Submodule.map_injective_of_injective (g 0).injective
  rw [projective_map g hg, add_zero]

variable (a : T → F)

/-- One fixed direction x determines the list of transforms for all labels. -/
def along (x : D) (t : T) : V ≃ₗ[K] V := g (a t • x)

/-- Translate each coordinate by its label difference from i. -/
def shift (U : T → Submodule K V) (i : T) (y : D) (t : T) : Submodule K V :=
  (U t).map (g ((a t - a i) • y)).toLinearMap

omit [Fintype T] [FiniteDimensional K V] in
theorem shift_fixed (hg : Projective g) (U : T → Submodule K V) (i : T) (y : D) :
    shift g a U i y i = U i := by
  rw [shift, sub_self, zero_smul, projective_zero g hg]

omit [FiniteDimensional K V] in
theorem shift_mass (U : T → Submodule K V) (i : T) (y : D) :
    mass (shift g a U i y) = mass U := by
  exact sum_congr rfl fun _ _ => LinearEquiv.finrank_map_eq _ _

omit [Fintype T] [FiniteDimensional K V] in
theorem image_shift (hg : Projective g) (U : T → Submodule K V) (i : T) (x y : D) :
    image (along g a x) (shift g a U i y) =
      (image (along g a (x + y)) U).map (g (-(a i • y))).toLinearMap := by
  unfold image
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro t
  have he : a t • x + (a t - a i) • y = -(a i • y) + a t • (x + y) := by
    rw [sub_smul, smul_add]
    abel
  rw [shift, along, along, projective_map g hg, projective_map g hg, he]

theorem loss_shift (hg : Projective g) (U : T → Submodule K V) (i : T) (x y : D) :
    loss (along g a x) (shift g a U i y) = loss (along g a (x + y)) U := by
  have h := image_add_loss (along g a x) (shift g a U i y)
  rw [image_shift g a hg, LinearEquiv.finrank_map_eq, shift_mass] at h
  exact Nat.add_left_cancel (h.trans (image_add_loss (along g a (x + y)) U).symm)

variable [Fintype D]

/-- The numerator of the uniform mean loss. -/
def total (U : T → Submodule K V) : ℕ := ∑ x, loss (along g a x) U

theorem total_supermodular (U W : T → Submodule K V) :
    total g a U + total g a W ≤ total g a (U ⊔ W) + total g a (U ⊓ W) := by
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun x _ => loss_supermodular (along g a x) U W

theorem total_invariant (hg : Projective g) (U : T → Submodule K V) (i : T) (y : D) :
    total g a (shift g a U i y) = total g a U := by
  unfold total
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => loss_shift g a hg U i x y

theorem total_step (hg : Projective g) (U : T → Submodule K V) (i : T) (y : D) :
    2 * total g a U ≤ total g a (U ⊔ shift g a U i y) + total g a (U ⊓ shift g a U i y) := by
  have h := total_supermodular g a U (shift g a U i y)
  rw [total_invariant g a hg, ← two_mul] at h
  exact h

theorem total_le_others [DecidableEq T] (U : T → Submodule K V) (i : T) :
    total g a U ≤ Fintype.card D * ∑ t ∈ univ.erase i, finrank K (U t) := by
  have h := sum_le_sum (s := univ) (fun x _ => loss_le_others (along g a x) U i)
  simpa only [total, sum_const, card_univ, smul_eq_mul] using h


/-- The orbit intersection hypothesis (4), with both denominators cleared.
Only its diagonal instance is used below. -/
def IntersectionBound (g : D → V ≃ₗ[K] V) : Prop :=
  ∀ A B : Submodule K V,
    (∑ x, finrank K ↥(A ⊓ B.map (g x).toLinearMap)) * finrank K V ≤
      finrank K A * (Fintype.card D * finrank K B)

omit [Fintype T] [FiniteDimensional K V] in
theorem shift_intersection (h4 : IntersectionBound g) (ha : Function.Injective a)
    (U : T → Submodule K V) {t i : T} (hti : t ≠ i) :
    (∑ y, finrank K ↥(U t ⊓ shift g a U i y t)) * finrank K V ≤
      Fintype.card D * (finrank K (U t)) ^ 2 := by
  have hne : a t - a i ≠ 0 := sub_ne_zero.mpr (ha.ne hti)
  have hsum : (∑ y, finrank K ↥(U t ⊓ shift g a U i y t)) =
      ∑ x, finrank K ↥(U t ⊓ (U t).map (g x).toLinearMap) := by
    exact Fintype.sum_equiv (Equiv.smulRight (β := D) hne) _ _ fun _ => rfl
  rw [hsum]
  exact (h4 (U t) (U t)).trans_eq (by ring)

variable [DecidableEq T]

omit [FiniteDimensional K V] in
/-- Select one direction for the whole tuple. The distinct labels ensure
each nonfixed shift is uniform, without independence across coordinates. -/
theorem exists_small_overlap (h4 : IntersectionBound g) (ha : Function.Injective a)
    (U : T → Submodule K V) (i : T) :
    ∃ y, (∑ t ∈ univ.erase i, finrank K ↥(U t ⊓ shift g a U i y t)) * finrank K V ≤
      ∑ t ∈ univ.erase i, (finrank K (U t)) ^ 2 := by
  let S (y : D) := ∑ t ∈ univ.erase i, finrank K ↥(U t ⊓ shift g a U i y t)
  obtain ⟨y, _, hy⟩ := exists_min_image univ S univ_nonempty
  refine ⟨y, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := D))⟩
  calc
    Fintype.card D * (S y * finrank K V) =
        ∑ _x : D, S y * finrank K V := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ ∑ x, S x * finrank K V :=
      sum_le_sum fun x hx => Nat.mul_le_mul_right _ (hy x hx)
    _ = ∑ t ∈ univ.erase i, (∑ x, finrank K ↥(U t ⊓ shift g a U i x t)) * finrank K V := by
      unfold S
      simp only [sum_mul]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun _ ht => shift_intersection g a h4 ha U (mem_erase.mp ht).1

/-- The meet term in the supermodular estimate, before replacing each
component dimension by a uniform bound. -/
theorem exists_small_meet (h4 : IntersectionBound g) (ha : Function.Injective a)
    (U : T → Submodule K V) (i : T) :
    ∃ y, total g a (U ⊓ shift g a U i y) * finrank K V ≤
      Fintype.card D * ∑ t ∈ univ.erase i, (finrank K (U t)) ^ 2 := by
  obtain ⟨y, hy⟩ := exists_small_overlap g a h4 ha U i
  refine ⟨y, ?_⟩
  have h := Nat.mul_le_mul_right (finrank K V)
    (total_le_others g a (U ⊓ shift g a U i y) i)
  rw [Nat.mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left _ hy)

omit [Fintype D] [Fintype T] [DecidableEq T] in
theorem join_growth (U : T → Submodule K V) (i t : T) (y : D) :
    finrank K ↥((U ⊔ shift g a U i y) t) ≤ 2 * finrank K (U t) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U t) (shift g a U i y t)
  have he : finrank K (shift g a U i y t) = finrank K (U t) :=
    LinearEquiv.finrank_map_eq _ _
  rw [he, ← two_mul] at h
  rw [Pi.sup_apply]
  omega

/-- One full recurrence step for any subset of distinct labels. Dividing
by 2·|D|·dim V gives the normalized inequality of E2. -/
theorem one_step (hg : Projective g) (h4 : IntersectionBound g) (ha : Function.Injective a)
    (U : T → Submodule K V) (i : T) (R : ℕ) (hR : ∀ t, finrank K (U t) ≤ R) :
    ∃ y : D,
      let W := U ⊔ shift g a U i y
      W i = U i ∧
      (∀ t, finrank K (W t) ≤ 2 * finrank K (U t)) ∧
      (2 * total g a U) * finrank K V ≤
        total g a W * finrank K V + Fintype.card D * ((Fintype.card T - 1) * R ^ 2) := by
  obtain ⟨y, hy⟩ := exists_small_meet g a h4 ha U i
  refine ⟨y, ?_, fun t => join_growth g a U i t y, ?_⟩
  · rw [Pi.sup_apply, shift_fixed g a hg, sup_idem]
  have h := Nat.mul_le_mul_right (finrank K V) (total_step g a hg U i y)
  rw [Nat.add_mul] at h
  refine h.trans (Nat.add_le_add_left (hy.trans (Nat.mul_le_mul_left _ ?_)) _)
  calc
    _ ≤ ∑ _t ∈ univ.erase i, R ^ 2 := sum_le_sum fun t _ => Nat.pow_le_pow_left (hR t) 2
    _ = _ := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ]


section Subset

variable [Fintype F]

omit [Fintype D] [Fintype T] [Fintype F] [DecidableEq T] [FiniteDimensional K V] in
/-- The orbit on a subset of labels lies in the full orbit, pointwise in x. -/
theorem subset_image_le (U : F → Submodule K V) (x : D) :
    image (along g a x) (U ∘ a) ≤ image (along g id x) U := by
  apply iSup_le
  intro t
  exact le_iSup (fun u => (U u).map (along g id x u).toLinearMap) (a t)

omit [DecidableEq T] [Fintype F] in
/-- For a common subspace B, the sum of full-orbit dimensions is at least
|D|·|T|·dim B minus the total loss on the subset, as used in J2. -/
theorem full_orbit_bound (B : Submodule K V) :
    Fintype.card D * (Fintype.card T * finrank K B) ≤
      (∑ x, finrank K (image (along g (id : F → F) x) (fun _ => B))) +
        total g a (fun _ => B) := by
  have h (x : D) : Fintype.card T * finrank K B ≤
      finrank K (image (along g (id : F → F) x) (fun _ => B)) +
        loss (along g a x) (fun _ => B) := by
    have hm := image_add_loss (along g a x) (fun _ => B)
    rw [mass, sum_const, card_univ, smul_eq_mul] at hm
    rw [← hm]
    exact Nat.add_le_add_right (Submodule.finrank_mono (subset_image_le g a (fun _ => B) x)) _
  simpa only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, total] using
    (sum_le_sum (s := univ) fun x _ => h x)

end Subset

end FFOrbit

