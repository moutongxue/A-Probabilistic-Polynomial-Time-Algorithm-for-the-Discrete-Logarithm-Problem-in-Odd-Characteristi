module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The intersection estimate in E2

All dimensions and sums below are natural numbers. The final inequality is (4)
with the population size and the ambient dimension cleared. This works even if
the coefficient field is infinite or has positive characteristic.
-/

namespace FFIntersection

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {I Γ : Type*}

/-- A bounded integer-valued supermodular function on the lattice of subspaces
has a largest maximizing subspace. No finiteness of this lattice is needed. -/
theorem largest_maximizer (f : Submodule K V → ℤ)
    (hb : ∃ b : ℤ, ∀ U, f U ≤ b)
    (hs : ∀ U W, f U + f W ≤ f (U ⊔ W) + f (U ⊓ W)) :
    ∃ U, (∀ W, f W ≤ f U) ∧ (∀ W, f W = f U → W ≤ U) := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨m, ⟨U₀, h₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ U, f U = z)
    ⟨b, by rintro _ ⟨U, rfl⟩; exact hb U⟩ ⟨f ⊥, ⊥, rfl⟩
  have hm (W) : f W ≤ m := hmax _ ⟨W, rfl⟩
  obtain ⟨n, ⟨U, hU, hn⟩, hdim⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ W, f W = m ∧ (finrank K W : ℤ) = z)
    ⟨finrank K V, by
      rintro _ ⟨W, _, rfl⟩
      exact Int.ofNat_le.mpr W.finrank_le⟩
    ⟨finrank K U₀, U₀, h₀, rfl⟩
  refine ⟨U, fun W => (hm W).trans_eq hU.symm, ?_⟩
  intro W hW
  have hjoin : f (U ⊔ W) = m := by
    have := hs U W
    have := hm (U ⊓ W)
    have := hm (U ⊔ W)
    omega
  have hd := hdim _ ⟨U ⊔ W, hjoin, rfl⟩
  have hle : U ≤ U ⊔ W := le_sup_left
  have hEq : U = U ⊔ W := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (Int.ofNat_le.mp (hd.trans_eq hn.symm)))
  exact le_sup_right.trans_eq hEq.symm

/-- Irreducibility forces a largest maximizer of an invariant function to
be either the zero space or the ambient space. -/
theorem invariant_maximum (g : Γ → V ≃ₗ[K] V)
    (hirr : ∀ U : Submodule K V, (∀ j, U.map (g j).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (f : Submodule K V → ℤ)
    (hb : ∃ b : ℤ, ∀ U, f U ≤ b)
    (hs : ∀ U W, f U + f W ≤ f (U ⊔ W) + f (U ⊓ W))
    (hinv : ∀ U j, f (U.map (g j).toLinearMap) = f U)
    (hbot : f ⊥ = 0) (htop : f ⊤ = 0) (A : Submodule K V) :
    f A ≤ 0 := by
  obtain ⟨U, hmax, hlarge⟩ := largest_maximizer f hb hs
  have hfix (j) : U.map (g j).toLinearMap = U :=
    Submodule.eq_of_le_of_finrank_eq (hlarge _ (hinv U j)) ((g j).finrank_map_eq U)
  have hz : f U = 0 := by
    rcases hirr U hfix with h | h
    · exact h ▸ hbot
    · exact h ▸ htop
  exact (hmax A).trans_eq hz

variable [Fintype I]

/-- The numerator of the uniform mean intersection dimension. -/
noncomputable def intersectionSum (W : I → Submodule K V) (A : Submodule K V) : ℕ :=
  ∑ i, finrank K ↥(A ⊓ W i)

/-- Dimension is modular. Intersecting each summand with a fixed subspace
turns the dimension identity into a supermodular inequality. -/
theorem intersectionSum_supermodular (W : I → Submodule K V) (A B : Submodule K V) :
    intersectionSum W A + intersectionSum W B ≤
      intersectionSum W (A ⊔ B) + intersectionSum W (A ⊓ B) := by
  unfold intersectionSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  refine Nat.add_le_add (Submodule.finrank_mono ?_) (Submodule.finrank_mono ?_)
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  · exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)

/-- Abstract intersection estimate. The sampled family may have repetitions.
The invariant sum and irreducibility can be witnessed by any family of
linear automorphisms. -/
theorem invariant_intersection_bound (g : Γ → V ≃ₗ[K] V)
    (hirr : ∀ U : Submodule K V, (∀ j, U.map (g j).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (W : I → Submodule K V)
    (hinv : ∀ U : Submodule K V, ∀ j,
      intersectionSum W (U.map (g j).toLinearMap) = intersectionSum W U)
    (A : Submodule K V) :
    intersectionSum W A * finrank K V ≤ finrank K A * intersectionSum W ⊤ := by
  -- This integer has the sign of the difference of the two normalized means.
  let D := finrank K V
  let C := intersectionSum W ⊤
  let f (U : Submodule K V) : ℤ :=
    ((intersectionSum W U * D : ℕ) : ℤ) - ((finrank K U * C : ℕ) : ℤ)
  have hb : ∃ b : ℤ, ∀ U, f U ≤ b := by
    refine ⟨(C * D : ℕ), fun U => ?_⟩
    have hU : intersectionSum W U ≤ C := by
      exact Finset.sum_le_sum fun i _ =>
        Submodule.finrank_mono (inf_le_inf_right (W i) le_top)
    have := Nat.mul_le_mul_right D hU
    unfold f
    omega
  have hs (U T) : f U + f T ≤ f (U ⊔ T) + f (U ⊓ T) := by
    have h := Nat.mul_le_mul_right D (intersectionSum_supermodular W U T)
    have hd := congrArg (fun t : ℕ => t * C) (Submodule.finrank_sup_add_finrank_inf_eq U T)
    simp only [Nat.add_mul] at h hd
    unfold f
    omega
  have hfi (U : Submodule K V) (j) : f (U.map (g j).toLinearMap) = f U := by
    unfold f
    rw [hinv, LinearEquiv.finrank_map_eq]
  have hbot : f ⊥ = 0 := by
    have hz : intersectionSum W ⊥ = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      exact (congrArg (fun P : Submodule K V => finrank K P)
        (bot_inf_eq (W i))).trans (finrank_bot K V)
    simp [f, hz]
  have htop : f ⊤ = 0 := by simp [f, C, D, Int.mul_comm]
  have h := invariant_maximum g hirr f hb hs hfi hbot htop A
  exact Int.ofNat_le.mp (sub_nonpos.mp h)

/-- Formula (4), with denominators cleared. For projective translations the
index permutation is translation in the index group. Scalar factors disappear
on subspaces, so the hypothesis concerns only the induced maps on subspaces. -/
theorem orbit_intersection_bound (g : I → V ≃ₗ[K] V)
    (hirr : ∀ U : Submodule K V, (∀ j, U.map (g j).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (hperm : ∀ j, ∃ e : Equiv.Perm I, ∀ i (U : Submodule K V),
       (U.map (g i).toLinearMap).map (g j).toLinearMap = U.map (g (e i)).toLinearMap)
    (A B : Submodule K V) :
    (∑ i, finrank K ↥(A ⊓ B.map (g i).toLinearMap)) * finrank K V ≤
      finrank K A * (Fintype.card I * finrank K B) := by
  let W := fun i => B.map (g i).toLinearMap
  have hinv (U : Submodule K V) (j) :
      intersectionSum W (U.map (g j).toLinearMap) = intersectionSum W U := by
    obtain ⟨e, he⟩ := hperm j
    unfold intersectionSum
    rw [← Equiv.sum_comp e (fun i => finrank K ↥(U.map (g j).toLinearMap ⊓ W i))]
    apply Finset.sum_congr rfl
    intro i _
    have hmap : U.map (g j).toLinearMap ⊓ W (e i) =
        (U ⊓ W i).map (g j).toLinearMap := by
      rw [Submodule.map_inf _ (g j).injective]
      exact congrArg (fun P => U.map (g j).toLinearMap ⊓ P) (he i B).symm
    exact (congrArg (fun P : Submodule K V => finrank K P) hmap).trans
      ((g j).finrank_map_eq _)
  have ht : intersectionSum W ⊤ = Fintype.card I * finrank K B := by
    have h (i : I) : finrank K ↥(⊤ ⊓ W i) = finrank K B :=
      (congrArg (fun P : Submodule K V => finrank K P) (top_inf_eq (W i))).trans
        ((g i).finrank_map_eq B)
    simp [intersectionSum, h]
  rw [← ht]
  exact invariant_intersection_bound g hirr W hinv A

variable {X : Type*} [AddCommGroup X] [Fintype X]

/-- Translation followed by multiplication by one character. The extra phase
in E2 is a nonzero scalar depending only on the index of the operator. -/
def weightedShift (χ : X → X → K) (i : X × X) : (X → K) →ₗ[K] (X → K) where
  toFun f z := χ i.2 z * f (z + i.1)
  map_add' f h := by funext z; exact mul_add _ _ _
  map_smul' a f := by funext z; exact mul_left_comm _ _ _

/-- Separating diagonal characters and translations act irreducibly.
The proof kills one unwanted coordinate at a time, without dividing by |X|. -/
theorem weightedShift_irreducible (χ : X → X → K)
    (hne : ∀ w z, χ w z ≠ 0)
    (hsep : ∀ y z, y ≠ z → ∃ w, χ w y ≠ χ w z)
    (U : Submodule K (X → K)) (hstable : ∀ i, U.map (weightedShift χ i) = U) :
    U = ⊥ ∨ U = ⊤ := by
  classical
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  have hact (i) (f) (hf : f ∈ U) : weightedShift χ i f ∈ U :=
    hstable i ▸ Submodule.mem_map_of_mem (f := weightedShift χ i) hf
  obtain ⟨f, hf, hf₀⟩ := U.ne_bot_iff.mp hbot
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf₀ (funext h)
  have hsingle (y : X) (a : K) : Pi.single y a ∈ U := by
    have isolate (s : Finset X) (hy : y ∉ s) :
        ∃ h ∈ U, h y ≠ 0 ∧ ∀ z ∈ s, h z = 0 := by
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨_, hact (x - y, 0) f hf, ?_, by simp⟩
        change χ 0 y * f (y + (x - y)) ≠ 0
        rw [add_sub_cancel]
        exact mul_ne_zero (hne _ _) hx
      | @insert z s _ ih =>
        obtain ⟨hyz, hys⟩ := not_or.mp (mt Finset.mem_insert.mpr hy)
        obtain ⟨w, hw⟩ := hsep y z hyz
        obtain ⟨h, hU, h₀, hh⟩ := ih hys
        let k := weightedShift χ (0, w) h - χ w z • h
        have hk (t) : k t = (χ w t - χ w z) * h t := by
          change χ w t * h (t + 0) - χ w z * h t = _
          rw [add_zero, sub_mul]
        refine ⟨k, U.sub_mem (hact _ h hU) (U.smul_mem _ hU), ?_, ?_⟩
        · rw [hk]
          exact mul_ne_zero (sub_ne_zero.mpr hw) h₀
        · intro t ht
          rw [hk]
          rcases Finset.mem_insert.mp ht with rfl | hts
          · simp
          · rw [hh _ hts, mul_zero]
    obtain ⟨h, hU, h₀, hh⟩ := isolate (Finset.univ.erase y) (Finset.notMem_erase _ _)
    have heq : Pi.single y a = (a / h y) • h := by
      funext z
      rw [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hz : z = y
      · subst z
        rw [ite_eq_left rfl, div_mul_cancel₀ _ h₀]
      · rw [ite_eq_right hz, hh z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩), mul_zero]
    rw [heq]
    exact U.smul_mem _ hU
  apply Submodule.eq_top_iff'.mpr
  intro h
  have heq : (∑ y, Pi.single y (h y)) = h := by
    funext z
    simp [Finset.sum_apply, Pi.single_apply]
  exact heq ▸ U.sum_mem (fun i _ => hsingle i (h i))

/-- Formula (4) for weighted translations on an arbitrary finite abelian group.
In E2 the pairing is χ(w,z) = ψ(w ⋅ z) and the scalar is ψ(w ⋅ v / 2). -/
theorem weightedShift_intersection_bound (χ : X → X → K)
    (hne : ∀ w z, χ w z ≠ 0)
    (hl : ∀ u v z, χ (u + v) z = χ u z * χ v z)
    (hr : ∀ w y z, χ w (y + z) = χ w y * χ w z)
    (hsep : ∀ y z, y ≠ z → ∃ w, χ w y ≠ χ w z)
    (c : X × X → K) (hc : ∀ i, c i ≠ 0)
    (A B : Submodule K (X → K)) :
    (∑ i, finrank K ↥(A ⊓ B.map (c i • weightedShift χ i))) * Fintype.card X ≤
      finrank K A * (Fintype.card (X × X) * finrank K B) := by
  have hinj (i) : Function.Injective (weightedShift χ i) := by
    intro f h he
    funext z
    have hz := mul_left_cancel₀ (hne i.2 (z - i.1)) (congrFun he (z - i.1))
    simpa using hz
  let g (i) := LinearEquiv.ofInjectiveEndo (weightedShift χ i) (hinj i)
  have hirr (U : Submodule K (X → K))
      (h : ∀ i, U.map (g i).toLinearMap = U) : U = ⊥ ∨ U = ⊤ :=
    weightedShift_irreducible χ hne hsep U h
  have hperm (j : X × X) : ∃ e : Equiv.Perm (X × X), ∀ i (U : Submodule K (X → K)),
      (U.map (g i).toLinearMap).map (g j).toLinearMap = U.map (g (e i)).toLinearMap := by
    refine ⟨Equiv.addLeft j, fun i U => ?_⟩
    have hcomp : (g j).toLinearMap.comp (g i).toLinearMap =
        χ i.2 j.1 • (g (j + i)).toLinearMap := by
      apply LinearMap.ext
      intro f
      funext z
      change χ j.2 z * (χ i.2 (z + j.1) * f (z + j.1 + i.1)) =
        χ i.2 j.1 * (χ (j.2 + i.2) z * f (z + (j.1 + i.1)))
      rw [hr, hl, add_assoc]
      ac_rfl
    rw [← Submodule.map_comp, hcomp]
    exact Submodule.map_smul _ _ _ (hne _ _)
  have heq (i) : finrank K ↥(A ⊓ B.map (c i • weightedShift χ i)) =
      finrank K ↥(A ⊓ B.map (g i).toLinearMap) :=
    congrArg (fun P : Submodule K (X → K) => finrank K ↥(A ⊓ P))
      (Submodule.map_smul _ _ _ (hc i))
  simp_rw [heq]
  rw [← finrank_pi K]
  exact orbit_intersection_bound g hirr hperm A B

section DotProduct

variable {F J : Type*} [Field F] [Fintype F] [Fintype J] [DecidableEq J]

/-- The operator used in E2 for a nontrivial additive character on F. -/
def phaseTranslation (ψ : F → K) (i : (J → F) × (J → F)) :
    ((J → F) → K) →ₗ[K] ((J → F) → K) :=
  ψ ((∑ r, i.2 r * i.1 r) / 2) •
    weightedShift (fun w z => ψ (∑ r, w r * z r)) i

/-- The exact E2 bound on the coordinate space F^J. Only the field laws
and the two character identities plus nontriviality are required. -/
theorem phaseTranslation_intersection_bound (ψ : F → K)
    (hzero : ψ 0 = 1) (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hnt : ∃ t, ψ t ≠ 1) (A B : Submodule K ((J → F) → K)) :
    (∑ i, finrank K ↥(A ⊓ B.map (phaseTranslation ψ i))) * Fintype.card (J → F) ≤
      finrank K A * (Fintype.card ((J → F) × (J → F)) * finrank K B) := by
  have hn (a) : ψ a ≠ 0 := by
    intro ha
    have h := hadd a (-a)
    rw [add_neg_cancel, hzero, ha, zero_mul] at h
    exact one_ne_zero h
  let χ (w z : J → F) := ψ (∑ r, w r * z r)
  have hl (u v z) : χ (u + v) z = χ u z * χ v z := by
    simp only [χ, Pi.add_apply, add_mul, Finset.sum_add_distrib, hadd]
  have hr (w y z) : χ w (y + z) = χ w y * χ w z := by
    simp only [χ, Pi.add_apply, mul_add, Finset.sum_add_distrib, hadd]
  have hsep (y z) (hyz : y ≠ z) : ∃ w, χ w y ≠ χ w z := by
    obtain ⟨r, hr₀⟩ : ∃ r, y r ≠ z r := by
      by_contra! h
      exact hyz (funext h)
    obtain ⟨t, ht⟩ := hnt
    let w : J → F := Pi.single r (t / (y r - z r))
    have hdiff : χ w (y - z) = ψ t := by
      unfold χ
      congr 1
      rw [Finset.sum_eq_single r]
      · simp [w, div_mul_cancel₀ _ (sub_ne_zero.mpr hr₀)]
      · intro i _ hi
        simp [w, hi]
      · simp
    refine ⟨w, fun he => ht ?_⟩
    apply mul_right_cancel₀ (show χ w z ≠ 0 from hn _)
    rw [← hdiff, ← hr, sub_add_cancel, he, one_mul]
  exact weightedShift_intersection_bound χ (fun _ _ => hn _) hl hr hsep
    (fun i => ψ ((∑ r, i.2 r * i.1 r) / 2)) (fun _ => hn _) A B

end DotProduct

end FFIntersection
