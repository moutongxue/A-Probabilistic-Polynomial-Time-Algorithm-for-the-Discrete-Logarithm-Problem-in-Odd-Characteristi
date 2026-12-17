module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section

/-!
# Toeplitz compression and the unique least weight

For a rectangular matrix A with n columns, specialize the variable on
diagonal j−i of the multiplier to X^((n+j−i)^2). Multilinearity expands
the determinant into a sum over *all* functions f selecting one row per
position. The coefficient contributed by f is the minor in that row
order. No hypothesis of independent diagonal entries is used.

All exponents are natural numbers, and all coefficient calculations take
place over an arbitrary field, including fields of positive characteristic.
-/

noncomputable section

namespace FFToeplitz

open Finset Matrix Polynomial

variable {n m : ℕ}

/-- The fixed shift n makes every natural subtraction exact. -/
def weight (i : Fin n) (j : Fin m) : ℕ := (n + j.val - i.val) ^ 2

def cost (f : Fin n → Fin m) : ℕ := ∑ i, weight i (f i)

theorem weight_strict (i : Fin n) : StrictMono (weight (m := m) i) := by
  intro a b h
  unfold weight
  exact Nat.pow_lt_pow_left (Nat.sub_lt_sub_right (by omega)
    (Nat.add_lt_add_left (show a.val < b.val from h) n)) (by decide)

/-- A coordinatewise smaller row set has smaller cost unless identical. -/
theorem cost_strict {f g : Fin n → Fin m} (h : ∀ i, f i ≤ g i) (hne : f ≠ g) :
    cost f < cost g := by
  have hex : ∃ i, f i ≠ g i := by
    by_contra! hfg
    exact hne (funext hfg)
  obtain ⟨i, hi⟩ := hex
  exact sum_lt_sum (fun j _ => (weight_strict j).monotone (h j))
    ⟨i, mem_univ _, weight_strict i (lt_of_le_of_ne (h i) hi)⟩

theorem cost_mono {f g : Fin n → Fin m} (h : ∀ i, f i ≤ g i) :
    cost f ≤ cost g :=
  sum_le_sum fun i _ => (weight_strict i).monotone (h i)

private theorem weight_cast (i : Fin n) (j : Fin m) :
    (weight i j : ℤ) = ((n : ℤ) + j.val - i.val) ^ 2 := by
  unfold weight
  rw [Int.natCast_pow, Int.natCast_sub (by omega), Int.natCast_add]

/-- Uncrossing an inversion reduces the sum by 2(j−i)(a−b). -/
theorem uncross {i j : Fin n} {a b : Fin m} (hij : i < j) (hba : b < a) :
    weight i b + weight j a < weight i a + weight j b := by
  have h₁ : (i.val : ℤ) < j.val := by omega
  have h₂ : (b.val : ℤ) < a.val := by omega
  have h : (weight i b : ℤ) + weight j a < weight i a + (weight j b : ℤ) := by
    simp only [weight_cast]
    nlinarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  exact_mod_cast h

private lemma split_sum (a : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) :
    (∑ k, a k) = (∑ k ∈ (univ.erase i).erase j, a k) + (a i + a j) := by
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add (univ.erase i) _
    (mem_erase.mpr ⟨h.symm, mem_univ j⟩)]
  omega

theorem swap_decreases {f : Fin n → Fin m} {i j : Fin n}
    (hij : i < j) (hinv : f j < f i) :
    cost (f ∘ Equiv.swap i j) < cost f := by
  unfold cost
  rw [split_sum _ hij.ne, split_sum (fun k => weight k (f k)) hij.ne]
  have heq : (∑ k ∈ (univ.erase i).erase j, weight k ((f ∘ Equiv.swap i j) k)) =
      ∑ k ∈ (univ.erase i).erase j, weight k (f k) := by
    refine sum_congr rfl fun k hk => ?_
    have hkj := (mem_erase.mp hk).1
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [heq]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact Nat.add_lt_add_left (uncross hij hinv) _

/-- Every minimum-cost ordering of a strictly increasing list is the identity. -/
theorem minimizing_perm_is_id {f : Fin n → Fin m} (hf : StrictMono f)
    (σ : Equiv.Perm (Fin n))
    (hmin : ∀ τ : Equiv.Perm (Fin n), cost (f ∘ σ) ≤ cost (f ∘ τ)) :
    (σ : Fin n → Fin n) = id := by
  have hm : StrictMono (σ : Fin n → Fin n) := by
    intro i j hij
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h|h
    · exact h
    · exact False.elim ((not_lt.mpr (hmin ((Equiv.swap i j).trans σ)))
        (swap_decreases (f := f ∘ σ) hij (hf h)))
  exact le_antisymm hm.le_id hm.id_le

theorem cost_permutation {f : Fin n → Fin m} (hf : StrictMono f)
    (σ : Equiv.Perm (Fin n)) : cost f ≤ cost (f ∘ σ) := by
  obtain ⟨τ, _, hτ⟩ := exists_min_image univ
    (fun π : Equiv.Perm (Fin n) => cost (f ∘ π)) univ_nonempty
  have hid := minimizing_perm_is_id hf τ fun π => hτ π (mem_univ π)
  simpa only [hid, Function.comp_id] using hτ σ (mem_univ σ)

theorem cost_permutation_strict {f : Fin n → Fin m} (hf : StrictMono f)
    (σ : Equiv.Perm (Fin n)) (hne : σ ≠ 1) : cost f < cost (f ∘ σ) := by
  by_contra! h
  have hid := minimizing_perm_is_id hf σ fun π => h.trans (cost_permutation hf π)
  exact hne (Equiv.ext fun i => congrFun hid i)


section Minors

variable {K : Type} [Field K]

/-- The selected rows in their given order, with repetitions allowed. -/
def rows (A : Matrix (Fin m) (Fin n) K) (f : Fin n → Fin m) :
    Matrix (Fin n) (Fin n) K := A.submatrix f id

def minor (A : Matrix (Fin m) (Fin n) K) (f : Fin n → Fin m) : K :=
  (rows A f).det

variable {A : Matrix (Fin m) (Fin n) K} {f g : Fin n → Fin m}

theorem minor_injective (hf : minor A f ≠ 0) : Function.Injective f := by
  intro i j hij
  by_contra h
  apply hf
  apply Matrix.det_zero_of_row_eq h
  ext k
  simp only [rows, submatrix_apply, hij]

theorem minor_swapped (hf : minor A f ≠ 0) {i j : Fin n} (h : i ≠ j) :
    minor A (f ∘ Equiv.swap i j) ≠ 0 := by
  change ((rows A f).submatrix (Equiv.swap i j) id).det ≠ 0
  rw [det_permute, Equiv.Perm.sign_swap h]
  simpa using (show (rows A f).det ≠ 0 from hf)

/-- Two nonzero minors admit a matching of positions such that each
one-row exchange preserves nonvanishing. Expand the determinant of the
change-of-basis matrix and take one nonzero permutation term. -/
theorem exchange_permutation (hf : minor A f ≠ 0) (hg : minor A g ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ j, minor A (Function.update f (σ j) (g j)) ≠ 0 := by
  let F := rows A f
  let G := rows A g
  let P := G * F⁻¹
  have hF : F.det ≠ 0 := hf
  have hG : G.det ≠ 0 := hg
  have hmul : P * F = G := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF), Matrix.mul_one]
  have hP : Pᵀ.det ≠ 0 := by
    rw [det_transpose]
    intro hzero
    apply hG
    rw [← hmul, det_mul, hzero, zero_mul]
  rw [det_apply'] at hP
  obtain ⟨σ, _, hterm⟩ := exists_ne_zero_of_sum_ne_zero hP
  have hprod : (∏ j, Pᵀ (σ j) j) ≠ 0 := right_ne_zero_of_mul hterm
  refine ⟨σ, fun j => ?_⟩
  have hp : P j (σ j) ≠ 0 := prod_ne_zero_iff.mp hprod j (mem_univ j)
  have hrow : G j = ∑ k, P j k • F k := by
    ext x
    rw [← hmul]
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hup : rows A (Function.update f (σ j) (g j)) = F.updateRow (σ j) (G j) := by
    ext k x
    by_cases h : k = σ j <;> simp [F, G, rows, updateRow_apply, h]
  rw [minor, hup, hrow, det_updateRow_sum, smul_eq_mul]
  exact mul_ne_zero hp hF

/-- A minimum among all nonzero ordered minors. -/
def Minimizes (A : Matrix (Fin m) (Fin n) K) (f : Fin n → Fin m) : Prop :=
  minor A f ≠ 0 ∧ ∀ g, minor A g ≠ 0 → cost f ≤ cost g

theorem exists_minimizer (hrank : ∃ r, minor A r ≠ 0) : ∃ r, Minimizes A r := by
  classical
  let s := univ.filter fun r => minor A r ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨r, hr⟩ := hrank
    exact ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩
  obtain ⟨r, hr, hmin⟩ := exists_min_image s cost hs
  exact ⟨r, (mem_filter.mp hr).2, fun g hg => hmin g (mem_filter.mpr ⟨mem_univ g, hg⟩)⟩

theorem Minimizes.sorted (hf : Minimizes A f) : StrictMono f := by
  intro i j hij
  rcases lt_or_gt_of_ne ((minor_injective hf.1).ne hij.ne) with h|h
  · exact h
  · exact False.elim ((not_lt.mpr (hf.2 _ (minor_swapped hf.1 hij.ne)))
      (swap_decreases hij h))

/-- A cheaper single replacement is impossible at a minimum. -/
theorem Minimizes.matching (hf : Minimizes A f) (hg : minor A g ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, f (σ j) ≤ g j := by
  obtain ⟨σ, hσ⟩ := exchange_permutation hf.1 hg
  refine ⟨σ, fun j => ?_⟩
  by_contra! hj
  apply (not_lt.mpr (hf.2 _ (hσ j)))
  apply cost_strict
  · intro k
    by_cases h : k = σ j
    · subst k; simpa using hj.le
    · simp [h]
  · intro heq
    exact hj.ne (by simpa using congrFun heq (σ j))

/-- There is exactly one ordered row choice of least weight among
all nonzero minors, including all possible row permutations. -/
theorem Minimizes.strict (hf : Minimizes A f) (hg : minor A g ≠ 0) (hne : f ≠ g) :
    cost f < cost g := by
  obtain ⟨σ, hσ⟩ := hf.matching hg
  by_cases h : σ = 1
  · subst σ; exact cost_strict hσ hne
  · exact (cost_permutation_strict hf.sorted σ h).trans_le (cost_mono hσ)


/-- This minimizer is the coordinatewise first basis. If g is another
sorted basis, the first i+1 matched entries cannot all precede position i. -/
theorem Minimizes.greedy (hf : Minimizes A f) (hg : minor A g ≠ 0)
    (hmono : StrictMono g) (i : Fin n) : f i ≤ g i := by
  obtain ⟨σ, hσ⟩ := hf.matching hg
  by_contra! h
  let inc : Fin (i.val + 1) → Fin n := fun j => ⟨j.val, by omega⟩
  have hlt (j : Fin (i.val + 1)) : σ (inc j) < i := by
    apply hf.sorted.lt_iff_lt.mp
    have hji : inc j ≤ i := Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt)
    exact ((hσ _).trans (hmono.monotone hji)).trans_lt h
  let r : Fin (i.val + 1) → Fin i.val := fun j => ⟨(σ (inc j)).val, hlt j⟩
  have hinj : Function.Injective r := by
    intro j k heq
    have he : σ (inc j) = σ (inc k) := Fin.ext (congrArg (@Fin.val i.val) heq)
    exact Fin.ext (congrArg (@Fin.val n) (σ.injective he))
  have hc := Fintype.card_le_of_injective r hinj
  simp only [Fintype.card_fin] at hc
  omega

/-- Any sorted basis satisfying the usual greedy prefix inequalities
has the strict minimum among all ordered nonzero minors. -/
theorem greedy_minimizes (hf : minor A f ≠ 0)
    (hfirst : ∀ r, minor A r ≠ 0 → StrictMono r → ∀ i, f i ≤ r i) :
    Minimizes A f := by
  obtain ⟨r, hr⟩ := exists_minimizer (A := A) ⟨f, hf⟩
  exact ⟨hf, fun g hg => (cost_mono (hfirst r hr.1 hr.sorted)).trans (hr.2 g hg)⟩

end Minors


section Expansion

/-- A direct row-by-row version of the rectangular determinant expansion.
It automatically includes the zero determinants with duplicate rows. -/
theorem det_rectangular {R : Type} [CommRing R]
    (U : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (U * B).det = ∑ f : Fin n → Fin m,
      (∏ i, U i (f i)) * (B.submatrix f id).det := by
  let D := (Matrix.detRowAlternating (n := Fin n) (R := R)).toMultilinearMap
  let row := fun i j => U i j • B j
  have hmat : U * B = Matrix.of (fun i => ∑ j, row i j) := by
    ext i t
    simp only [Matrix.mul_apply, Matrix.of_apply, row, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hmat]
  change D (fun i => ∑ j, row i j) = _
  rw [D.map_sum (α := fun _ => Fin m) row]
  refine sum_congr rfl fun f _ => ?_
  exact D.map_smul_univ (fun i => U i (f i)) (fun i => B (f i))

variable {K : Type} [Field K]

/-- The Toeplitz specialization over the polynomial ring K[X]. -/
def toeplitz (K : Type) [Field K] (n m : ℕ) : Matrix (Fin n) (Fin m) K[X] :=
  Matrix.of fun i j => X ^ weight i j

def compressed (A : Matrix (Fin m) (Fin n) K) : K[X] :=
  (toeplitz K n m * A.map C).det

theorem compressed_expansion (A : Matrix (Fin m) (Fin n) K) :
    compressed A = ∑ f : Fin n → Fin m, C (minor A f) * X ^ cost f := by
  rw [compressed, det_rectangular]
  refine sum_congr rfl fun f _ => ?_
  have hmap : ((A.map (C : K →+* K[X])).submatrix f id).det = C (minor A f) := by
    rw [minor, RingHom.map_det]
    rfl
  rw [hmap, mul_comm]
  exact congrArg (C (minor A f) * ·) (prod_pow_eq_pow_sum univ (fun i => weight i (f i)) X)

variable {A : Matrix (Fin m) (Fin n) K} {f : Fin n → Fin m}

theorem Minimizes.coeff (hf : Minimizes A f) :
    (compressed A).coeff (cost f) = minor A f := by
  rw [compressed_expansion, finsetSum_coeff, sum_eq_single_of_mem f (mem_univ f)]
  · simp
  · intro g _ h
    by_cases hg : minor A g = 0
    · simp [hg]
    · rw [coeff_C_mul_X_pow, ite_eq_right (hf.strict hg h.symm).ne]

theorem Minimizes.lower_coeff_zero (hf : Minimizes A f) {k : ℕ} (hk : k < cost f) :
    (compressed A).coeff k = 0 := by
  rw [compressed_expansion, finsetSum_coeff]
  refine sum_eq_zero fun g _ => ?_
  by_cases hg : minor A g = 0
  · simp [hg]
  · rw [coeff_C_mul_X_pow, ite_eq_right (hk.trans_le (hf.2 g hg)).ne]

/-- Full minor rank implies that the specialized determinant is nonzero
over K[X]. This conclusion does not require K to be an infinite field. -/
theorem compressed_ne_zero (hrank : ∃ r, minor A r ≠ 0) : compressed A ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_minimizer hrank
  intro h
  apply hf.1
  rw [← hf.coeff, h, coeff_zero]

end Expansion



section Symbolic

variable {K : Type} [Field K]

/-- One indeterminate for each diagonal. Its index is n+j−i, with
the shift n only relabelling the diagonals by positive naturals. -/
def symbolicU (K : Type) [Field K] (n m : ℕ) :
    Matrix (Fin n) (Fin m) (MvPolynomial ℕ K) :=
  Matrix.of fun i j => MvPolynomial.X (n + j.val - i.val)

def pencil (p : K) (B : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin n) (Fin n) (MvPolynomial ℕ K) :=
  (MvPolynomial.C p : MvPolynomial ℕ K) • (symbolicU K n m * A.map MvPolynomial.C) + B.map MvPolynomial.C

/-- Substitute Y·X^(d²) for the indeterminate of shifted index d.
Y keeps the total degree separate from the squared-offset weight. -/
def specialize (K : Type) [Field K] :
    MvPolynomial ℕ K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (C.comp C)
    (fun d : ℕ => (X : Polynomial (Polynomial K)) * C (X ^ (d ^ 2)))

theorem specialize_pencil (p : K) (B : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin m) (Fin n) K) :
    (pencil p B A).map (specialize K) =
      (X : Polynomial (Polynomial K)) •
        (C p • (toeplitz K n m * A.map C)).map C + (B.map C).map C := by
  apply Matrix.ext
  intro i j
  simp only [pencil, specialize, symbolicU, toeplitz, weight, Matrix.map_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    smul_eq_mul, map_add, map_mul, map_sum, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, RingHom.comp_apply, mul_sum]
  apply congrArg (fun t : Polynomial (Polynomial K) => t + C (C (B i j)))
  exact sum_congr rfl fun k _ => by ring

/-- The homogeneous component of degree n specializes to pⁿ·det(U(X)A).
This coefficient is unaffected by the fixed summand B. -/
theorem specialize_top_coeff (p : K) (B : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin m) (Fin n) K) :
    (specialize K (pencil p B A).det).coeff n = C p ^ n * compressed A := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, specialize_pencil]
  have h := Polynomial.coeff_det_X_add_C_card
    (C p • (toeplitz K n m * A.map C)) (B.map C)
  rw [Matrix.det_smul, Fintype.card_fin] at h
  exact h

theorem symbolic_nonzero {p : K} (hp : p ≠ 0) (B : Matrix (Fin n) (Fin n) K)
    {A : Matrix (Fin m) (Fin n) K} (hrank : ∃ r, minor A r ≠ 0) :
    (pencil p B A).det ≠ 0 := by
  have h := specialize_top_coeff p B A
  intro hz
  rw [hz, map_zero, coeff_zero] at h
  exact (mul_ne_zero (pow_ne_zero n (C_ne_zero.mpr hp)) (compressed_ne_zero hrank)) h.symm


theorem pencil_entry_degree (p : K) (B : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin m) (Fin n) K) (i j : Fin n) :
    (pencil p B A i j).totalDegree ≤ 1 := by
  simp only [pencil, symbolicU, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  apply (MvPolynomial.totalDegree_add _ _).trans
  refine max_le ?_ (by rw [MvPolynomial.totalDegree_C]; decide)
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, add_zero]

theorem pencil_det_degree (p : K) (B : Matrix (Fin n) (Fin n) K)
    (A : Matrix (Fin m) (Fin n) K) : (pencil p B A).det.totalDegree ≤ n := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  exact (sum_le_sum (fun i _ => pencil_entry_degree p B A (σ i) i)).trans (by simp)

/-- C3 in local coordinates over a field. Both claims concern a formal
polynomial, before any evaluations on a finite sampling set. -/
theorem toeplitz_compression {p : K} (hp : p ≠ 0) (B : Matrix (Fin n) (Fin n) K)
    {A : Matrix (Fin m) (Fin n) K} (hrank : ∃ r, minor A r ≠ 0) :
    (pencil p B A).det ≠ 0 ∧ (pencil p B A).det.totalDegree ≤ n :=
  ⟨symbolic_nonzero hp B hrank, pencil_det_degree p B A⟩

end Symbolic

end FFToeplitz

