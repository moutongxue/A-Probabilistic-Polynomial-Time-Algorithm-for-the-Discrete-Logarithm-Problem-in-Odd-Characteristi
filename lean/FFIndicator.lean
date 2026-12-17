module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! Exact truncated indicators over a commutative ring, corresponding to F1–F2. -/

@[expose] public section
open Finset

namespace FFIndicator
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]


/-- At a common zero, all b factors vanish after reduction. Raising
the factors to p-1 gains b(p-1) digits of divisibility. -/
theorem zero_gain {t : R} {p b : ℕ} (C : Fin b → R)
    (h : ∀ i, t ∣ C i) : t^(b*(p-1)) ∣ ∏ i, C i ^ (p-1) := by
  rw [prod_pow, pow_mul]
  apply pow_dvd_pow_of_dvd
  have h0 := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin b => t) C (fun i _ => h i)
  simpa only [prod_const, card_univ, Fintype.card_fin] using h0

theorem column_exponent (p b : ℕ) (hp : 0 < p) :
    (∑ i ∈ range b, p^i * (p-1)) + 1 = p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, add_right_comm, ih, pow_succ]
    have h : 1 + (p-1) = p := by omega
    calc
      _ = p^b * (1+(p-1)) := by ring
      _ = _ := by rw [h]

theorem nonzero_test {S : Type*} [CommRing S] (φ : R →+* S)
    {p b : ℕ} (hp : 0 < p) (C : Fin b → R) (z : S)
    (hz : z^(p^b - 1) = 1) (h : ∀ i, φ (C i) = z^(p^i.val)) :
    φ (∏ i, C i ^ (p-1)) = 1 := by
  have h' := column_exponent p b hp
  have he : (∑ i ∈ range b, p^i * (p-1)) = p^b - 1 := by omega
  rw [map_prod]
  simp_rw [map_pow, h, ← pow_mul]
  rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => p^i * (p-1)), he, hz]

theorem inverse_step (z : R) (r n : ℕ) :
    (1-z) * (∑ k ∈ range (n+1), (Nat.multichoose (r+1) k : R) * z^k) =
    (∑ k ∈ range (n+1), (Nat.multichoose r k : R) * z^k)
      - (Nat.multichoose (r+1) n : R) * z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ (n+1), sum_range_succ (fun k => (Nat.multichoose r k : R) * z^k) (n+1)]
    rw [mul_add, ih, Nat.multichoose_succ_succ, Nat.cast_add]
    ring

theorem inverse_truncated (z : R) (r s : ℕ) (hs : 0 < s) (hz : z^s = 0) :
    (1-z)^r * (∑ k : Fin s, (Nat.multichoose r k.val : R) * z^k.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.multichoose r k : R) * z^k)]
  cases s with
  | zero => omega
  | succ n =>
    induction r with
    | zero => simp [sum_range_succ']
    | succ r ih =>
      rw [pow_succ, mul_assoc, inverse_step, hz, mul_zero, sub_zero, ih]

theorem enough_factors {t : R} {s : ℕ} (ht : t^s = 0)
    {e : ι → ℕ} {A : ι → R} (he : s ≤ ∑ i, e i) (hd : ∀ i, t^(e i) ∣ A i) :
    ∏ i, A i = 0 := by
  have h := dvd_trans (pow_dvd_pow t he)
    ((prod_pow_eq_pow_sum univ e t) ▸ (prod_dvd_prod_of_dvd (fun i => t^(e i)) A (s := univ)
      (fun i _ => hd i)) : t^(∑ i, e i) ∣ ∏ i, A i)
  rw [ht, zero_dvd_iff] at h
  exact h


section
variable [DecidableEq ι]

noncomputable def indicator (Z : ι → R) (r s : ℕ) : R :=
    (∏ i, (1 - Z i)^r) *
    ∑ ν ∈ (univ : Finset (ι → Fin s)).filter (fun ν => (∑ i, (ν i).val) < s),
        ∏ i, (Nat.multichoose r (ν i).val : R) * Z i ^ (ν i).val

/-- Every failed test contributes r factors of the uniformizer. -/
theorem on_failure {t : R} {τ r s : ℕ} (ht : t^τ = 0) (Z : ι → R)
    (bad : Finset ι) (hcard : τ ≤ bad.card * r)
    (hbad : ∀ i ∈ bad, t ∣ 1-Z i) : indicator Z r s = 0 := by
  have h₁ : t^(bad.card * r) ∣ ∏ i ∈ bad, (1-Z i)^r := by
    rw [pow_mul, ← prod_const, ← prod_pow]
    exact prod_dvd_prod_of_dvd (fun _ => t^r) (fun i => (1-Z i)^r)
      (fun i hi => pow_dvd_pow_of_dvd (hbad i hi) r)
  have h := dvd_trans (pow_dvd_pow t hcard) (dvd_trans h₁
    (prod_dvd_prod_of_subset bad univ (fun i => (1-Z i)^r) (subset_univ bad)))
  rw [ht, zero_dvd_iff] at h
  rw [indicator, h, zero_mul]

/-- Truncating by *total* degree is exact, even if the ring has zero divisors. -/
theorem on_success {t : R} {τ b s : ℕ} (r : ℕ) (ht : t^τ = 0) (Z : ι → R)
    (hs : 0 < s) (hτ : τ ≤ b*s) (hZ : ∀ i, t^b ∣ Z i) : indicator Z r s = 1 := by
  have hs0 : (t^b)^s = 0 := by
    rw [← pow_mul]
    have h := pow_dvd_pow t hτ
    rw [ht, zero_dvd_iff] at h
    exact h
  have hZi (i : ι) : Z i ^ s = 0 := by
    have h := pow_dvd_pow_of_dvd (hZ i) s
    rw [hs0, zero_dvd_iff] at h
    exact h
  let f (i : ι) (k : Fin s) := (Nat.multichoose r k.val : R) * Z i ^ k.val
  have h0 (ν : ι → Fin s) (hν : s ≤ ∑ i, (ν i).val) :
      ∏ i, f i (ν i) = 0 := by
    refine enough_factors hs0 hν (fun i => ?_)
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hZ i) (ν i).val) _
  have hsums :
      (∑ ν ∈ (univ : Finset (ι → Fin s)).filter (fun ν => (∑ i, (ν i).val) < s),
         ∏ i, f i (ν i)) = ∏ i, ∑ k, f i k := by
    rw [Fintype.prod_sum]
    refine sum_subset (filter_subset _ _) ?_
    intro ν hmem hn
    exact h0 ν (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hmem,h⟩)))
  unfold indicator
  rw [hsums, ← prod_mul_distrib]
  exact prod_eq_one (fun i _ => inverse_truncated (Z i) r s hs (hZi i))

end

end FFIndicator
