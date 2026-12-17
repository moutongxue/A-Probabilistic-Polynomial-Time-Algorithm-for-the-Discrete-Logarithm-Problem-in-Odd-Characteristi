module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Finite cyclic carries in F3. Every scalar exponent stream has a unique
closed carry with the least residue, and we bound vector carries in 1-norm. -/
@[expose] public section
open Finset

namespace FFCarry

def number (p b : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range b, p^i * a i

theorem telescope (p : ℕ) (a z s : ℕ → ℕ) (b : ℕ)
    (h : ∀ i < b, a i + s i = z i + p * s (i+1)) :
    number p b a + s 0 = number p b z + p^b * s b := by
  induction b with
  | zero => simp [number]
  | succ b ih =>
    specialize ih (fun i hi => h i (by omega))
    have step := congrArg (fun x => p^b*x) (h b (by omega))
    simp only [number, sum_range_succ, pow_succ] at ih ⊢
    nlinarith

def carry (p : ℕ) (a : ℕ → ℕ) (q : ℕ) : ℕ → ℕ
  | 0 => q
  | i+1 => (a i + carry p a q i) / p

def digit (p : ℕ) (a : ℕ → ℕ) (q i : ℕ) : ℕ :=
  (a i + carry p a q i) % p

theorem digit_bound {p : ℕ} (hp : 1 < p) (a : ℕ → ℕ) (q b : ℕ) :
    number p b (digit p a q) < p^b := by
  induction b with
  | zero => simp [number]
  | succ b ih =>
    have h : digit p a q b + 1 ≤ p :=
      Nat.mod_lt _ (show 0 < p by omega)
    have hm := Nat.mul_le_mul_left (p^b) h
    simp only [number, sum_range_succ, pow_succ] at ih ⊢
    nlinarith

theorem least_carry {p b : ℕ} (hp : 1 < p) (hb : 0 < b) (a : ℕ → ℕ) :
    let q := number p b a / (p^b-1)
    carry p a q b = q ∧ number p b (digit p a q) = number p b a % (p^b-1) := by
  intro q
  have powPos : 0 < p^b := Nat.pow_pos (by omega)
  have eq := telescope p a (digit p a q) (carry p a q) b (by
    intro i _
    rw [digit, carry, Nat.mod_add_div])
  rw [carry] at eq
  have unique := (Nat.div_mod_unique powPos).mpr ⟨eq.symm, digit_bound hp a q b⟩
  have h1 : p^b-1 + 1 = p^b := by omega
  have h2 : number p b a % (p^b-1) + p^b*q = number p b a + q := by
    calc
      _ = number p b a % (p^b-1) + (p^b-1+1)*q := by rw [h1]
      _ = number p b a % (p^b-1) + (p^b-1)*q + q := by ring
      _ = _ := by simp only [q, Nat.mod_add_div]
  have h3 : 0 < p^b-1 := by
    have := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ b by omega)
    rw [pow_one] at this
    omega
  have hm := Nat.mod_lt (number p b a) h3
  have unique' := (Nat.div_mod_unique powPos).mpr ⟨h2, by omega⟩
  exact ⟨unique.1.symm.trans unique'.1, unique.2.symm.trans unique'.2⟩


theorem closed_quotient {p b : ℕ}
    (a z s : ℕ → ℕ)
    (h : ∀ i < b, a i + s i = z i + p * s (i+1))
    (hc : s b = s 0) (hz : number p b z < p^b-1) :
    number p b a / (p^b-1) = s 0 ∧ number p b a % (p^b-1) = number p b z := by
  have eq := telescope p a z s b h
  rw [hc] at eq
  have h1 : p^b - 1 + 1 = p^b := by omega
  have h2 : 0 < p^b-1 := by omega
  apply (Nat.div_mod_unique h2).mpr
  refine ⟨?_, hz⟩
  have hm := congrArg (fun t => t*s 0) h1
  nlinarith

theorem carries_unique {p b : ℕ} (hp : 1 < p)
    (a z s : ℕ → ℕ)
    (h : ∀ i < b, a i + s i = z i + p * s (i+1))
    (hc : s b = s 0) (hz : number p b z < p^b-1)
    (hd : ∀ i < b, z i < p) :
    ∀ i ≤ b, s i = carry p a (number p b a / (p^b-1)) i := by
  rw [(closed_quotient a z s h hc hz).1]
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [carry, ← ih (by omega)]
    exact ((Nat.div_mod_unique (show p>0 by omega)).mpr
      ⟨(h i hi).symm, hd i hi⟩).1.symm

/-- A periodic nonnegative sequence satisfying the local carry upper
bound cannot exceed D/(p-1). This avoids rounding the right-hand side. -/
theorem periodic_bound {p b D : ℕ} (hb : 0 < b)
    (u : ℕ → ℕ) (hu : u b = u 0)
    (hstep : ∀ i < b, p * u (i+1) ≤ D + u i) :
    ∀ j ≤ b, (p-1)*u j ≤ D := by
  have hne : (range b).Nonempty := ⟨0, mem_range.mpr hb⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range b) u hne
  have h0 : p*u m ≤ D + u m := by
    cases m with
    | zero =>
      have h1 : b-1 + 1 = b := by omega
      have h2 : b-1 < b := by omega
      have h := hstep (b-1) h2
      rw [h1, hu] at h
      exact le_trans h (Nat.add_le_add_left (hmax _ (mem_range.mpr h2)) _)
    | succ m =>
      have ht := mem_range.mp hm
      have he : m < b := by omega
      exact le_trans (hstep m he) (Nat.add_le_add_left (hmax _ (mem_range.mpr he)) _)
  intro j hj
  have hle : u j ≤ u m := by
    rcases eq_or_lt_of_le hj with h | h
    · rw [h, hu]
      exact hmax _ (mem_range.mpr hb)
    · exact hmax _ (mem_range.mpr h)
  have hd : (p-1)*u m ≤ D := by
    rw [Nat.sub_mul, one_mul]
    omega
  exact le_trans (Nat.mul_le_mul_left (p-1) hle) hd

theorem sum_bound {ι : Type*} [Fintype ι] {p b D : ℕ}
    (hb : 0 < b)
    (a z s : ℕ → ι → ℕ)
    (h : ∀ i < b, ∀ j, a i j + s i j = z i j + p * s (i+1) j)
    (hc : s b = s 0) (hD : ∀ i < b, ∑ j, a i j ≤ D) :
    ∀ i ≤ b, (p - 1) * (∑ j, s i j) ≤ D := by
  apply periodic_bound hb (fun i => ∑ j, s i j) (by rw [hc])
  intro i hi
  have hi' := hD i hi
  have hlocal : ∀ j, p * s (i+1) j ≤ a i j + s i j := by
    intro j
    rw [h i hi j]
    exact Nat.le_add_left _ _
  rw [mul_sum]
  apply le_trans (sum_le_sum (fun j _ => hlocal j))
  rw [sum_add_distrib]
  exact Nat.add_le_add_right hi' _

end FFCarry
