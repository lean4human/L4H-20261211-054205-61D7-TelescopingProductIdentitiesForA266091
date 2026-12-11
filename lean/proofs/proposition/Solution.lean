import Mathlib
import Target

/-!
Both double products telescope in the inner index. For j ≥ 1,
  ∏_{i=1}^{m} (i+j)/(i+j-1) = (m+j)/j, which is 2 at m = j, and
  ∏_{i=1}^{m} (i+2j)/(i+j-1) = (m+2j)! (j-1)! / ((2j)! (m+j-1)!),
which at m = j is (3j)! (j-1)! / ((2j)! (2j-1)!). The last identity follows by induction on n,
since passing from n to n+1 multiplies the right side by (3n+3)! n! / ((2n+1)! (2n+2)!).
-/

open Finset

theorem a266091_tele1 (j : ℕ) (hj : 1 ≤ j) (m : ℕ) :
    ∏ i ∈ Icc 1 m, (((i : ℚ) + j) / ((i : ℚ) + j - 1)) = ((m : ℚ) + j) / j := by
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  induction m with
  | zero => simp [hj']
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have e : ((m + 1 : ℕ) : ℚ) + j - 1 = ((m + j : ℕ) : ℚ) := by push_cast; ring
    rw [e]
    have hmj : ((m + j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show m + j ≠ 0 by omega)
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hj' hmj) hj']
    push_cast
    ring

theorem a266091_part1 (n : ℕ) :
    (∏ j ∈ Icc 1 n, ∏ i ∈ Icc 1 j, (((i : ℚ) + j) / ((i : ℚ) + j - 1))) = (2 : ℚ) ^ n := by
  have h : ∀ j ∈ Icc 1 n, ∏ i ∈ Icc 1 j, (((i : ℚ) + j) / ((i : ℚ) + j - 1)) = 2 := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [a266091_tele1 j hj1 j]
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    rw [div_eq_iff hj']
    ring
  rw [prod_congr rfl h, prod_const, Nat.card_Icc]
  simp

theorem a266091_tele2 (t m : ℕ) :
    ∏ i ∈ Icc 1 m, (((i : ℚ) + 2 * ((t + 1 : ℕ) : ℚ)) / ((i : ℚ) + ((t + 1 : ℕ) : ℚ) - 1)) =
      ((Nat.factorial (m + 2 * t + 2) : ℚ) * (Nat.factorial t : ℚ)) /
        ((Nat.factorial (2 * t + 2) : ℚ) * (Nat.factorial (m + t) : ℚ)) := by
  induction m with
  | zero =>
    have h1 : (Nat.factorial (2 * t + 2) : ℚ) ≠ 0 := by positivity
    have h2 : (Nat.factorial t : ℚ) ≠ 0 := by positivity
    simp only [zero_add, Finset.Icc_self, Nat.one_ne_zero]
    rw [Finset.Icc_eq_empty (by omega), prod_empty, div_self (mul_ne_zero h1 h2)]
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have e : ((m + 1 : ℕ) : ℚ) + ((t + 1 : ℕ) : ℚ) - 1 = ((m + t + 1 : ℕ) : ℚ) := by
      push_cast; ring
    rw [e, show m + 1 + 2 * t + 2 = (m + 2 * t + 2) + 1 by ring, Nat.factorial_succ (m + 2 * t + 2),
      show m + 1 + t = (m + t) + 1 by ring, Nat.factorial_succ (m + t)]
    have h1 : ((m + t + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : (Nat.factorial (m + t) : ℚ) ≠ 0 := by positivity
    have h3 : (Nat.factorial (2 * t + 2) : ℚ) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero h3 h2) h1)
      (mul_ne_zero h3 (by push_cast; positivity))]
    push_cast
    ring

theorem a266091_part2 (n : ℕ) :
    (∏ j ∈ Icc 1 n, ∏ i ∈ Icc 1 j, (((i : ℚ) + 2 * j) / ((i : ℚ) + j - 1)))
      = ∏ j ∈ Icc 1 n,
          ((Nat.factorial (3 * j) : ℚ) * (Nat.factorial (j - 1) : ℚ)
            / ((Nat.factorial (2 * j) : ℚ) * (Nat.factorial (2 * j - 1) : ℚ))) := by
  apply prod_congr rfl
  intro j hj
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by have := (mem_Icc.mp hj).1; omega⟩
  rw [a266091_tele2 t (t + 1), show 3 * (t + 1) = t + 1 + 2 * t + 2 by ring,
    show t + 1 - 1 = t by omega, show 2 * (t + 1) = 2 * t + 2 by ring,
    show 2 * t + 2 - 1 = t + 1 + t by omega]

theorem a266091_Q (n : ℕ) :
    (∏ k ∈ range (n + 1 + 1), (Nat.factorial (n + 1 + k) : ℚ)) * (Nat.factorial n : ℚ) =
      (∏ k ∈ range (n + 1), (Nat.factorial (n + k) : ℚ)) *
        ((Nat.factorial (2 * n + 1) : ℚ) * (Nat.factorial (2 * n + 2) : ℚ)) := by
  have e1 : ∏ k ∈ range (n + 1 + 1), (Nat.factorial (n + 1 + k) : ℚ) =
      (∏ k ∈ range n, (Nat.factorial (n + 1 + k) : ℚ)) * (Nat.factorial (n + 1 + n) : ℚ) *
        (Nat.factorial (n + 1 + (n + 1)) : ℚ) := by
    rw [prod_range_succ, prod_range_succ]
  have e2 : ∏ k ∈ range (n + 1), (Nat.factorial (n + k) : ℚ) =
      (∏ k ∈ range n, (Nat.factorial (n + (k + 1)) : ℚ)) * (Nat.factorial (n + 0) : ℚ) :=
    prod_range_succ' _ _
  have hA : ∏ k ∈ range n, (Nat.factorial (n + 1 + k) : ℚ) =
      ∏ k ∈ range n, (Nat.factorial (n + (k + 1)) : ℚ) := by
    apply prod_congr rfl
    intro k _
    rw [show n + 1 + k = n + (k + 1) by ring]
  rw [e1, e2, hA, add_zero, show n + 1 + n = 2 * n + 1 by ring,
    show n + 1 + (n + 1) = 2 * n + 2 by ring]
  ring

theorem a266091_part3 (n : ℕ) :
    (∏ j ∈ Icc 1 n,
          ((Nat.factorial (3 * j) : ℚ) * (Nat.factorial (j - 1) : ℚ)
            / ((Nat.factorial (2 * j) : ℚ) * (Nat.factorial (2 * j - 1) : ℚ))))
      = ∏ k ∈ range (n + 1),
          ((Nat.factorial (3 * k) : ℚ) / (Nat.factorial (n + k) : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hN : ∏ k ∈ range (n + 1 + 1), (Nat.factorial (3 * k) : ℚ) =
        (∏ k ∈ range (n + 1), (Nat.factorial (3 * k) : ℚ)) * (Nat.factorial (3 * (n + 1)) : ℚ) :=
      prod_range_succ _ _
    rw [prod_Icc_succ_top (by omega), ih, prod_div_distrib, prod_div_distrib, hN,
      show n + 1 - 1 = n by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show 2 * (n + 1) = 2 * n + 2 by ring]
    have hQ := a266091_Q n
    have hQ0 : (∏ k ∈ range (n + 1), (Nat.factorial (n + k) : ℚ)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun k _ => by positivity)
    have hQ1 : (∏ k ∈ range (n + 1 + 1), (Nat.factorial (n + 1 + k) : ℚ)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun k _ => by positivity)
    have hF : ((Nat.factorial (2 * n + 2) : ℚ) * (Nat.factorial (2 * n + 1) : ℚ)) ≠ 0 := by
      positivity
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hQ0 hF) hQ1]
    linear_combination ((∏ k ∈ range (n + 1), (Nat.factorial (3 * k) : ℚ)) *
      (Nat.factorial (3 * (n + 1)) : ℚ)) * hQ

theorem wishpool_solution : wishpool_target_prop :=
  fun n => ⟨a266091_part1 n, a266091_part2 n, a266091_part3 n⟩
