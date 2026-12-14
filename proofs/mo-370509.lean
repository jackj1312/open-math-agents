import OMAStatements.S_mo_370509

open OMA.S_mo_370509

namespace OMA.P_mo_370509

def k : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | n + 5 => n + 8

noncomputable def a (n : ℕ) : ℝ := (k n : ℝ) * Real.pi

lemma k_strictMono : ∀ m n : ℕ, 1 ≤ m → m < n → k m < k n := by
  intro m n hm hmn
  rcases m with _ | _ | _ | _ | _ | m <;> rcases n with _ | _ | _ | _ | _ | n <;> simp [k] at * <;> omega

lemma k_pos : ∀ n : ℕ, 1 ≤ n → 0 < k n := by
  intro n hn
  rcases n with _ | _ | _ | _ | _ | n <;> simp [k] at *

lemma a_strictMono : ∀ m n : ℕ, 1 ≤ m → m < n → a m < a n := by
  intro m n hm hmn
  unfold a
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (k_strictMono m n hm hmn)) Real.pi_pos

lemma a_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  intro n hn
  unfold a
  exact mul_pos (Nat.cast_pos.mpr (k_pos n hn)) Real.pi_pos

lemma icc_one_four : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide

lemma cos4 : Real.cos ((4 : ℝ) * Real.pi) = 1 := by
  rw [show (4 : ℝ) * Real.pi = (4 : ℤ) * Real.pi by norm_num, Real.cos_int_mul_pi]
  norm_num

lemma cos5 : Real.cos ((5 : ℝ) * Real.pi) = -1 := by
  rw [show (5 : ℝ) * Real.pi = (5 : ℤ) * Real.pi by norm_num, Real.cos_int_mul_pi]
  norm_num

lemma cos7 : Real.cos ((7 : ℝ) * Real.pi) = -1 := by
  rw [show (7 : ℝ) * Real.pi = (7 : ℤ) * Real.pi by norm_num, Real.cos_int_mul_pi]
  norm_num

lemma sin4 : Real.sin ((4 : ℝ) * Real.pi) = 0 := by
  rw [show (4 : ℝ) * Real.pi = (4 : ℤ) * Real.pi by norm_num]
  exact Real.sin_int_mul_pi 4

lemma sin5 : Real.sin ((5 : ℝ) * Real.pi) = 0 := by
  rw [show (5 : ℝ) * Real.pi = (5 : ℤ) * Real.pi by norm_num]
  exact Real.sin_int_mul_pi 5

lemma sin7 : Real.sin ((7 : ℝ) * Real.pi) = 0 := by
  rw [show (7 : ℝ) * Real.pi = (7 : ℤ) * Real.pi by norm_num]
  exact Real.sin_int_mul_pi 7

lemma c1_eq : C1 4 0 a = 0 := by
  unfold C1
  rw [icc_one_four]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    a, k, Real.rpow_zero, div_one]
  norm_num [Real.cos_two_pi, cos4, cos5, cos7]

lemma s1_eq : S1 4 0 a = 0 := by
  unfold S1
  rw [icc_one_four]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    a, k, Real.rpow_zero, div_one]
  simp [Real.sin_two_pi, sin4, sin5, sin7]

lemma c2_eq : C2 4 0 a = 0 := by
  unfold C2
  rw [icc_one_four]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    a, k, Real.rpow_zero, div_one]
  norm_num [Real.cos_two_pi, cos4, cos5, cos7]
  ring

lemma s2_eq : S2 4 0 a = 0 := by
  unfold S2
  rw [icc_one_four]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    a, k, Real.rpow_zero, div_one]
  simp [Real.sin_two_pi, sin4, sin5, sin7]

end OMA.P_mo_370509

open OMA.P_mo_370509 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370509.main) := by
  intro h
  exact h 4 0 a (by omega) a_strictMono a_pos c1_eq s1_eq ⟨c2_eq, s2_eq⟩
