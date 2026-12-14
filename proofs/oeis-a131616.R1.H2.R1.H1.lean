import OMAReductions.R_oeis_a131616_R1_H2_R1
import Mathlib
/-! `3^100 ≡ 1 (mod 10^3)` and `3^500 ≡ 1 (mod 10^4)`; a `6` in the explicit tail is a digit of `3^k`. -/
lemma OMA.P89A131616.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.P89A131616.period (P M q r : ℕ) (h : 3 ^ P % M = 1) : 3 ^ (P * q + r) % M = 3 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a131616_R1_H2_R1.H1 := by
  intro k _ hr
  have ht : 3 ^ k % 1000 = 3 ^ (k % 100) % 1000 := by
    conv_lhs => rw [← Nat.div_add_mod k 100]
    exact OMA.P89A131616.period 100 1000 _ _ (by decide +kernel)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  generalize 3 ^ k = x at ht ⊢
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at ht <;> norm_num at ht <;> first
    | (have := OMA.P89A131616.digit 1 x (by norm_num; omega); rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, show x / 10 % 10 = 6 by omega] at this)
    | (have := OMA.P89A131616.digit 2 x (by norm_num; omega); rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, show x / 100 % 10 = 6 by omega] at this)
