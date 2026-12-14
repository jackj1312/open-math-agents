import OMAStatements.S_mo_485632
import Mathlib

open OMA.S_mo_485632

theorem OMA.solution : type_of% @OMA.S_mo_485632.main := by
  intro a b c hsum hab
  have hb : b = c ^ 3 - a := by linear_combination hsum
  have hD : (E a c).Δ = 27 * a ^ 3 * b := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, E]
    rw [hb]; ring
  have hc : (E a c).c₄ = 9 * c * (a + 9 * b) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, E]
    rw [hb]; ring
  refine ⟨hD, hc, ?_, ?_⟩
  · intro ha hb0
    rw [hD, hc]
    push_cast
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    field_simp
    ring
  · intro p hp hp3 ⟨h1, h2⟩
    rw [hD] at h1
    rw [hc] at h2
    have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h3 : ¬ (p : ℤ) ∣ 3 := fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast h))
    have h27 : ¬ (p : ℤ) ∣ 27 := fun h =>
      h3 (pp.dvd_of_dvd_pow (n := 3) (by norm_num at h ⊢; exact h))
    have h9 : ¬ (p : ℤ) ∣ 9 := fun h =>
      h3 (pp.dvd_of_dvd_pow (n := 2) (by norm_num at h ⊢; exact h))
    have hnot : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
      rintro ⟨ha, hb⟩
      exact pp.not_unit (hab.isUnit_of_dvd' ha hb)
    have hab' : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b :=
      (pp.dvd_or_dvd h1).imp (fun h => pp.dvd_of_dvd_pow ((pp.dvd_or_dvd h).resolve_left h27)) id
    have hc' : (p : ℤ) ∣ c ∨ (p : ℤ) ∣ a + 9 * b :=
      (pp.dvd_or_dvd h2).imp (fun h => (pp.dvd_or_dvd h).resolve_left h9) id
    rcases hab' with ha | hb'
    · rcases hc' with hc'' | hc''
      · have : (p : ℤ) ∣ b := by
          rw [hb]; exact dvd_sub (dvd_pow hc'' (by norm_num)) ha
        exact hnot ⟨ha, this⟩
      · have h9b : (p : ℤ) ∣ 9 * b := by
          simpa using dvd_sub hc'' ha
        rcases pp.dvd_or_dvd h9b with h | h
        · exact h9 h
        · exact hnot ⟨ha, h⟩
    · rcases hc' with hc'' | hc''
      · have : (p : ℤ) ∣ a := by
          have : a = c ^ 3 - b := by linear_combination hsum
          rw [this]; exact dvd_sub (dvd_pow hc'' (by norm_num)) hb'
        exact hnot ⟨this, hb'⟩
      · have : (p : ℤ) ∣ a := by
          simpa using dvd_sub hc'' (dvd_mul_of_dvd_right hb' 9)
        exact hnot ⟨this, hb'⟩
