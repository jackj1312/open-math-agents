import OMAStatements.S_mo_403921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403921.main := by
  intro p hp
  have hunit : ∀ k : ℤ, IsUnit ((k : ℤ_[p])) ↔ ¬ (p : ℤ) ∣ k := by
    intro k
    rw [PadicInt.isUnit_iff, ← PadicInt.norm_int_lt_one_iff_dvd]
    exact ⟨fun h => by rw [h]; exact lt_irrefl 1,
      fun h => le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h)⟩
  have hcast : ∀ u : ℤ, ((u : ℤ_[p]) ^ 4 - 1) = ((u ^ 4 - 1 : ℤ) : ℤ_[p]) := by
    intro u
    push_cast <;> ring
  have gen : ∀ (q : ℕ), (∀ w : ZMod q, w ≠ 0 → w ^ 4 - 1 = 0) →
      ∀ u : ℤ, ¬ (q : ℤ) ∣ u → (q : ℤ) ∣ u ^ 4 - 1 := by
    intro q key u hu
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    exact key _ fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u q).mp h)
  constructor
  · rintro ⟨u, hu1, hu2⟩
    rw [hcast, hunit] at hu2
    rw [hunit] at hu1
    by_contra hlt
    have hp2 := hp.out.two_le
    have h4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp.out (by norm_num)
    have h6 : p ≠ 6 := by
      rintro rfl
      exact absurd hp.out (by norm_num)
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact hu2 (gen _ (by decide) u hu1)
  · intro h7
    refine ⟨2, ?_, ?_⟩
    · rw [hunit]
      intro hd
      have hle := Int.le_of_dvd (by norm_num) hd
      omega
    · rw [hcast, hunit]
      intro hd
      have hd' : p ∣ 3 * 5 := by
        have h15 : ((2:ℤ) ^ 4 - 1) = ((3 * 5 : ℕ) : ℤ) := by norm_num
        rw [h15] at hd
        exact Int.natCast_dvd_natCast.mp hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd' with h | h <;>
        have hle := Nat.le_of_dvd (by norm_num) h <;> omega
