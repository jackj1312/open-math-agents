import OMAStatements.S_mo_402900
import Mathlib

namespace OMA.S_mo_402900

theorem solution_aux : type_of% @OMA.S_mo_402900.main := by
  intro m hm hp
  have hndvd : ∀ s ∈ offsets, ∀ p : ℕ, p ≤ 7 → 2 ≤ p → (m + s) % p ≠ 0 := by
    intro s hs p hp7 hp2 hmod
    have hprime : Nat.Prime (m + s) := hp s hs
    have hdvd : p ∣ m + s := Nat.dvd_of_mod_eq_zero hmod
    have hspos : 1 ≤ s := by
      simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hprime.eq_one_or_self_of_dvd p hdvd with hp1 | hpeq <;> omega
  have h1 := hndvd 1 (by decide)
  have h31 := hndvd 31 (by decide)
  have h33 := hndvd 33 (by decide)
  have h39 := hndvd 39 (by decide)
  have h63 := hndvd 63 (by decide)
  have h91 := hndvd 91 (by decide)
  have h159 := hndvd 159 (by decide)
  have h169 := hndvd 169 (by decide)
  have h219 := hndvd 219 (by decide)
  have h235 := hndvd 235 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h1 2 (by decide) (by decide)
    omega
  · have := h1 3 (by decide) (by decide)
    have := h33 3 (by decide) (by decide)
    omega
  · have := h1 5 (by decide) (by decide)
    have := h33 5 (by decide) (by decide)
    have := h39 5 (by decide) (by decide)
    have := h235 5 (by decide) (by decide)
    omega
  · have := h1 7 (by decide) (by decide)
    have := h31 7 (by decide) (by decide)
    have := h33 7 (by decide) (by decide)
    have := h39 7 (by decide) (by decide)
    have := h63 7 (by decide) (by decide)
    have := h159 7 (by decide) (by decide)
    have := h169 7 (by decide) (by decide)
    have := h219 7 (by decide) (by decide)
    have := h235 7 (by decide) (by decide)
    omega

end OMA.S_mo_402900

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := OMA.S_mo_402900.solution_aux
