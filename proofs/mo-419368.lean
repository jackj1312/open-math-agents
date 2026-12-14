import OMAStatements.S_mo_419368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419368.main := by
  classical
  intro d
  let e : Finset (Fin d) ≃ Fin (Fintype.card (Finset (Fin d))) :=
    Fintype.equivFin (Finset (Fin d))
  let c : Finset (Fin d) → ℝ := fun A => ((e A : ℕ) : ℝ)
  let g : Finset (Fin d) → (Fin d → ℝ) := fun A x =>
    (if x ∈ A then (1 : ℝ) else (-1 : ℝ)) * (1 + c A)
  let Fd : Set (Fin d → ℝ) := Set.range g
  have c_nonneg (A : Finset (Fin d)) : 0 ≤ c A := Nat.cast_nonneg _
  have c_inj : Function.Injective c := fun A B h =>
    e.injective (Fin.ext (Nat.cast_injective h))
  have gpos (A : Finset (Fin d)) (x) (h : x ∈ A) : (1 : ℝ) ≤ g A x := by
    dsimp [g]
    simp [h]
    linarith [c_nonneg A]
  have gneg (A : Finset (Fin d)) (x) (h : x ∉ A) : g A x ≤ (-1 : ℝ) := by
    dsimp [g]
    simp [h]
    linarith [c_nonneg A]
  have g_inj : ∀ (x : Fin d) (A B : Finset (Fin d)), g A x = g B x → A = B := by
    intro x A B h
    have hmem : x ∈ A ↔ x ∈ B := by
      constructor <;> intro h1 <;> by_contra h2
      · linarith [gpos A x h1, gneg B x h2]
      · linarith [gpos B x h1, gneg A x h2]
    refine c_inj ?_
    dsimp [g] at h
    by_cases hxA : x ∈ A
    · simp [hxA, hmem.mp hxA] at h
      linarith
    · simp [hxA, mt hmem.mpr hxA] at h
      linarith
  have shatter : OMA.S_mo_419368.ShattersAt Fd Finset.univ (1 : ℝ) := by
    intro A _
    refine ⟨g A, ⟨A, rfl⟩, fun x _ => ?_⟩
    constructor <;> intro hxA <;> dsimp [g] <;> simp [hxA] <;> linarith [c_nonneg A]
  let L : (Fin d × ℝ) → (Fin d → ℝ) := fun p =>
    if h : ∃ A : Finset (Fin d), g A p.1 = p.2
    then g (Classical.choose h) else g ∅
  have hLearn : ∀ f ∈ Fd, ∀ x : Fin d, L (x, f x) = f := by
    intro f hf x
    obtain ⟨A, rfl⟩ := hf
    have hE : ∃ B : Finset (Fin d), g B x = g A x := ⟨A, rfl⟩
    have hL : L (x, g A x) = g (Classical.choose hE) := by
      dsimp [L]
      rw [dif_pos hE]
    rw [hL, g_inj x _ A (Classical.choose_spec hE)]
  exact ⟨Fd, L, shatter, hLearn⟩
