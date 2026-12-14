import OMAStatements.S_mo_77549
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_77549.main := by
  rintro n A B hA - ⟨h1, h2, h3, h4⟩ e
  have hT := hA.1
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hT
  have hBAA : B * A * A = A := by
    calc B * A * A = (B * A)ᵀ * A := by rw [h4]
      _ = (A * B * A)ᵀ := by simp only [transpose_mul, hT, mul_assoc]
      _ = A := by rw [h1, hT]
  have hAAB : A * A * B = A := by
    calc A * A * B = A * (A * B)ᵀ := by rw [h3, mul_assoc]
      _ = (A * B * A)ᵀ := by simp only [transpose_mul, hT, mul_assoc]
      _ = A := by rw [h1, hT]
  have hB' : B = B * Bᵀ * A := by
    calc B = B * A * B := h2.symm
      _ = B * (A * B)ᵀ := by rw [h3, mul_assoc]
      _ = B * Bᵀ * A := by rw [transpose_mul, hT, mul_assoc]
  have hBBA : B * B * A = B := by
    calc B * B * A = (B * Bᵀ * A) * B * A := by rw [← hB']
      _ = B * Bᵀ * (A * B * A) := by simp only [mul_assoc]
      _ = B := by rw [h1, ← hB']
  have hA5 : A * A * A * B * B = A := by
    rw [show A * A * A * B * B = A * (A * A * B) * B by simp only [mul_assoc], hAAB, hAAB]
  have key (z) (hz : (A * A * A) *ᵥ z = A *ᵥ e) : A *ᵥ z = B *ᵥ e := by
    calc A *ᵥ z = (B * A * A) *ᵥ z := by rw [hBAA]
      _ = B *ᵥ ((A * A) *ᵥ z) := by rw [mul_assoc, ← mulVec_mulVec]
      _ = B *ᵥ (B *ᵥ ((A * A * A) *ᵥ z)) := by
        congr 1
        rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, hBAA]
      _ = (B * B * A) *ᵥ e := by rw [hz, mulVec_mulVec, mulVec_mulVec]
      _ = B *ᵥ e := by rw [hBBA]
  have hz : (A * A * A) *ᵥ (B *ᵥ (B *ᵥ e)) = A *ᵥ e := by
    rw [mulVec_mulVec, mulVec_mulVec, hA5]
  constructor
  · intro hs
    refine ⟨B *ᵥ (B *ᵥ e), ?_, ?_⟩
    · rwa [hT]
    · rwa [hT, key _ hz]
  · rintro ⟨z, hz', hs⟩
    rw [hT] at hz' hs
    rwa [key z hz'] at hs
