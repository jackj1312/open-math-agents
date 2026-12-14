import OMAStatements.S_mo_379949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379949.main := by
  intro m n r _ _ _ _ _ _ B C hB hC
  let Bp : Matrix r m ℂ :=
    (Matrix.conjTranspose B * B)⁻¹ * Matrix.conjTranspose B
  let Cp : Matrix n r ℂ :=
    Matrix.conjTranspose C * (C * Matrix.conjTranspose C)⁻¹
  have hBp : Bp * B = 1 := by
    dsimp [Bp]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB]
  have hCp : C * Cp = 1 := by
    dsimp [Cp]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC]
  have hMinvH : Matrix.conjTranspose ((Matrix.conjTranspose B * B)⁻¹) =
      (Matrix.conjTranspose B * B)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hNinvH : Matrix.conjTranspose ((C * Matrix.conjTranspose C)⁻¹) =
      (C * Matrix.conjTranspose C)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hAX : (B * C) * (Cp * Bp) = B * Bp := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hCp, Matrix.one_mul]
  have hXA : (Cp * Bp) * (B * C) = Cp * C := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Bp, hBp, Matrix.one_mul]
  have hBpH : Matrix.conjTranspose (B * Bp) = B * Bp := by
    dsimp [Bp]
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.conjTranspose_mul, hMinvH, Matrix.mul_assoc]
  have hCpH : Matrix.conjTranspose (Cp * C) = Cp * C := by
    dsimp [Cp]
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.conjTranspose_mul, hNinvH, Matrix.mul_assoc]
  have hdecomp :
      Matrix.conjTranspose C * (C * Matrix.conjTranspose C)⁻¹ *
        (Matrix.conjTranspose B * B)⁻¹ * Matrix.conjTranspose B = Cp * Bp := by
    simp only [Cp, Bp, Matrix.mul_assoc]
  unfold OMA.S_mo_379949.IsMoorePenrose
  rw [hdecomp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAX, Matrix.mul_assoc, ← Matrix.mul_assoc Bp, hBp, Matrix.one_mul]
  · rw [hXA, Matrix.mul_assoc, ← Matrix.mul_assoc C, hCp, Matrix.one_mul]
  · rwa [hAX]
  · rwa [hXA]
