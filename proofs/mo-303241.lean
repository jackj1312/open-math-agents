import OMAStatements.S_mo_303241
import Mathlib
open OMA.S_mo_303241 in
theorem OMA.solution : type_of% @OMA.S_mo_303241.main := by
  refine ⟨?_, ?_⟩
  · intro x u v hu hv
    simp only [alpha, Omega] at *
    linear_combination v 0 * hu - u 0 * hv
  · intro U hUo f hf hcond x hx
    set e : Fin 3 → V := fun i => Pi.single i 1
    have hCA : ∀ y ∈ U, ContDiffAt ℝ 2 f y := fun y hy => hf.contDiffAt (hUo.mem_nhds hy)
    have hDD : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ f) y := fun y hy =>
      ((hCA y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsym := fun y (hy : y ∈ U) => (hCA y hy).isSymmSndFDerivAt (by simp [minSmoothness])
    have hzero : ∀ (g : V → ℝ) (L : V →L[ℝ] ℝ) (y : V), y ∈ U → (∀ z ∈ U, g z = 0) →
        HasFDerivAt g L y → L = 0 := by
      intro g L y hy hz hL
      exact hL.unique ((hasFDerivAt_const (0:ℝ) y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUo.mem_nhds hy) hz))
    have hg : ∀ v : V, ∀ y ∈ U, HasFDerivAt (fun z => fderiv ℝ f z v)
        ((fderiv ℝ (fderiv ℝ f) y).flip v) y := by
      intro v y hy
      refine ((hDD y hy).hasFDerivAt.clm_apply (hasFDerivAt_const v y)).congr_fderiv ?_
      ext w
      simp
    have hA : ∀ y ∈ U, fderiv ℝ f y (e 1) = 0 := fun y hy => by
      simpa [omega, e] using hcond y hy (e 1) (by simp [alpha, e])
    have hB : ∀ y ∈ U, fderiv ℝ f y (e 0) + y 1 * fderiv ℝ f y (e 2) + y 2 * f y = 0 :=
      fun y hy => by
        have := hcond y hy (e 0 + y 1 • e 2) (by simp [alpha, e])
        simp only [omega, map_add, map_smul, smul_eq_mul] at this
        simpa [e] using this
    have hA2 : ∀ y ∈ U, ∀ w, fderiv ℝ (fderiv ℝ f) y w (e 1) = 0 := by
      intro y hy w
      simpa using congrArg (fun L => L w) (hzero _ _ y hy hA (hg (e 1) y hy))
    have hC : ∀ y ∈ U, ∀ w : V, fderiv ℝ (fderiv ℝ f) y w (e 0) +
        (y 1 * fderiv ℝ (fderiv ℝ f) y w (e 2) + fderiv ℝ f y (e 2) * w 1) +
        (y 2 * fderiv ℝ f y w + f y * w 2) = 0 := by
      intro y hy w
      have hL := ((hg (e 0) y hy).add ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) y).mul
        (hg (e 2) y hy))).add ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) y).mul
        ((hCA y hy).differentiableAt (by norm_num)).hasFDerivAt)
      simpa [smul_eq_mul] using congrArg (fun L => L w) (hzero _ _ y hy hB hL)
    have hE2 : ∀ y ∈ U, fderiv ℝ f y (e 2) = 0 := by
      intro y hy
      have h1 := hC y hy (e 1)
      rw [hsym y hy (e 1) (e 0), hA2 y hy, hsym y hy (e 1) (e 2), hA2 y hy, hA y hy] at h1
      simp [e] at h1
      linarith
    have hE22 : ∀ y ∈ U, ∀ w, fderiv ℝ (fderiv ℝ f) y w (e 2) = 0 := by
      intro y hy w
      simpa using congrArg (fun L => L w) (hzero _ _ y hy hE2 (hg (e 2) y hy))
    have h2 := hC x hx (e 2)
    rw [hsym x hx (e 2) (e 0), hE22 x hx, hE22 x hx, hE2 x hx] at h2
    simp [e] at h2
    linarith
