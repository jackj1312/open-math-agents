import OMAStatements.S_mo_374265
import Mathlib

open Complex Set
open OMA.S_mo_374265

theorem OMA.solution : type_of% @OMA.S_mo_374265.main := by
  have hF : Differentiable ℂ F := by
    change Differentiable ℂ (fun z : ℂ => z ^ 2)
    exact differentiable_id.pow 2
  have hS : S = {z : ℂ | z.re = 0 ∧ |z.im| < 1} := by
    ext z
    change (z.re = 0 ∧ (1 + z ^ 2).re > 0) ↔
      (z.re = 0 ∧ |z.im| < 1)
    refine and_congr_right fun hre => ?_
    have hc : (1 + z ^ 2).re = 1 - z.im ^ 2 := by simp [pow_two, hre, sub_eq_add_neg]
    rw [hc, abs_lt]
    constructor
    · intro h; constructor <;> nlinarith [sq_nonneg (z.im + 1), sq_nonneg (z.im - 1)]
    · rintro ⟨h1, h2⟩; nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h1)]
  let e : ℝ → ℂ := fun y => (y : ℂ) * I
  have he : Continuous e := Complex.continuous_ofReal.mul continuous_const
  have himage_open : e '' Ioo (-1 : ℝ) 1 = S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hS]
      constructor
      · simp [e]
      · simpa [e, abs_lt] using hy
    · intro hz
      rw [hS] at hz
      refine ⟨z.im, ?_, ?_⟩
      · simpa [abs_lt] using hz.2
      · apply Complex.ext
        · simp [e, hz.1]
        · simp [e]
  have hTclosed : IsClosed {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} :=
    (isClosed_eq continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
  have hST : S ⊆ {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := fun z hz => by
    rw [hS] at hz
    exact ⟨hz.1, hz.2.le⟩
  have himage_closed :
      e '' Icc (-1 : ℝ) 1 = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor
      · simp [e]
      · simpa [e, abs_le] using hy
    · intro hz
      refine ⟨z.im, ?_, ?_⟩
      · simpa [abs_le] using hz.2
      · apply Complex.ext
        · simp [e, hz.1]
        · simp [e]
  have hclosure : closure S = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
    refine (closure_minimal hST hTclosed).antisymm fun z hz => ?_
    · have hm : e z.im ∈ closure (e '' Ioo (-1 : ℝ) 1) :=
        image_closure_subset_closure_image he ⟨z.im, by
          rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
          simpa [abs_le] using hz.2, rfl⟩
      rw [himage_open] at hm
      have heq : e z.im = z := by
        apply Complex.ext
        · simp [e, hz.1]
        · simp [e]
      rwa [heq] at hm
  have huzero : u 0 = 0 := by
    norm_num [u, F]
  have hmax : ∀ z ∈ closure S, u z ≤ u 0 := by
    intro z hz
    rw [hclosure] at hz
    rw [show u z = -z.im ^ 2 by simp [u, F, pow_two, hz.1], huzero]
    exact neg_nonpos.mpr (sq_nonneg _)
  exact ⟨isOpen_univ, hF, hS, hclosure, by
    rw [hclosure, ← himage_closed]
    exact isCompact_Icc.image he, subset_univ _, by rw [hS]; norm_num, huzero, hmax,
    ⟨0, 1 / 2⟩, by rw [hS]; norm_num, by norm_num [u, F, pow_two]⟩
