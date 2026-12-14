import OMAStatements.S_mo_363689
import Mathlib

open OMA.S_mo_363689 WeierstrassCurve.Affine in
theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  have ht : W.toAffine.Nonsingular (3 / 4 : ℚ) (-3 / 8) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  have h1 : W.toAffine.Nonsingular (1 : ℚ) (1) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  have h2 : W.toAffine.Nonsingular (1 : ℚ) (-2) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  have h3 : W.toAffine.Nonsingular (35 : ℚ) (188) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  have h4 : W.toAffine.Nonsingular (35 : ℚ) (-223) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  refine ⟨?_, ht, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, W]
  · exact Point.add_self_of_Y_eq (by norm_num [negY, W])
  all_goals
    rw [Point.add_of_X_ne (by norm_num), Point.some.injEq, slope_of_X_ne (by norm_num)]
    norm_num [addX, addY, negAddY, negY, W]
