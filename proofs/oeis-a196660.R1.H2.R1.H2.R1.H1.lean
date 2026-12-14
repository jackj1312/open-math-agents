import OMAReductions.R_oeis_a196660_R1_H2_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a196660.R1.H2.R1.H2.R1.H1: an explicit 0 < k < n with k n + (n - 1) prime for
-- each 3000 < n ≤ 3500 (norm_num).

theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a196660_R1_H2_R1_H2_R1.H1
  intro n h0 h1 h2 h3
  interval_cases n <;> first
    | (refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num <;> done)
