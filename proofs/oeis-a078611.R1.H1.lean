import OMAReductions.R_oeis_a078611_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p hp h3 h500
  interval_cases p <;> first
    | (refine absurd hp (?_) <;> norm_num <;> done)
    | (refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done)
