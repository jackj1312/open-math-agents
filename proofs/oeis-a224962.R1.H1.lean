import OMAReductions.R_oeis_a224962_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a224962_R1.H1 := by
  intro p hp h1 h2
  interval_cases p <;> first
    | (refine absurd hp (?_) <;> norm_num <;> done)
    | (refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num <;> done)
