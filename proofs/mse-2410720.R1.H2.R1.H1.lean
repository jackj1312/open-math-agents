import OMAReductions.R_mse_2410720_R1_H2_R1

namespace OMA.Sol_mse_2410720_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2001 : ∀ m : ℕ, 2001 ≤ m → m ≤ 2150 → 
    ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime := by
  intro m h1 h2 
  interval_cases m <;> first
    | (refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨26, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨51, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨71, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨67, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num <;> done)
    | (refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num <;> done)

end OMA.Sol_mse_2410720_R1_H2_R1_H1

open OMA.Sol_mse_2410720_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_2410720_R1_H2_R1.H1 := by
  intro m h1 h2 
  exact C2001 m (by omega) h2 
