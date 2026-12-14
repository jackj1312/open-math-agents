import OMAReductions.R_oeis_a190274_R1
import Mathlib.Tactic.NormNum.Prime

theorem OMA.solution : OMA.R_oeis_a190274_R1.H1 := by
  intro p h400 hp hgt
  have key : ∀ p1 : ℕ, p1.Prime → (p * p1 - p1 - 1).Prime → p1 < p * p1 - p1 - 1 →
      ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 = p1 + p2 + 1 :=
    fun p1 a b c => ⟨p1, _, a, b, c, by omega⟩
  interval_cases p <;> first
    | (refine absurd hp ?_; norm_num; done)
    | (refine key 2 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 3 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 5 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 11 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 23 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 7 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 19 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 13 ?_ ?_ ?_ <;> norm_num <;> done)
