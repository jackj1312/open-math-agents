import OMAReductions.R_oeis_a398132_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

theorem OMA.solution : OMA.R_oeis_a398132_R1.H1 := by
  intro n h400 hn h3
  have key : ∀ p : ℕ, p.Prime → (2 * n - p).Prime → p < n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n :=
    fun p a b c => ⟨p, _, a, b, c, by omega, by omega⟩
  interval_cases n <;> first
    | (refine absurd hn ?_; norm_num; done)
    | (refine key 3 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 5 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 7 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 19 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 13 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 17 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 29 ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine key 11 ?_ ?_ ?_ <;> norm_num <;> done)
