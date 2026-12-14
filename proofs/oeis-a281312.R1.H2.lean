import OMAReductions.R_oeis_a281312_R1
import Mathlib

-- Step oeis-a281312.R1.H2: hypothesis H2 of reduction oeis-a281312.R1
-- Credit: @ehsanmok

/-! The Mersenne primes with exponent at most 127: Lucas-Lehmer (Mathlib norm_num extension) for the
primes, an explicit small divisor for every other exponent. -/

theorem OMA.solution : OMA.R_oeis_a281312_R1.H2 := by
  intro p hp
  interval_cases p <;> first
    | (refine iff_of_true (lucas_lehmer_sufficiency _ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 13367) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 6361) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 179951) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 193707721) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 228479) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 11447) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7432339208719) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 2550183799) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 745988807) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | (refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3391) ?_ ?_ ?_) ?_ <;> first | (norm_num; done) | decide)
    | norm_num
