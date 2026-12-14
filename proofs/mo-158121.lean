import OMAStatements.S_mo_158121

open OMA.S_mo_158121
open scoped BigOperators NNReal

private def V (m : ℕ) : Matrix (Fin m) (Fin 3) ℝ≥0 :=
  fun i j => ![1,(i.val : ℝ≥0),(i.val : ℝ≥0)^2] j

private theorem ind (m : ℕ) : IndependentRows (V m) := by
  classical
  intro i a w ha hwi he
  let x : ℝ := i.val
  let t (k : Fin m) : ℝ := k.val
  let b (k : Fin m) : ℝ := w k
  let A : ℝ := a
  have h0 : A = ∑ k, b k := by
    have e := congrArg NNReal.toReal (he 0)
    push_cast at e
    simpa [V,A,b] using e
  have h1 : A * x = ∑ k, b k * t k := by
    have e := congrArg NNReal.toReal (he 1)
    push_cast at e
    simpa [V,A,b,x,t] using e
  have h2 : A * x^2 = ∑ k, b k * t k^2 := by
    have e := congrArg NNReal.toReal (he 2)
    push_cast at e
    simpa [V,A,b,x,t] using e
  have hz : (∑ k, b k * (t k - x)^2) = 0 := by
    calc
      _ = ∑ k, (b k * t k^2 - (2*x) * (b k * t k) + x^2 * b k) :=
        Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h0, ← h1, ← h2]
        ring
  have hterm (k : Fin m) : b k * (t k - x)^2 = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (w j).coe_nonneg (sq_nonneg _))).1 hz
      k (Finset.mem_univ k)
  have hb (k : Fin m) : b k = 0 := by
    by_cases hk : k = i
    · subst k; simp [b,hwi]
    · refine (mul_eq_zero.mp (hterm k)).resolve_right fun h => hk (Fin.ext ?_)
      exact_mod_cast (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h) : (k.val : ℝ) = i.val)
  have hA : A = 0 := by simpa [hb] using h0
  exact ha (NNReal.coe_eq_zero.mp hA)

theorem OMA.solution : type_of% @OMA.S_mo_158121.main := by
  exact fun m => ⟨V m,ind m,V m,1,(Matrix.mul_one _).symm⟩
