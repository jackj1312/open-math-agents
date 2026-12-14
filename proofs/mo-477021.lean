import OMAStatements.S_mo_477021
open Filter
open scoped Topology
private lemma sep (c a : ℝ) (z : ℤ) (ha : c ≤ a) (hb : a ≤ 1 - c) : c ≤ |a + z| := by
  by_cases hz : 0 ≤ z
  · have hzR : (0 : ℝ) ≤ z := by exact_mod_cast hz
    exact le_trans (by linarith) (le_abs_self _)
  · have hzR : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    exact le_trans (by linarith) (neg_le_abs _)
theorem OMA.solution : type_of% @OMA.S_mo_477021.main := by
  classical
  intro n x hx
  let d : Fin n → ℝ := fun k => if x k = 0 ∨ x k = 1 then 1 else min (x k) (1 - x k)
  have hd (k) : 0 < d k := by
    dsimp [d]
    split_ifs with h
    · norm_num
    · have hk := hx k
      push_neg at h
      exact lt_min (lt_of_le_of_ne hk.1 (Ne.symm h.1)) (sub_pos.mpr (lt_of_le_of_ne hk.2 h.2))
  let s := insert (1 : ℝ) (Finset.univ.image d)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  let c := s.min' hs / 4
  have hc : 0 < c := by
    have hmpos : 0 < s.min' hs := by
      rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
      · rw [h]; norm_num
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
        rw [← hk]; exact hd k
    dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]; linarith [s.min'_le 1 (Finset.mem_insert_self _ _)]
  have hcd (k) : 4 * c ≤ d k := by
    dsimp [c]; linarith [s.min'_le (d k) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))]
  let f : ℕ → Fin n → ℝ := fun j k => Int.fract ((j : ℝ) * x k)
  have hcompact : IsCompact {a : Fin n → ℝ | ∀ k, a k ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hcompact.tendsto_subseq (x := f) (fun j k => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have he : ∀ᶠ j in atTop, ∀ k, |f (φ j) k - a k| < c := by
    apply eventually_all.mpr
    intro k
    have ht := (tendsto_pi_nhds.mp hlim) k
    rw [Metric.tendsto_atTop] at ht
    filter_upwards [eventually_atTop.2 (ht c hc)] with j hj
    simpa [Real.dist_eq, Function.comp_def] using hj
  obtain ⟨m, hm⟩ := eventually_atTop.mp he
  refine ⟨c, hc, Set.infinite_of_forall_exists_gt ?_⟩
  intro B
  let j := max m (φ m + B + 1)
  have hjbig : φ m + B + 1 ≤ φ j := le_trans (le_max_right _ _) (hφ.id_le j)
  let L := φ j - φ m + 1
  have hL : 0 < L := by dsimp [L]; omega
  have hLB : B < L := by dsimp [L]; omega
  have hsub : φ m ≤ φ j := by omega
  have hLreal : (L : ℝ) = (φ j : ℝ) - (φ m : ℝ) + 1 := by
    dsimp [L]; rw [Nat.cast_add, Nat.cast_sub hsub]; norm_num
  refine ⟨L, ⟨hL, ?_⟩, hLB⟩
  intro k l hl
  have hl' := Finset.mem_Icc.mp hl
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  rw [sub_div' (ne_of_gt hLp), abs_div, abs_of_pos hLp, div_le_div_iff_of_pos_right hLp]
  by_cases hzero : x k = 0
  · rw [hzero]
    have hll : (1 : ℝ) ≤ l := by exact_mod_cast hl'.1
    simpa using (show c ≤ |(0 : ℝ) * L - l| by rw [zero_mul, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
  by_cases hone : x k = 1
  · rw [hone, one_mul]
    have hll' : (l : ℝ) + 1 ≤ L := by exact_mod_cast (show l + 1 ≤ L by omega)
    exact le_trans (by linarith) (le_abs_self _)
  have hd' : 4 * c ≤ min (x k) (1 - x k) := by
    simpa [d, hzero, hone] using hcd k
  have hm' := hm m le_rfl k
  have hj' := hm j (le_max_left _ _) k
  have herr : |f (φ j) k - f (φ m) k| < 2 * c := by
    rw [abs_lt] at hm' hj' ⊢
    constructor <;> linarith
  let b := x k + f (φ j) k - f (φ m) k
  have hb1 : c ≤ b := by
    dsimp [b]; linarith [min_le_left (x k) (1 - x k), (abs_lt.mp herr).1]
  have hb2 : b ≤ 1 - c := by
    dsimp [b]; linarith [min_le_right (x k) (1 - x k), (abs_lt.mp herr).2]
  let z : ℤ := ⌊(φ j : ℝ) * x k⌋ - ⌊(φ m : ℝ) * x k⌋ - (l : ℤ)
  have heq : x k * L - l = b + (z : ℝ) := by
    dsimp [b, z, f]
    push_cast
    rw [hLreal]
    nlinarith [Int.floor_add_fract ((φ j : ℝ) * x k), Int.floor_add_fract ((φ m : ℝ) * x k)]
  rw [heq]
  exact sep c b z hb1 hb2
