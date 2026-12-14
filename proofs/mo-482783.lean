import OMAStatements.S_mo_482783

private lemma eq_of_algebra {X : Type*} (f : Set X → X)
    (h1 : ∀ x : X, f {x} = x) (h2 : ∀ U : Set (Set X), f (⋂₀ U) = f (f '' U))
    {a b : X} (hne : a ≠ b) : a = f ∅ := by
  have h12 : f ∅ = f {a, b} := by
    have hs : ⋂₀ ({({a} : Set X), {b}} : Set (Set X)) = ∅ := by
      ext z
      simp only [Set.mem_sInter, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl rfl
      exact hne rfl
    have himg : f '' ({({a} : Set X), {b}} : Set (Set X)) = {a, b} := by
      ext z
      simp [h1 a, h1 b, eq_comm]
    have heq := h2 {({a} : Set X), {b}}
    rwa [hs, himg] at heq
  have ha : a = f {f ∅, a} := by
    have hs : ⋂₀ ({({a, b} : Set X), {a}} : Set (Set X)) = {a} := by
      ext z
      simp only [Set.mem_sInter, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq]
      constructor
      · exact And.right
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
    have himg : f '' ({({a, b} : Set X), {a}} : Set (Set X)) = {f ∅, a} := by
      ext z
      simp [← h12, h1 a, eq_comm]
    have heq := h2 {({a, b} : Set X), {a}}
    rwa [hs, h1 a, himg] at heq
  have hf0 : f ∅ = f {f ∅, a} := by
    have hs : ⋂₀ ({(∅ : Set X), {a}} : Set (Set X)) = ∅ := by
      ext z
      simp
    have himg : f '' ({(∅ : Set X), {a}} : Set (Set X)) = {f ∅, a} := by
      ext z
      simp [h1 a, eq_comm]
    have heq := h2 {(∅ : Set X), {a}}
    rwa [hs, himg] at heq
  exact ha.trans hf0.symm

theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  constructor
  · rintro ⟨f, h1, h2⟩
    refine ⟨⟨f ∅⟩, ⟨fun x y => ?_⟩⟩
    by_contra hxy
    exact hxy ((eq_of_algebra f h1 h2 hxy).trans
      (eq_of_algebra f h1 h2 (Ne.symm hxy)).symm)
  · rintro ⟨⟨x₀⟩, hsub⟩
    refine ⟨fun _ => x₀, fun x => hsub.elim x₀ x, fun _ => rfl⟩
