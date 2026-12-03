import OMAStatements.S_mo_91928
import Mathlib

/-!
A semialgebraic set pulls back to a definable subset of `R^2`; intersecting with the graph of `f`
and projecting gives a definable subset `D` of `R` with `t ∈ D ↔ (t, f t) ∈ s`. By o-minimality
`D` is a finite union of order-connected sets, and each such set either contains an interval
`(0, ε)` or misses one; so does a finite union.
The proof is ascribed the statement wrapped in `id`, only to keep the overlapping-instances
linter (which objects to the instance binders of the statement itself) quiet.
-/

theorem OMA.solution : type_of% @OMA.S_mo_91928.main :=
  (by
    classical
    intro R _ _ _ _ f hf s hs
    have hvec : ∀ x : Fin 2 → R, ![x 0, x 1] = x := fun x => by
      funext i
      fin_cases i <;> rfl
    have step1 : ∀ s : Set (R × R), OMA.S_mo_91928.Semialgebraic s →
        OMA.S_mo_91928.Definable f 2 {x | (x 0, x 1) ∈ s} := by
      intro s hs
      induction hs with
      | zero p =>
        have e : {x : Fin 2 → R | (x 0, x 1) ∈
            {z : R × R | MvPolynomial.eval ![z.1, z.2] p = 0}} =
            {x | MvPolynomial.eval x p = 0} :=
          Set.ext fun x => by
            show MvPolynomial.eval ![x 0, x 1] p = 0 ↔ MvPolynomial.eval x p = 0
            rw [hvec x]
        rw [e]
        exact OMA.S_mo_91928.Definable.zero p
      | pos p =>
        have e : {x : Fin 2 → R | (x 0, x 1) ∈
            {z : R × R | 0 < MvPolynomial.eval ![z.1, z.2] p}} =
            {x | 0 < MvPolynomial.eval x p} :=
          Set.ext fun x => by
            show 0 < MvPolynomial.eval ![x 0, x 1] p ↔ 0 < MvPolynomial.eval x p
            rw [hvec x]
        rw [e]
        exact OMA.S_mo_91928.Definable.pos p
      | @compl s _ ih =>
        have e : {x : Fin 2 → R | (x 0, x 1) ∈ sᶜ} = {x : Fin 2 → R | (x 0, x 1) ∈ s}ᶜ := rfl
        rw [e]
        exact OMA.S_mo_91928.Definable.compl ih
      | @inter s t _ _ ih1 ih2 =>
        have e : {x : Fin 2 → R | (x 0, x 1) ∈ s ∩ t} =
            {x : Fin 2 → R | (x 0, x 1) ∈ s} ∩ {x : Fin 2 → R | (x 0, x 1) ∈ t} := rfl
        rw [e]
        exact OMA.S_mo_91928.Definable.inter ih1 ih2
    have hS2 := step1 s hs
    have h0 : ∀ (x : Fin 1 → R) (y : R), (Fin.snoc (α := fun _ => R) x y : Fin 2 → R) 0 = x 0 :=
      fun _ _ => rfl
    have h1 : ∀ (x : Fin 1 → R) (y : R), (Fin.snoc (α := fun _ => R) x y : Fin 2 → R) 1 = y :=
      fun _ _ => rfl
    have hP := OMA.S_mo_91928.Definable.proj
      (OMA.S_mo_91928.Definable.inter
        (OMA.S_mo_91928.Definable.graph (f := f) (1 : Fin 2) 0) hS2)
    have eD : {x : Fin 1 → R | ∃ y : R, Fin.snoc (α := fun _ => R) x y ∈
        {x : Fin 2 → R | x 1 = f (x 0)} ∩ {x : Fin 2 → R | (x 0, x 1) ∈ s}} =
        {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h0, h1]
      constructor
      · rintro ⟨y, rfl, hy⟩
        exact hy
      · intro hx
        exact ⟨f (x 0), rfl, hx⟩
    rw [eD] at hP
    obtain ⟨T, hT, hTe⟩ := hf _ hP
    have key : ∀ t : R, (t, f t) ∈ s ↔ t ∈ ⋃ I ∈ T, I := fun t => by
      have := congrArg (fun S => (fun _ : Fin 1 => t) ∈ S) hTe
      exact Iff.of_eq this
    have dich : ∀ I : Set R, I.OrdConnected →
        (∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∈ I) ∨
        (∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∉ I) := by
      intro I hI
      by_cases h : ∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∉ I
      · exact Or.inr h
      · left
        have h' : ∀ ε : R, 0 < ε → ∃ t : R, 0 < t ∧ t < ε ∧ t ∈ I := by
          intro ε hε
          by_contra hc
          exact h ⟨ε, hε, fun t ht1 ht2 htI => hc ⟨t, ht1, ht2, htI⟩⟩
        obtain ⟨t₀, ht₀, -, ht₀I⟩ := h' 1 one_pos
        refine ⟨t₀, ht₀, fun t ht1 ht2 => ?_⟩
        obtain ⟨t', -, ht'2, ht'I⟩ := h' t ht1
        exact hI.out ht'I ht₀I ⟨ht'2.le, ht2.le⟩
    have comb : ∀ T : Finset (Set R), (∀ I ∈ T, I.OrdConnected) →
        (∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∈ ⋃ I ∈ T, I) ∨
        (∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∉ ⋃ I ∈ T, I) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        right
        exact ⟨1, one_pos, fun t _ _ ht => by simp at ht⟩
      | insert I T _ ih =>
        intro hT'
        have hIc := hT' I (Finset.mem_insert_self I T)
        have ih' := ih (fun J hJ => hT' J (Finset.mem_insert_of_mem hJ))
        rw [Finset.set_biUnion_insert]
        rcases dich I hIc with ⟨ε, hε, h⟩ | ⟨ε₁, hε₁, h₁⟩
        · left
          exact ⟨ε, hε, fun t a b => Or.inl (h t a b)⟩
        · rcases ih' with ⟨ε, hε, h⟩ | ⟨ε₂, hε₂, h₂⟩
          · left
            exact ⟨ε, hε, fun t a b => Or.inr (h t a b)⟩
          · right
            refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t a b hc => ?_⟩
            rcases hc with hc | hc
            · exact h₁ t a (lt_of_lt_of_le b (min_le_left _ _)) hc
            · exact h₂ t a (lt_of_lt_of_le b (min_le_right _ _)) hc
    rcases comb T hT with ⟨ε, hε, h⟩ | ⟨ε, hε, h⟩
    · left
      exact ⟨ε, hε, fun t a b => (key t).2 (h t a b)⟩
    · right
      exact ⟨ε, hε, fun t a b hc => h t a b ((key t).1 hc)⟩ : id (type_of% @OMA.S_mo_91928.main))
