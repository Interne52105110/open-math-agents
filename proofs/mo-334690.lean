import OMAStatements.S_mo_334690
import Mathlib

/-!
Interpret each new predicate by a formula with parameters. The relations
definable with parameters form a Henkin domain, and comprehension in
any Henkin domain supplies every instance of the translated scheme.
Search for the first successful certificate to obtain the partial translator.
-/

open FirstOrder FirstOrder.Language OMA.S_mo_334690 in
theorem OMA.solution : type_of% @OMA.S_mo_334690.main := by
  classical
  have general (L : FirstOrder.Language.{0, 0}) (T : L.Theory) (S : (WithPreds L).Theory) :
      Conservative T S ∧ EffectiveTranslation T S := by
    have semantics {M : Type} [s : L.Structure M] {α β : Type}
        (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k)) (a : α → M)
        (R : RelAssignment M)
        (hr : ∀ k j xs, xs ∈ R k j ↔ (σ k j).Realize (Sum.elim a xs))
        {n : ℕ} (φ : (WithPreds L).BoundedFormula β n) (v : β → M) (xs : Fin n → M) :
        (OMA.S_mo_334690.replace σ φ).Realize (Sum.elim a v) xs ↔
          @BoundedFormula.Realize (WithPreds L) M (expand s R) _ _ φ v xs := by
      let _ : (WithPreds L).Structure M := expand s R
      have low {γ : Type} (t : (WithPreds L).Term γ) (w : γ → M) :
          (lowerTerm t).realize w = t.realize w := by
        induction t with
        | var => rfl
        | func f ts ih =>
          simp only [lowerTerm, Term.realize, ih]
          rfl
      have term {m : ℕ} (ys : Fin m → M) (t : (WithPreds L).Term (β ⊕ Fin m)) :
          (translatedTerm (α := α) t).realize (Sum.elim (Sum.elim a v) ys) =
            t.realize (Sum.elim v ys) := by
        rw [translatedTerm, Term.realize_relabel, low]
        congr 1
        funext x
        cases x <;> rfl
      induction φ with
      | falsum => rfl
      | equal t u =>
        simp only [OMA.S_mo_334690.replace, BoundedFormula.Realize, term]
      | imp p q ip iq =>
        exact imp_congr_ctx (ip xs) (fun _ => iq xs)
      | all p ip =>
        exact forall_congr' fun x => ip (Fin.snoc xs x)
      | @rel m k r ts =>
        cases r with
        | inl r =>
          simp only [OMA.S_mo_334690.replace, BoundedFormula.Realize, term]
          rfl
        | inr j =>
          rw [OMA.S_mo_334690.replace, BoundedFormula.realize_relabel,
            BoundedFormula.realize_subst]
          change _ ↔ (fun i => (ts i).realize (Sum.elim v xs)) ∈ R _ j
          rw [hr, Formula.Realize, Fin.castAdd_zero]
          apply iff_of_eq
          congr 1
          · funext x
            cases x with
            | inl => rfl
            | inr i => exact term xs (ts i)
          · exact Subsingleton.elim _ _
    have closed {M : Type} [Nonempty M] [L.Structure M] {α : Type} (φ : L.Formula α) :
        M ⊨ OMA.S_mo_334690.close φ ↔ ∀ v : α → M, φ.Realize v := by
      rw [OMA.S_mo_334690.close, Sentence.Realize, Formula.realize_iAlls]
      simp only [Formula.realize_relabel]
      constructor
      · intro h v
        exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
          (v := fun i => v i.val) v (fun _ => rfl)).mp
          (h (fun i => v i.val))
      · intro h i
        let v : α → M := fun x => if hx : x ∈ φ.freeVarFinset then i ⟨x, hx⟩
          else Classical.choice inferInstance
        apply (BoundedFormula.realize_restrictFreeVar v _).mpr (h v)
        intro x
        change i x = v x.val
        simp [v]
    have sentence {M : Type} [s : L.Structure M] {α : Type}
        (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k)) (a : α → M)
        (R : RelAssignment M)
        (hr : ∀ k j xs, xs ∈ R k j ↔ (σ k j).Realize (Sum.elim a xs))
        (φ : (WithPreds L).Sentence) (v : α ⊕ Empty → M)
        (hv : ∀ x, v (.inl x) = a x) :
        (OMA.S_mo_334690.replace σ φ).Realize v default ↔
          @Sentence.Realize (WithPreds L) M (expand s R) φ := by
      have e : v = Sum.elim a (default : Empty → M) := by
        funext x
        cases x with
        | inl x => exact hv x
        | inr x => cases x
      rw [e]
      exact semantics σ a R hr φ default default
    have cons : Conservative T S := by
      intro ψ
      constructor
      · intro h
        apply Theory.models_sentence_iff.mpr
        intro A
        let M : Type := A
        let s : L.Structure M := inferInstanceAs (L.Structure A)
        have model : M ⊨ firstTheory T S := inferInstanceAs (A ⊨ firstTheory T S)
        let D : RelationDomains M := fun k =>
          {r | ∃ φ : L.Formula (M ⊕ Fin k), ∀ xs, xs ∈ r ↔ φ.Realize (Sum.elim id xs)}
        have rep (R : RelAssignment M) (hr : Allowed D R) :
            ∃ σ : ∀ k : ℕ, ℕ → L.Formula (M ⊕ Fin k),
              ∀ k j xs, xs ∈ R k j ↔ (σ k j).Realize (Sum.elim id xs) :=
          ⟨fun k j => Classical.choose (hr k j), fun k j => Classical.choose_spec (hr k j)⟩
        apply h M (inferInstanceAs (Nonempty A)) s D
        refine ⟨fun _ ht => (firstTheory T S).realize_sentence_of_mem (.inl ht),
          fun k => ⟨∅, ⊥, fun _ => Iff.rfl⟩, ?_, ?_⟩
        · intro R hr α k φ a
          obtain ⟨σ, hs⟩ := rep R hr
          let f : M ⊕ (α ⊕ Fin k) → M ⊕ Fin k := Sum.elim Sum.inl (Sum.map a id)
          refine ⟨Formula.relabel f (OMA.S_mo_334690.replace σ φ), fun xs => ?_⟩
          rw [Formula.realize_relabel]
          have e : Sum.elim (id : M → M) xs ∘ f = Sum.elim id (Sum.elim a xs) := by
            funext x
            rcases x with _ | (_ | _) <;> rfl
          rw [e]
          exact (semantics σ id R hs φ (Sum.elim a xs) default).symm
        · intro R hr φ hp
          obtain ⟨σ, hs⟩ := rep R hr
          have hc : M ⊨ OMA.S_mo_334690.close (OMA.S_mo_334690.replace σ φ) :=
            (firstTheory T S).realize_sentence_of_mem (.inr ⟨φ, hp, M, σ, rfl⟩)
          exact (sentence σ id R hs φ (Sum.elim id default) (fun _ => rfl)).mp
            ((closed _).mp hc _)
      · intro h M ne s D hm
        obtain ⟨ht, hn, comp, truth⟩ := hm
        have model : M ⊨ firstTheory T S := by
          constructor
          rintro χ (hχ | ⟨φ, hp, α, σ, rfl⟩)
          · exact ht χ hχ
          apply (closed _).mpr
          intro v
          let a : α → M := v ∘ Sum.inl
          let R : RelAssignment M := fun k j => {xs | (σ k j).Realize (Sum.elim a xs)}
          have hr : Allowed D R := by
            let U : RelAssignment M := fun k _ => Classical.choose (hn k)
            have hu : Allowed D U := fun k _ => Classical.choose_spec (hn k)
            let i : L →ᴸ WithPreds L := ⟨fun _ f => f, fun _ r => Sum.inl r⟩
            let _ : (WithPreds L).Structure M := expand s U
            have ei : i.IsExpansionOn M := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
            intro k j
            have e : R k j = {xs | Formula.Realize (i.onBoundedFormula (σ k j)) (Sum.elim a xs)} := by
              ext xs
              exact (i.realize_onBoundedFormula (σ k j)).symm
            rw [e]
            exact comp U hu α k _ a
          exact (sentence σ a R (fun _ _ _ => Iff.rfl) φ v (fun _ => rfl)).mpr
            (truth R hr φ hp)
        exact h.realize_sentence M
    refine ⟨cons, ?_⟩
    intro sentence' check conclusion hc hd spec sound
    let pred (p q : ℕ) := check ((conclusion p).getD 0) q
    have cp : Computable₂ pred :=
      hc.comp ((hd.option_getD (Computable.const 0)).comp Computable.fst) Computable.snd
    refine ⟨_, Partrec.rfind cp.partrec₂, ?_⟩
    intro p c he
    obtain ⟨q, hq⟩ := (spec c).mpr ((cons _).mp (sound p c he))
    constructor
    · apply Nat.rfind_dom.mpr
      refine ⟨q, ?_, fun _ => trivial⟩
      change true ∈ Part.some (pred p q)
      apply Part.mem_some_iff.mpr
      unfold pred
      rw [he]
      exact hq.symm
    · intro r hr
      have hh : true ∈ Part.some (pred p r) := Nat.rfind_spec hr
      unfold pred at hh
      rw [he] at hh
      exact (Part.mem_some_iff.mp hh).symm
  exact ⟨general _ _ _, general _ _ _, general⟩
