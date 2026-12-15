import OMAStatements.S_mse_1294014
import Mathlib

/-!
The binary relation can be empty or full on the naturals.
Mutual coverage gives injections both ways between the index sets.
-/

open FirstOrder FirstOrder.Language OMA.S_mse_1294014 in
open scoped FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mse_1294014.main := by
  let modl (P : Prop) : setLanguage.infiniteTheory.ModelType.{0} :=
    let _ : setLanguage.Structure ℕ := ⟨fun f => Empty.elim f, fun _ _ => P⟩
    Theory.ModelType.of _ ℕ
  refine ⟨⟨modl True⟩, ?_, ?_⟩
  · intro h
    let r : setLanguage.Relations 2 := ⟨rfl⟩
    rcases h.2 r.reflexive with h | h
    · have e := (Theory.models_sentence_iff.mp h) (modl False)
      rw [Relations.realize_reflexive] at e
      exact e.refl (show ℕ from 0)
    · have e := (Theory.models_sentence_iff.mp h) (modl True)
      rw [Sentence.realize_not, Relations.realize_reflexive] at e
      exact e ⟨fun _ => True.intro⟩
  intro T n hT hc hn
  have sem (M : T.ModelType.{0}) : M ⊨ primeSentence n ↔ n.Prime := by
    have card := Theory.models_sentence_iff.mp hc M
    rw [Sentence.realize_cardGe, ← Cardinal.mk_fin n] at card
    obtain ⟨u⟩ : Nonempty (Fin n ↪ M) := card
    have aux (l : ℕ) : M ⊨ sameSize n l ↔ n = l := by
      simp only [sameSize, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
        distinctVars, coveredVars, Formula.realize_iInf, Formula.realize_iSup,
        Formula.realize_not, varEq, Formula.realize_equal, Term.realize_var,
        Function.comp_apply, Sum.elim_inr]
      constructor
      · rintro ⟨v, ⟨hl, hr⟩, a, b⟩
        choose f hf using a
        choose g hg using b
        have hf' : Function.Injective f := by
          intro i j e
          by_contra h
          apply hl ⟨(i,j), h⟩
          exact (hf i).trans ((congrArg (fun z => v (.inr z)) e).trans (hf j).symm)
        have hg' : Function.Injective g := by
          intro i j e
          by_contra h
          apply hr ⟨(i,j), h⟩
          exact (hg i).trans ((congrArg (fun z => v (.inl z)) e).trans (hg j).symm)
        simpa using Nat.le_antisymm (Fintype.card_le_of_injective f hf')
          (Fintype.card_le_of_injective g hg')
      · rintro rfl
        exact ⟨Sum.elim u u, ⟨fun p => u.injective.ne p.property,
          fun p => u.injective.ne p.property⟩, fun i => ⟨i,rfl⟩, fun i => ⟨i,rfl⟩⟩
    rw [primeSentence, Sentence.Realize, Formula.realize_iInf]
    simp only [Formula.realize_not]
    constructor
    · intro h
      by_contra hp
      obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hp
      have ha' : 2 ≤ a := by nlinarith
      have hb' : 2 ≤ b := by nlinarith
      apply h (⟨a-2, by omega⟩, ⟨b-2, by omega⟩)
      apply (aux _).mpr
      simp [Nat.sub_add_cancel ha', Nat.sub_add_cancel hb', e]
    · intro hp p h
      have e := (aux _).mp h
      apply (Nat.not_prime_iff_exists_mul_eq hn).mpr _ hp
      exact ⟨p.1.val+2, p.2.val+2, by nlinarith, by nlinarith, e.symm⟩
  have a : T ⊨ᵇ primeSentence n ↔ n.Prime :=
    Theory.models_sentence_iff.trans ⟨fun h => (sem hT.some).mp (h _),
      fun h M => (sem M).mpr h⟩
  have b : T ⊨ᵇ (primeSentence n).not ↔ ¬n.Prime := by
    rw [Theory.models_sentence_iff]
    simp only [Sentence.realize_not, sem]
    exact ⟨fun h => h hT.some, fun h _ => h⟩
  exact ⟨a,b,(a.or b).mpr (Classical.em _)⟩
