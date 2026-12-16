import OMAStatements.S_mo_479446
import Mathlib

/-!
Finite types give recurrence by pigeonhole. Otherwise repeatedly split an infinite
basic set of types and realize the successive disjoint differences in the original model.
-/

open OMA.S_mo_479446 FirstOrder FirstOrder.Language FirstOrder.Language.Theory.CompleteType in
theorem OMA.solution : type_of% @OMA.S_mo_479446.main := by
  classical
  intro L M _ _
  have aux (K : FirstOrder.Language.{0,0}) [K.Structure M] :
      (∀ n, Finite ((K.completeTheory M).CompleteType (Fin n))) ↔ Recurrent K M := by
    let T := K.completeTheory M
    constructor
    · intro h n φ hφ
      choose v hv using hφ
      have := h n
      obtain ⟨p,hp⟩ := Finite.exists_infinite_fiber (fun i => T.typeOf (v i))
      let s := {i | T.typeOf (v i) = p}
      have hs : s.Infinite := Set.infinite_coe_iff.mp hp
      obtain ⟨j,hj⟩ := hs.nonempty
      refine ⟨v j,hs.mono ?_⟩
      intro i hi
      have e : T.typeOf (v j) = T.typeOf (v i) := Eq.trans hj (Eq.symm hi)
      exact formula_mem_typeOf.mp (e.symm ▸ (formula_mem_typeOf.mpr (hv i) :
        Formula.equivSentence (φ i) ∈ T.typeOf (v i)))
    intro h n
    by_contra hf
    have : Infinite (T.CompleteType (Fin n)) := ⟨hf⟩
    let B := {φ : K[[Fin n]].Sentence // (T.typesWith φ).Infinite}
    have split (b : B) : ∃ c : B, T.typesWith c.val ⊂ T.typesWith b.val := by
      obtain ⟨p,hp,q,hq,hne⟩ := b.property.nontrivial
      obtain ⟨ψ,hψ⟩ : ∃ ψ, ¬ (ψ ∈ p ↔ ψ ∈ q) :=
        Classical.byContradiction fun e => hne (SetLike.ext fun ψ => Classical.byContradiction fun k => e ⟨ψ,k⟩)
      let A := T.typesWith b.val
      let U := T.typesWith ψ
      have d : ¬ (p ∈ U ↔ q ∈ U) := hψ
      by_cases ha : (A ∩ U).Infinite
      · refine ⟨⟨b.val ⊓ ψ,by rw [typesWith_inf]; exact ha⟩,?_⟩
        change T.typesWith (b.val ⊓ ψ) ⊂ A
        rw [typesWith_inf]
        exact ⟨Set.inter_subset_left,fun e => d ⟨fun _ => (e hq).2,fun _ => (e hp).2⟩⟩
      · have hb : (A ∩ Uᶜ).Infinite := by
          intro k
          exact b.property (((Set.not_infinite.mp ha).union k).subset (by
            intro x hx
            by_cases hu : x ∈ U
            · exact Or.inl ⟨hx,hu⟩
            exact Or.inr ⟨hx,hu⟩))
        refine ⟨⟨b.val ⊓ ψ.not,by rw [typesWith_inf,typesWith_not]; exact hb⟩,?_⟩
        change T.typesWith (b.val ⊓ ψ.not) ⊂ A
        rw [typesWith_inf,typesWith_not]
        exact ⟨Set.inter_subset_left,fun e => d ⟨fun k => ((e hp).2 k).elim,
          fun k => ((e hq).2 k).elim⟩⟩
    choose nextB hn using split
    let b : ℕ → B := Nat.rec ⟨⊤,by rw [typesWith_top]; exact Set.infinite_univ⟩
      (fun _ x => nextB x)
    have anti : StrictAnti (fun i => T.typesWith (b i).val) :=
      strictAnti_nat_of_succ_lt fun i => hn (b i)
    let θ := fun i => (b i).val ⊓ (b (i+1)).val.not
    have mem (i : ℕ) (p : T.CompleteType (Fin n)) :
        θ i ∈ p ↔ p ∈ T.typesWith (b i).val ∧ p ∉ T.typesWith (b (i+1)).val := by
      rw [← mem_typesWith_iff]
      unfold θ
      rw [typesWith_inf,typesWith_not]
      rfl
    let φ := fun i => Formula.equivSentence.symm (θ i)
    have real (i : ℕ) : ∃ v : Fin n → M, (φ i).Realize v := by
      obtain ⟨p,hp,hq⟩ := Set.exists_of_ssubset (hn (b i))
      have ht := (mem i p).mpr ⟨hp,hq⟩
      obtain ⟨N,v,rfl⟩ := T.exists_modelType_is_realized_in p
      have he : (φ i).exClosure.Realize N := by
        apply Formula.exists_realize_equivSentence_iff_realize_exClosure.mp
        exact ⟨v,by rw [show Formula.equivSentence (φ i) = θ i from
          Formula.equivSentence.apply_symm_apply _]; exact ht⟩
      have hm := (realize_iff_of_model_completeTheory M N (φ i).exClosure).mp he
      obtain ⟨w,hw⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr hm
      refine ⟨w,(formula_mem_typeOf (T := T)).mp ?_⟩
      exact hw
    obtain ⟨v,hv⟩ := h n φ real
    have hit (i) (hi : (φ i).Realize v) := (mem i (T.typeOf v)).mp (mem_typeOf.mpr hi)
    apply hv
    apply Set.Subsingleton.finite
    intro i hi j hj
    rcases lt_trichotomy i j with l|l|l
    · exact ((hit i hi).2 (anti.antitone (Nat.succ_le_of_lt l) (hit j hj).1)).elim
    · exact l
    exact ((hit j hj).2 (anti.antitone (Nat.succ_le_of_lt l) (hit i hi).1)).elim
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply exists_congr
  intro R
  let _ := interpret R
  exact and_congr_right fun _ => and_congr_right fun _ => aux (oneRel (a+b))
