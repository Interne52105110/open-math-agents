import OMAStatements.S_mo_268310
import Mathlib

/-!
Enumerations give the upper bound, and graphs of sequences encoded in the original set give the lower bound. The cofinality of the power controls countable unions.
-/

open Cardinal Ordinal OMA.S_mo_268310 in
theorem OMA.solution : type_of% @OMA.S_mo_268310.main := by
  intro α ha
  have hc : ℵ₀ < ((#α) ^ ℵ₀).ord.cof :=
    lt_cof_ord_power le_rfl (one_lt_aleph0.trans_le ha)
  have he : #(CountableSubsets α) = (#α) ^ ℵ₀ := by
    rw [← mk_nat, power_def]
    apply le_antisymm
    · have h (X : CountableSubsets α) : Nonempty (ℕ ≃ X.val) :=
        Cardinal.eq.mp (mk_nat.trans X.property.symm)
      let f : CountableSubsets α → ℕ → α := fun X n => ((h X).some n).val
      have hr (X : CountableSubsets α) : Set.range (f X) = X.val := by
        ext a
        constructor
        · rintro ⟨i,rfl⟩
          exact ((h X).some i).property
        intro hx
        obtain ⟨i,hi⟩ := (h X).some.surjective ⟨a,hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
      apply mk_le_of_injective (f := f)
      intro X Y e
      exact Subtype.ext ((hr X).symm.trans ((congrArg Set.range e).trans (hr Y)))
    have hm : #(ℕ × α) = #α := by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_nat, aleph0_mul_eq ha]
    obtain ⟨e⟩ := Cardinal.eq.mp hm
    let g (f : ℕ → α) (i : ℕ) := e (i,f i)
    have hi (f : ℕ → α) : Function.Injective (g f) :=
      fun _ _ h => congrArg Prod.fst (e.injective h)
    let G : (ℕ → α) → CountableSubsets α := fun f =>
      ⟨Set.range (g f), (mk_range_eq (g f) (hi f)).trans mk_nat⟩
    apply mk_le_of_injective (f := G)
    intro f k h
    funext i
    have hh : Set.range (g f) = Set.range (g k) := congrArg Subtype.val h
    obtain ⟨j,hj⟩ := (show g f i ∈ Set.range (g k) by rw [← hh]; exact ⟨i,rfl⟩)
    have hji : j = i := congrArg Prod.fst (e.injective hj)
    subst j
    exact congrArg Prod.snd (e.injective hj.symm)
  refine ⟨he,hc,?_,?_,?_⟩
  · change ¬ #(Set.univ : Set (CountableSubsets α)) < (#α) ^ ℵ₀
    rw [mk_univ, he]
    exact lt_irrefl _
  · intro X Y h hY
    exact lt_of_le_of_lt (mk_le_mk_of_subset h) hY
  intro f hf
  have hn : #ℕ < ((#α) ^ ℵ₀).ord.cof := by rw [mk_nat]; exact hc
  have ht := hc.trans_le (cof_ord_le _)
  exact (mk_iUnion_le f).trans_lt (mul_lt_of_lt ht.le (by rw [mk_nat]; exact ht)
    (iSup_lt_of_lt_cof_ord hn (f := fun i => #(f i)) hf))
