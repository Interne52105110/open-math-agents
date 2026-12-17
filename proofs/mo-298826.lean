import OMAStatements.S_mo_298826
import Mathlib

/-!
Use more than aleph-one named elements. At each stage retain infinitely many unnamed elements, so swaps fixing finitely many parameters give the elementary substructure test. Distinct names remain distinct after expansion and elementary equivalence.
-/

open FirstOrder FirstOrder.Language OMA.S_mo_298826 in
open scoped FirstOrder Cardinal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298826.main) := by
  classical
  intro h
  let K := (Order.succ (ℵ₁ : Cardinal.{0})).out
  let L : FirstOrder.Language.{0,0} := ⟨fun _ => K, fun _ => Empty⟩
  obtain ⟨α, ha, _, H⟩ := h L ∅
  obtain ⟨i₀⟩ := Ordinal.nonempty_toType_iff.mpr ha
  let M := K ⊕ (ℕ ⊕ α.ToType)
  let s : L.Structure M := {
    funMap := fun k _ => Sum.inl k
    RelMap := fun r => Empty.elim r }
  let u : ℕ → M := fun n => .inr (.inl n)
  let v : α.ToType → M := fun i => .inr (.inr i)
  let S (i : α.ToType) : L.Substructure M := {
    carrier := {x | ∀ j, x = v j → j ≤ i}
    fun_mem := by
      intro n f x hx j e
      change Sum.inl f = Sum.inr (Sum.inr j) at e
      contradiction }
  have hu (i : α.ToType) (n : ℕ) : u n ∈ S i := by
    intro j e
    cases Sum.inr.inj e
  have hv (i j : α.ToType) : v j ∈ S i ↔ j ≤ i := by
    change (∀ k, v j = v k → k ≤ i) ↔ _
    exact ⟨fun h => h _ rfl, fun h k e => (Sum.inr.inj (Sum.inr.inj e)) ▸ h⟩
  have hel (i : α.ToType) : (S i).IsElementary := by
    apply Substructure.isElementary_of_exists
    intro n φ x a hφ
    by_cases ha' : a ∈ S i
    · exact ⟨⟨a, ha'⟩, hφ⟩
    let y : Fin n → M := Subtype.val ∘ x
    have hu' : Function.Injective u := by intro m k e; exact Sum.inl.inj (Sum.inr.inj e)
    obtain ⟨b, ⟨m, rfl⟩, hb⟩ := Set.not_subset.mp
      (show ¬ Set.range u ⊆ Set.range y from fun hs =>
        Set.infinite_range_of_injective hu' ((Set.finite_range y).subset hs))
    let e : M ≃[L] M := {
      toEquiv := _root_.Equiv.swap a (u m)
      map_fun' := by
        intro n k z
        change _root_.Equiv.swap a (u m) (Sum.inl k) = Sum.inl k
        apply _root_.Equiv.swap_apply_of_ne_of_ne
        · intro hk
          apply ha'
          rw [← hk]
          intro j hj
          contradiction
        · intro e; cases e
      map_rel' := by intro n r; exact Empty.elim r }
    refine ⟨⟨u m, hu i m⟩, ?_⟩
    have ht := (StrongHomClass.realize_boundedFormula e φ).mpr hφ
    have he : e ∘ (Fin.snoc y a : Fin (n+1) → M) = Fin.snoc y (u m) := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Function.comp_apply, Fin.snoc_last, Fin.snoc_last]
        exact _root_.Equiv.swap_apply_left _ _
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
        exact _root_.Equiv.swap_apply_of_ne_of_ne (fun hya => ha' (hya ▸ (show y k ∈ S i from (x k).property)))
          (fun hyb => hb ⟨k, hyb⟩)
    unfold y at he
    rw [Unique.eq_default (e ∘ (default : Empty → M)), he] at ht
    exact ht
  let A (i : α.ToType) : L.ElementarySubstructure M := ⟨S i, hel i⟩
  have mono : StrictMono A := by
    intro i j hij
    refine lt_of_le_not_ge ?_ ?_
    · intro z hx k hk
      exact le_trans (hx k hk) hij.le
    · exact fun hji => hij.not_ge ((hv i j).mp (hji ((hv j j).mpr le_rfl)))
  have cover : ∀ x : M, ∃ i, x ∈ A i := by
    rintro (k | (n | j))
    · exact ⟨i₀, fun _ e => by contradiction⟩
    · exact ⟨i₀, hu _ n⟩
    · exact ⟨j, (hv j j).mpr le_rfl⟩
  obtain ⟨B, sB, heq, hB, _⟩ := H M s A mono (fun i => ⟨⟨u 0, hu i 0⟩⟩) cover inferInstance
  let sM : (L.sum FirstOrder.Language.order).Structure M := expand L M s (fun x y => ∀ i, y ∈ A i → x ∈ A i)
  let t (k : K) : (L.sum FirstOrder.Language.order).Term Empty := .func (.inl k) ![]
  let f (k : K) := (t k).realize (default : Empty → B)
  have inj : Function.Injective f := by
    intro k j eq
    have ht := (heq.realize_sentence ((t k).equal (t j))).mpr (by
      rw [Sentence.Realize, Formula.realize_equal]
      exact eq)
    rw [Sentence.Realize, Formula.realize_equal] at ht
    exact Sum.inl.inj (show (Sum.inl k : M) = Sum.inl j from ht)
  have hc := Cardinal.mk_le_of_injective inj
  unfold K at hc
  rw [Cardinal.mk_out, hB] at hc
  exact (Order.lt_succ ℵ₁).not_ge hc
