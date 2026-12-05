import OMAStatements.S_mo_156947
import Mathlib

/-!
Both parts reduce to a lemma on `run`: it counts the list length and accepts iff every test
passes. Vertex transitivity follows since root isomorphism is an equivalence relation. A
certificate passes iff it is a group table whose left translations are graph automorphisms;
such a table makes the graph the Cayley graph with connection set the neighbours of `e`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_156947.main := by
  have hrun : ∀ (α : Type) (test : α → Bool) (l : List α),
      (OMA.S_mo_156947.run test l).2 = l.length ∧
        ((OMA.S_mo_156947.run test l).1 = true ↔ ∀ a ∈ l, test a = true) := by
    intro α test l
    induction l with
    | nil => simp [OMA.S_mo_156947.run]
    | cons a l ih =>
      refine ⟨?_, ?_⟩
      · show (OMA.S_mo_156947.run test l).2 + 1 = l.length + 1
        rw [ih.1]
      · show (test a && (OMA.S_mo_156947.run test l).1) = true ↔ _
        rw [Bool.and_eq_true, ih.2, List.forall_mem_cons]
  have hp : ∀ {α β : Type} (l1 : List α) (l2 : List β), l1.product l2 = l1 ×ˢ l2 :=
    fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · intro n G ask hask
    have hrefl : ∀ v, OMA.S_mo_156947.RootIso G v v := fun v => ⟨RelIso.refl _, rfl⟩
    have hsymm : ∀ v w, OMA.S_mo_156947.RootIso G v w → OMA.S_mo_156947.RootIso G w v := by
      intro v w h
      obtain ⟨f, hf⟩ := h
      exact ⟨f.symm, by rw [← hf]; exact f.symm_apply_apply v⟩
    have htrans : ∀ u v w, OMA.S_mo_156947.RootIso G u v → OMA.S_mo_156947.RootIso G v w →
        OMA.S_mo_156947.RootIso G u w := by
      intro u v w h1 h2
      obtain ⟨f, hf⟩ := h1
      obtain ⟨g, hg⟩ := h2
      exact ⟨f.trans g, by rw [RelIso.trans_apply, hf, hg]⟩
    rcases n with _ | k
    · exact ⟨rfl, fun _ v => v.elim0, fun _ => rfl⟩
    · have hv : OMA.S_mo_156947.vtAlg ask =
          OMA.S_mo_156947.run (fun i : Fin k => ask 0 i.succ) (List.finRange k) := rfl
      rw [hv, (hrun _ _ _).1, List.length_finRange, (hrun _ _ _).2]
      refine ⟨by omega, ?_⟩
      constructor
      · intro h v w
        have h0 : ∀ w : Fin (k + 1), OMA.S_mo_156947.RootIso G 0 w := by
          intro w
          cases w using Fin.cases with
          | zero => exact hrefl 0
          | succ i => exact (hask 0 i.succ).1 (h i (List.mem_finRange i))
        exact htrans _ _ _ (hsymm _ _ (h0 v)) (h0 w)
      · intro h i _
        exact (hask 0 i.succ).2 (h 0 i.succ)
  · intro n G _
    have hpass : ∀ C : OMA.S_mo_156947.Cert n, (OMA.S_mo_156947.verify G C).1 = true ↔
        ((∀ a, C.2.2 C.1 a = a ∧ C.2.2 a C.1 = a) ∧
          (∀ a, C.2.2 (C.2.1 a) a = C.1 ∧ C.2.2 a (C.2.1 a) = C.1) ∧
          (∀ a b c, C.2.2 (C.2.2 a b) c = C.2.2 a (C.2.2 b c)) ∧
          (∀ a b c, G.Adj (C.2.2 a b) (C.2.2 a c) ↔ G.Adj b c)) := by
      intro C
      show (OMA.S_mo_156947.run (OMA.S_mo_156947.localTest G C.2.2 C.1 C.2.1)
        (OMA.S_mo_156947.program n)).1 = true ↔ _
      rw [(hrun _ _ _).2]
      constructor
      · intro h
        refine ⟨fun a => ?_, fun a => ?_, fun a b c => ?_, fun a b c => ?_⟩
        · exact of_decide_eq_true (h (Sum.inl a) (by simp [OMA.S_mo_156947.program]))
        · exact of_decide_eq_true (h (Sum.inr (Sum.inl a)) (by simp [OMA.S_mo_156947.program]))
        · exact of_decide_eq_true (h (Sum.inr (Sum.inr (Sum.inl (a, b, c))))
            (by simp [OMA.S_mo_156947.program, hp]))
        · exact of_decide_eq_true (h (Sum.inr (Sum.inr (Sum.inr (a, b, c))))
            (by simp [OMA.S_mo_156947.program, hp]))
      · rintro ⟨hid, hinv, hassoc, htr⟩ op _
        rcases op with a | a | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact decide_eq_true (hid a)
        · exact decide_eq_true (hinv a)
        · exact decide_eq_true (hassoc a b c)
        · exact decide_eq_true (htr a b c)
    have key : ∀ (K : Type) [Group K] (f : Fin n ≃ K) (S : Set K),
        (1 ∉ S ∧ (∀ a : K, a ∈ S ↔ a⁻¹ ∈ S) ∧ ∀ x y, G.Adj x y ↔ (f x)⁻¹ * f y ∈ S) →
        ∃ C : OMA.S_mo_156947.Cert n, (OMA.S_mo_156947.verify G C).1 = true := by
      intro K _ f S h
      obtain ⟨_, _, hadj⟩ := h
      refine ⟨(f.symm 1, fun a => f.symm (f a)⁻¹, fun a b => f.symm (f a * f b)),
        (hpass _).2 ⟨?_, ?_, ?_, ?_⟩⟩
      · intro a
        simp
      · intro a
        simp
      · intro a b c
        simp [mul_assoc]
      · intro a b c
        show G.Adj (f.symm (f a * f b)) (f.symm (f a * f c)) ↔ G.Adj b c
        simp only [hadj, Equiv.apply_symm_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    refine ⟨fun C => ⟨?_, ?_⟩, ?_⟩
    · simp only [OMA.S_mo_156947.words, List.length_cons, List.length_append, List.length_ofFn,
        List.length_map, hp, List.length_product, List.length_finRange]
      ring
    · show (OMA.S_mo_156947.run _ (OMA.S_mo_156947.program n)).2 = _
      rw [(hrun _ _ _).1]
      simp only [OMA.S_mo_156947.program, List.length_append, List.length_map, hp,
        List.length_product, List.length_finRange]
      ring
    · constructor
      · rintro ⟨K, g, f, S, h⟩
        exact @key K g f S h
      · rintro ⟨C, hC⟩
        obtain ⟨hid, hinv, hassoc, htr⟩ := (hpass C).1 hC
        let g : Group (Fin n) := @Group.ofLeftAxioms (Fin n) ⟨C.2.2⟩ ⟨C.2.1⟩ ⟨C.1⟩ hassoc
          (fun a => (hid a).1) (fun a => (hinv a).1)
        refine ⟨Fin n, g, Equiv.refl _, {a | G.Adj C.1 a}, ?_⟩
        show ¬ G.Adj C.1 C.1 ∧ (∀ a, G.Adj C.1 a ↔ G.Adj C.1 (C.2.1 a)) ∧
          ∀ x y, G.Adj x y ↔ G.Adj C.1 (C.2.2 (C.2.1 x) y)
        refine ⟨G.irrefl, fun a => ?_, fun x y => ?_⟩
        · have := htr (C.2.1 a) C.1 a
          rw [(hid (C.2.1 a)).2, (hinv a).1] at this
          exact this.symm.trans (G.adj_comm _ _)
        · have := htr (C.2.1 x) x y
          rw [(hinv x).1] at this
          exact this.symm
