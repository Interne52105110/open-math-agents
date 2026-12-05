import OMAStatements.S_mo_330153
import Mathlib

/-!
(1) A representation `h` corresponds to the measurable map sending `x` to the point
`a ↦ x ∈ h.val a`; conversely a measurable map `f` gives the representation `a ↦ f ⁻¹' hat a`.
(2) The sets `hat o a` form a σ-algebra (closed under ∅, complement, countable union), hence they are
exactly the measurable sets of `Point o`; a point of the events of `Point o` is then evaluation at
the point `a ↦ P (hat o a)`.
(3) `hat` on events is injective by evaluating at points; when evaluation is bijective it is a
measurable equivalence since preimages of measurable sets under its inverse are sets `hat s`.
-/

open OMA.S_mo_330153 in
theorem OMA.solution : type_of% @OMA.S_mo_330153.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A o X _
    have HM : ∀ a, MeasurableSet (hat o a) :=
      fun a => MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩
    have H0 : hat o o.zero = ∅ := Set.ext fun p => iff_of_false p.zero (Set.notMem_empty p)
    have Hneg : ∀ a, hat o (o.neg a) = (hat o a)ᶜ := fun a => Set.ext fun p => p.neg a
    have Hjoin : ∀ s, hat o (o.join s) = ⋃ n, hat o (s n) :=
      fun s => Set.ext fun p => by rw [Set.mem_iUnion]; exact p.join s
    refine ⟨{ toFun := fun h => ⟨fun x => ⟨fun a => x ∈ h.val a,
                (Iff.of_eq (congrArg (x ∈ ·) h.zero)).mp,
                fun a => Iff.of_eq (congrArg (x ∈ ·) (h.neg a)),
                fun s => (Iff.of_eq (congrArg (x ∈ ·) (h.join s))).trans Set.mem_iUnion⟩,
              measurable_generateFrom (by
                rintro _ ⟨a, rfl⟩
                exact h.meas a)⟩
              invFun := fun f => ⟨fun a => f.val ⁻¹' hat o a, fun a => f.property (HM a),
                by rw [H0, Set.preimage_empty],
                fun a => by rw [Hneg, Set.preimage_compl],
                fun s => by rw [Hjoin, Set.preimage_iUnion]⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }, fun _ _ _ => Iff.rfl⟩
  · intro A o
    have HM : ∀ a, MeasurableSet (hat o a) :=
      fun a => MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩
    have H0 : hat o o.zero = ∅ := Set.ext fun p => iff_of_false p.zero (Set.notMem_empty p)
    have Hneg : ∀ a, hat o (o.neg a) = (hat o a)ᶜ := fun a => Set.ext fun p => p.neg a
    have Hjoin : ∀ s, hat o (o.join s) = ⋃ n, hat o (s n) :=
      fun s => Set.ext fun p => by rw [Set.mem_iUnion]; exact p.join s
    have M : ∀ s : Set (Point o), MeasurableSet s ↔ ∃ a, hat o a = s := by
      intro s
      refine ⟨fun hs => ?_, ?_⟩
      · exact (MeasurableSpace.generateFrom_le (m :=
          { MeasurableSet' := fun s => ∃ a, hat o a = s
            measurableSet_empty := ⟨o.zero, H0⟩
            measurableSet_compl := fun _ ⟨a, ha⟩ => ⟨o.neg a, by rw [Hneg, ha]⟩
            measurableSet_iUnion := fun f hf => ⟨o.join (fun n => (hf n).choose), by
              rw [Hjoin]
              exact Set.iUnion_congr fun n => (hf n).choose_spec⟩ })
          (fun _ ht => ht)) s hs
      · rintro ⟨a, rfl⟩
        exact HM a
    refine ⟨⟨?_, ?_⟩, M⟩
    · intro p q h
      cases p
      cases q
      congr
      funext a
      exact congrArg (fun P : Point (eventsOps (Point o)) => P.val ⟨hat o a, HM a⟩) h
    · intro P
      obtain ⟨Pv, Pz, Pn, Pj⟩ := P
      refine ⟨⟨fun a => Pv ⟨hat o a, HM a⟩, ?_, ?_, ?_⟩, ?_⟩
      · show ¬ Pv ⟨hat o o.zero, HM o.zero⟩
        rw [show (⟨hat o o.zero, HM o.zero⟩ : Events (Point o)) = (eventsOps (Point o)).zero
          from Subtype.ext H0]
        exact Pz
      · intro a
        show Pv ⟨hat o (o.neg a), HM _⟩ ↔ ¬ Pv ⟨hat o a, HM a⟩
        rw [show (⟨hat o (o.neg a), HM _⟩ : Events (Point o))
          = (eventsOps (Point o)).neg ⟨hat o a, HM a⟩ from Subtype.ext (Hneg a)]
        exact Pn _
      · intro s
        show Pv ⟨hat o (o.join s), HM _⟩ ↔ ∃ n, Pv ⟨hat o (s n), HM (s n)⟩
        rw [show (⟨hat o (o.join s), HM _⟩ : Events (Point o))
          = (eventsOps (Point o)).join (fun n => ⟨hat o (s n), HM (s n)⟩) from
          Subtype.ext (Hjoin s)]
        exact Pj _
      · unfold evalPt
        congr 1
        funext s
        obtain ⟨a, ha⟩ := (M s.val).mp s.property
        have es : s = ⟨hat o a, HM a⟩ := Subtype.ext ha.symm
        subst es
        rfl
  · intro X _
    constructor
    · intro s t h
      apply Subtype.ext
      ext x
      exact Iff.of_eq (congrArg (fun S => evalPt x ∈ S) h)
    constructor
    · intro hb
      have hb' : Function.Bijective (evalPt (X := X)) := hb
      have hm : Measurable (evalPt (X := X)) := measurable_generateFrom (by
        rintro _ ⟨s, rfl⟩
        exact s.property)
      let e0 := Equiv.ofBijective _ hb'
      have hinv : Measurable (e0.symm : Point (eventsOps X) → X) := by
        intro s hs
        have hs' : e0.symm ⁻¹' s = hat (eventsOps X) ⟨s, hs⟩ := by
          ext P
          obtain ⟨x, rfl⟩ := hb'.2 P
          show e0.symm (evalPt x) ∈ s ↔ x ∈ s
          rw [show e0.symm (evalPt x) = x from e0.symm_apply_apply x]
        rw [hs']
        exact MeasurableSpace.measurableSet_generateFrom ⟨⟨s, hs⟩, rfl⟩
      exact ⟨{ toEquiv := e0, measurable_toFun := hm, measurable_invFun := hinv }, fun _ => rfl⟩
    · rintro ⟨e, he⟩
      have h1 : (evalPt : X → Point (eventsOps X)) = e := funext fun x => (he x).symm
      show Function.Bijective (evalPt (X := X))
      rw [h1]
      exact e.bijective
