import OMAStatements.S_mo_425664
import Mathlib

/-!
Read off the original pair away from the collapsed base of the suspension.
This proves diagonal injectivity on each interior slice and detects a missing mixed slice.
-/

open OMA.S_mo_425664 in
theorem OMA.solution : type_of% @OMA.S_mo_425664.main := by
  classical
  have detect (J : IntervalData) (X : PointedType) :
      ∃ f : SuspCarrier J X → Option (J.I × X.carrier),
        ∀ p, f (Quot.mk (SuspRel J X) p) = if IsSuspBase J X p then none else some p := by
    refine ⟨Quot.lift (fun p => if IsSuspBase J X p then none else some p) ?_, fun _ => rfl⟩
    rintro p q (rfl | ⟨hp,hq⟩)
    · rfl
    · simp [hp,hq]
  have diag (J : IntervalData) (X : PointedType) (k : ℕ) :
      ∃ σ : PointedMap (ReducedSusp J (ConfStar X k)) (ConfStar (ReducedSusp J X) k),
        ∀ (t : J.I) (xs : (ConfStar X k).carrier),
          (σ.toFun (Quot.mk (SuspRel J (ConfStar X k)) (t, xs))).val =
            suspDiagRaw J X k (t, xs) := by
    obtain ⟨f,hf⟩ := detect J X
    have base (p : J.I × (ConfStar X k).carrier) (h : IsSuspBase J (ConfStar X k) p)
        (i : Fin k) : suspDiagRaw J X k p i = suspPt J X := by
      apply Quot.sound
      refine Or.inr ⟨?_, Or.inl rfl⟩
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (congrArg (fun z : (ConfStar X k).carrier => z.val i) h))
    let d : J.I × (ConfStar X k).carrier → (ConfStar (ReducedSusp J X) k).carrier :=
      fun p => ⟨suspDiagRaw J X k p, by
        by_cases h : IsSuspBase J (ConfStar X k) p
        · exact Or.inr (base p h)
        have ht : p.1 ≠ J.i0 ∧ p.1 ≠ J.i1 ∧ p.2 ≠ (ConfStar X k).pt := by
          unfold IsSuspBase at h
          tauto
        rcases p.2.property with inj | allpt
        · left
          intro i j e
          apply inj
          have he := congrArg f e
          unfold suspDiagRaw at he
          rw [hf, hf] at he
          simp [IsSuspBase, ht.1, ht.2.1] at he
          split_ifs at he <;> grind
        · exact (ht.2.2 (Subtype.ext (funext allpt))).elim⟩
    have resp : ∀ p q, SuspRel J (ConfStar X k) p q → d p = d q := by
      rintro p q (rfl | ⟨hp,hq⟩)
      · rfl
      · exact Subtype.ext (funext fun i => (base p hp i).trans (base q hq i).symm)
    exact ⟨⟨Quot.lift d resp, Subtype.ext (funext (base (J.i0, (ConfStar X k).pt) (Or.inl rfl)))⟩,
      fun _ _ => rfl⟩
  have one (X : PointedType) : PointedIso (ConfStar X 1) X := by
    refine ⟨⟨fun x => x.val 0, rfl⟩,
      ⟨fun x => ⟨fun _ => x, Or.inl fun i j _ => Subsingleton.elim i j⟩, rfl⟩, ?_, fun _ => rfl⟩
    intro x
    exact Subtype.ext (funext fun i => congrArg x.val (Subsingleton.elim 0 i))
  refine ⟨diag, ?_, one, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro J X k
    exact ⟨⟨fun n => ConfStar (iterSusp J n X) k,
      fun _ => ⟨fun _ => (ConfStar _ k).pt, rfl⟩⟩, fun _ => rfl⟩
  · intro Y
    obtain ⟨f,g,h,k⟩ := one (withDisjointPt Y)
    let a : Option Y → Option (ClassicalConf Y 1) :=
      Option.map fun y => ⟨fun _ => y, fun i j _ => Subsingleton.elim i j⟩
    let b : Option (ClassicalConf Y 1) → Option Y := Option.map fun x => x.val 0
    have ba (x : Option Y) : b (a x) = x := by cases x <;> rfl
    have ab (x : Option (ClassicalConf Y 1)) : a (b x) = x := by
      cases x with
      | none => rfl
      | some x => exact congrArg some (Subtype.ext (funext fun i =>
          congrArg x.val (Subsingleton.elim 0 i)))
    refine ⟨⟨fun x => a (f.toFun x), congrArg a f.map_pt⟩,
      ⟨fun x => g.toFun (b x), g.map_pt⟩, ?_, ?_⟩
    · exact fun x => (congrArg g.toFun (ba (f.toFun x))).trans (h x)
    · exact fun x => (congrArg a (k (b x))).trans (ab x)
  · refine ⟨⟨(![none, some ()] : Fin 2 → Option Unit), Or.inl ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · intro h
      have he := congrArg (fun z : (ConfStar (withDisjointPt Unit) 2).carrier =>
        z.val 1) h
      exact (by decide : some () ≠ none) he
  · intro x
    exact (by decide : (0 : Fin 2) ≠ 1) (x.property 0 1 (Subsingleton.elim _ _))
  · obtain ⟨σ,hσ⟩ := diag I4 S0 2
    obtain ⟨f,hf⟩ := detect I4 S0
    let a : Fin 2 → SuspCarrier I4 S0 := fun i =>
      Quot.mk (SuspRel I4 S0) ((⟨i.val + 1, by omega⟩ : Fin 4), true)
    have ha (i : Fin 2) : f (a i) = some ((⟨i.val + 1, by omega⟩ : Fin 4), true) := by
      unfold a
      rw [hf]
      fin_cases i <;> simp [IsSuspBase, I4, S0]
    refine ⟨σ, ⟨a, Or.inl ?_⟩, hσ, ?_⟩
    · intro i j e
      have h := congrArg f e
      rw [ha,ha] at h
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val (congrArg Prod.fst (Option.some.inj h))))
    · apply Quot.ind
      rintro ⟨t,x⟩ e
      have eq : suspDiagRaw I4 S0 2 (t,x) = a :=
        (hσ t x).symm.trans (congrArg Subtype.val e)
      have val (i : Fin 2) : (t : Fin 4).val = i.val + 1 := by
        have h := congrArg f (congrFun eq i)
        unfold suspDiagRaw at h
        rw [hf,ha] at h
        split at h
        · contradiction
        · exact congrArg (fun p : Fin 4 × Bool => p.1.val) (Option.some.inj h)
      have h0 := val 0
      have h1 := val 1
      omega
