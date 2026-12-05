import OMAStatements.S_mo_152285
import Mathlib

/-!
The relation (i' below i when dM of the i-th basis vector has a nonzero i'-coordinate) is
well-founded since it decreases the rank of M. By well-founded recursion define a rank on the
generators of M[1] exceeding the N-ranks of the coordinates of f of the generator and the ranks
of the coordinates of its differential. Together with the rank of N it makes the cone semi-free.
-/

theorem OMA.solution : type_of% @OMA.S_mo_152285.main := by
  intro R _ A I J s t dM dN f _ _ _ _ _ hM hN
  classical
  obtain ⟨rankM, hM⟩ := hM
  obtain ⟨rankN, hN⟩ := hN
  have wf : WellFounded (fun i' i : I => dM (Finsupp.single i 1) i' ≠ 0) :=
    Subrelation.wf (fun h => hM _ _ h) (InvImage.wf rankM wellFounded_lt)
  obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ : I → ℕ, (∀ i j, f (Finsupp.single i 1) j ≠ 0 → rankN j < ρ i) ∧
      (∀ i i', dM (Finsupp.single i 1) i' ≠ 0 → ρ i' < ρ i) := by
    let F : ∀ i : I, (∀ i' : I, dM (Finsupp.single i 1) i' ≠ 0 → ℕ) → ℕ := fun i rec =>
      (f (Finsupp.single i 1)).support.sup rankN +
        (dM (Finsupp.single i 1)).support.attach.sup
          (fun i' => rec i'.1 (Finsupp.mem_support_iff.mp i'.2)) + 1
    refine ⟨WellFounded.fix (C := fun _ => ℕ) wf F, fun i j hj => ?_, fun i i' hi => ?_⟩
    · rw [WellFounded.fix_eq]
      have h3 : rankN j ≤ (f (Finsupp.single i 1)).support.sup rankN :=
        Finset.le_sup (Finsupp.mem_support_iff.mpr hj)
      show rankN j < (f (Finsupp.single i 1)).support.sup rankN + _ + 1
      omega
    · conv_rhs => rw [WellFounded.fix_eq]
      have h3 : WellFounded.fix (C := fun _ => ℕ) wf F i' ≤
          (dM (Finsupp.single i 1)).support.attach.sup
            (fun x => WellFounded.fix (C := fun _ => ℕ) wf F x.1) :=
        Finset.le_sup (f := fun x => WellFounded.fix (C := fun _ => ℕ) wf F x.1)
          (Finset.mem_attach _ ⟨i', Finsupp.mem_support_iff.mpr hi⟩)
      show _ < _ + (dM (Finsupp.single i 1)).support.attach.sup
          (fun x => WellFounded.fix (C := fun _ => ℕ) wf F x.1) + 1
      omega
  refine ⟨Sum.elim ρ rankN, ?_⟩
  rintro (i | i) (j | j) h
  · simp only [OMA.S_mo_152285.coneCol, Finsupp.sumElim_inl, Finsupp.neg_apply,
      neg_ne_zero] at h
    exact hρ2 i j h
  · simp only [OMA.S_mo_152285.coneCol, Finsupp.sumElim_inr] at h
    exact hρ1 i j h
  · simp [OMA.S_mo_152285.coneCol] at h
  · simp only [OMA.S_mo_152285.coneCol, Finsupp.sumElim_inr] at h
    exact hN i j h
