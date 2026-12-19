import OMAStatements.S_mo_509544
import Mathlib

/-!
Induct on the faces. Correct the previous extension by pulling back the
discrepancy on the new face along the projection setting one coordinate to zero.
The discrepancy vanishes on all previous faces.
-/

open OMA.S_mo_509544 in
theorem OMA.solution : type_of% @OMA.S_mo_509544.main := by
  intro n U hU f
  constructor
  · intro H x _
    have aux (s : Finset (Fin n)) :
        ∃ (V : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
          IsOpen V ∧ x.val ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) g V ∧
          ∀ y : (U ∩ boundary n : Set (Fin n → ℝ)), y.val ∈ V →
            (∃ i ∈ s, y.val i = 0) → g y.val = f y := by
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨Set.univ, fun _ => 0, isOpen_univ, Set.mem_univ _, contDiffOn_const,
          fun _ _ h => by simp at h⟩
      | @insert i s _ ih =>
        obtain ⟨V, g, oV, xV, dg, eg⟩ := ih
        by_cases hx : x.val i = 0
        · obtain ⟨j, hj⟩ := x.property.2
          obtain ⟨W, h, oW, xW, dh, eh⟩ := H i x ⟨hj.1, hx⟩
          let P := fun (z : Fin n → ℝ) (k : Fin n) => if k = i then (0 : ℝ) else z k
          have dP : ContDiff ℝ (⊤ : ℕ∞) P := by
            apply contDiff_pi.mpr
            intro k
            by_cases hk : k = i
            · simp only [P, if_pos hk]
              exact contDiff_const
            · simp only [P, if_neg hk]
              fun_prop
          have fixP (z : Fin n → ℝ) (hz : z i = 0) : P z = z := by
            funext k
            unfold P
            split
            · subst k
              exact hz.symm
            · rfl
          refine ⟨V ∩ P ⁻¹' (U ∩ (V ∩ W)), fun z => g z + (h (P z) - g (P z)),
            oV.inter ((hU.inter (oV.inter oW)).preimage dP.continuous),
            ⟨xV, ?_⟩, ?_, ?_⟩
          · change P x.val ∈ U ∩ (V ∩ W)
            rw [fixP _ hx]
            exact ⟨x.property.1, xV, xW⟩
          · exact (dg.mono Set.inter_subset_left).add
              ((dh.comp dP.contDiffOn (fun _ hz => hz.2.2.2)).sub
                (dg.comp dP.contDiffOn (fun _ hz => hz.2.2.1)))
          · rintro y hy ⟨k, hk, hzero⟩
            obtain ⟨l, hl⟩ := y.property.2
            rcases Finset.mem_insert.mp hk with rfl | hk
            · have e := hy.2
              change P y.val ∈ U ∩ (V ∩ W) at e
              change g y.val + (h (P y.val) - g (P y.val)) = f y
              rw [fixP _ hzero] at e ⊢
              rw [eh y e.2.2 ⟨hl.1, hzero⟩]
              ring
            · have hf : P y.val ∈ face n i := by
                refine ⟨fun a => ?_, by simp [P]⟩
                change 0 ≤ if a = i then (0 : ℝ) else y.val a
                split
                · exact le_rfl
                · exact hl.1 a
              let z : (U ∩ boundary n : Set (Fin n → ℝ)) :=
                ⟨P y.val, hy.2.1, i, hf⟩
              have ez : z.val k = 0 := by simp [z, P, hzero]
              change g y.val + (h z.val - g z.val) = _
              rw [eg y hy.1 ⟨k, hk, hzero⟩, eh z hy.2.2.2 hf,
                eg z hy.2.2.1 ⟨k, hk, ez⟩, sub_self, add_zero]
        · refine ⟨V ∩ {z | z i ≠ 0}, g,
            oV.inter (isOpen_ne.preimage (continuous_apply i)), ⟨xV, hx⟩,
            dg.mono Set.inter_subset_left, ?_⟩
          rintro y hy ⟨k, hk, hz⟩
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact (hy.2 hz).elim
          · exact eg y hy.1 ⟨k, hk, hz⟩
    obtain ⟨V, g, oV, xV, dg, eg⟩ := aux Finset.univ
    refine ⟨V, g, oV, xV, dg, ?_⟩
    intro y hy _
    obtain ⟨i, hi⟩ := y.property.2
    exact eg y hy ⟨i, Finset.mem_univ _, hi.2⟩
  · intro H i x _
    obtain ⟨V, g, oV, xV, dg, eg⟩ := H x (Set.mem_univ _)
    exact ⟨V, g, oV, xV, dg, fun y hy _ => eg y hy (Set.mem_univ _)⟩
