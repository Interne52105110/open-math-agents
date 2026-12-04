import OMAStatements.S_mo_250809
import Mathlib

/-!
Word maps commute with group homomorphisms and are continuous on the completion. Since the
image of the eta map is dense, every word value in the completion lies in the closed subgroup
K, which gives the first equality. A continuous automorphism maps word values to word values,
so it maps the closure of the subgroup they generate into itself; applying this to its
inverse gives equality.
-/

open OMA.S_mo_250809 ProfiniteGrp.ProfiniteCompletion in
theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G words
  have hA1 : ∀ (x : ℕ → G) (w : List (ℕ × Bool)),
      (eta G).hom (evalWord x w) = evalWord (fun n => (eta G).hom (x n)) w := by
    intro x w
    induction w with
    | nil => simp [evalWord]
    | cons a t ih =>
      obtain ⟨i, b⟩ := a
      cases b <;> simp [evalWord, ih]
  have hA2 : ∀ (φ : completion G →* completion G) (x : ℕ → completion G)
      (w : List (ℕ × Bool)), φ (evalWord x w) = evalWord (fun n => φ (x n)) w := by
    intro φ x w
    induction w with
    | nil => simp [evalWord]
    | cons a t ih =>
      obtain ⟨i, b⟩ := a
      cases b <;> simp [evalWord, ih]
  have hB : ∀ w : List (ℕ × Bool),
      Continuous fun x : ℕ → completion G => evalWord x w := by
    intro w
    induction w with
    | nil => exact continuous_const
    | cons a t ih =>
      obtain ⟨i, b⟩ := a
      cases b
      · simp only [evalWord, Bool.false_eq_true, ↓reduceIte]
        exact (continuous_apply i).mul ih
      · simp only [evalWord, ↓reduceIte]
        exact (continuous_apply i).inv.mul ih
  have hKc : IsClosed ((completedVerbal G words : Subgroup (completion G)) : Set (completion G)) :=
    Subgroup.isClosed_topologicalClosure _
  have hdense : DenseRange (fun (y : ℕ → G) (n : ℕ) => etaFn G (y n)) :=
    DenseRange.piMap (fun _ => denseRange G)
  have hW : (wordValues words : Set (completion G)) ⊆ (completedVerbal G words : Set (completion G)) := by
    rintro g ⟨w, hw, x, rfl⟩
    refine hdense.induction_on (p := fun x => evalWord x w ∈ completedVerbal G words) x ?_ ?_
    · exact hKc.preimage (hB w)
    · intro y
      show evalWord (fun n => (eta G).hom (y n)) w ∈ _
      rw [← hA1 y w]
      exact Subgroup.le_topologicalClosure _
        (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨w, hw, y, rfl⟩))
  have hD : completedVerbal G words =
      (Subgroup.closure (wordValues words : Set (completion G))).topologicalClosure := by
    apply le_antisymm
    · apply Subgroup.topologicalClosure_mono
      rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro g ⟨w, hw, y, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, hA1 y w]
      exact Subgroup.subset_closure ⟨w, hw, _, rfl⟩
    · exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr hW)
        (Subgroup.isClosed_topologicalClosure _)
  refine ⟨hD, ?_⟩
  have hmap : ∀ e : completion G ≃* completion G, Continuous e →
      (completedVerbal G words).map e.toMonoidHom ≤ completedVerbal G words := by
    intro e he
    rw [hD]
    have hH : ((Subgroup.closure (wordValues words : Set (completion G))).map e.toMonoidHom
        : Set (completion G)) ⊆ Subgroup.closure (wordValues words : Set (completion G)) := by
      rw [SetLike.coe_subset_coe,Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro g ⟨w, hw, y, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, hA2 e.toMonoidHom y w]
      exact Subgroup.subset_closure ⟨w, hw, _, rfl⟩
    rw [Subgroup.coe_map] at hH
    rintro _ ⟨k, hk, rfl⟩
    rw [Subgroup.topologicalClosure_coe] at hk
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
    have h2 := image_closure_subset_closure_image (f := e.toMonoidHom) he ⟨k, hk, rfl⟩
    exact closure_mono hH h2
  intro e he he'
  apply le_antisymm (hmap e he)
  intro k hk
  have hs : e.symm k ∈ completedVerbal G words :=
    hmap e.symm he' (Subgroup.mem_map_of_mem _ hk)
  exact Subgroup.mem_map.mpr ⟨e.symm k, hs, e.apply_symm_apply k⟩
