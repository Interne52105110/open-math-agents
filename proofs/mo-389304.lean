import OMAStatements.S_mo_389304
import Mathlib

/-!
Every orbit is bounded by `M * ‖x‖`, so the supremum defining the orbit norm is a genuine
supremum of a bounded family: each property follows from `le_ciSup` and `ciSup_le`, with the
semigroup law for contractivity and `Real.mul_iSup_of_nonneg` for homogeneity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389304.main := by
  intro X _ _ _ T M h0 hsg _ hM
  have hb : ∀ x t, ‖T t x‖ ≤ M * ‖x‖ := fun x t =>
    ((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg x))
  have hbdd : ∀ x, BddAbove (Set.range fun t => ‖T t x‖) := fun x =>
    ⟨M * ‖x‖, by rintro _ ⟨t, rfl⟩; exact hb x t⟩
  have hle : ∀ x t, ‖T t x‖ ≤ OMA.S_mo_389304.orbitNorm T x := fun x t =>
    le_ciSup (hbdd x) t
  have hsup : ∀ x (c : ℝ), (∀ t, ‖T t x‖ ≤ c) → OMA.S_mo_389304.orbitNorm T x ≤ c :=
    fun _ _ h => ciSup_le h
  refine ⟨fun x => ⟨?_, hsup x _ (hb x)⟩, fun x y => hsup _ _ (fun t => ?_), fun a x => ?_,
    fun t x => hsup _ _ (fun s => ?_),
    fun p hp1 hp2 x => hsup _ _ (fun t => (hp1 _).trans (hp2 t x))⟩
  · have := hle x 0
    rwa [h0, ContinuousLinearMap.id_apply] at this
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hle x t) (hle y t))
  · unfold OMA.S_mo_389304.orbitNorm
    simp_rw [map_smul, norm_smul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg a) _).symm
  · rw [← ContinuousLinearMap.comp_apply, ← hsg]
    exact hle x (s + t)
