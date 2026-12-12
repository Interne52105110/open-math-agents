import OMAStatements.S_mo_299416
import Mathlib

/-!
Restriction is contractive, and Hahn–Banach supplies lifts of equal norm.
These bounds make the quotient equivalence isometric.
-/

open OMA.S_mo_299416 in
theorem OMA.solution : type_of% @OMA.S_mo_299416.main := by
  intro X _ _ Y
  let r := restrictDual Y
  have bound (f : StrongDual ℂ X) : ‖r f‖ ≤ ‖f‖ :=
    (r f).opNorm_le_bound (norm_nonneg _) fun y => f.le_opNorm (y : X)
  have extn (g : StrongDual ℂ Y) : ∃ f, r f = g ∧ ‖f‖ = ‖g‖ := by
    obtain ⟨f,hf,hn⟩ := exists_extension_norm_eq Y g
    exact ⟨f, ContinuousLinearMap.ext hf, hn⟩
  have sur : Function.Surjective r := fun g => (extn g).imp fun _ h => h.1
  have hk : LinearMap.ker r = annihilator Y := by
    ext f
    rw [LinearMap.mem_ker]
    exact ⟨fun h y => DFunLike.congr_fun h y, fun h => ContinuousLinearMap.ext h⟩
  refine ⟨?_, sur, hk, ?_⟩
  · rw [← hk]
    have hLip : LipschitzWith 1 r := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact bound _
    exact isClosed_eq hLip.continuous continuous_const
  rw [← hk]
  let e := r.quotKerEquivOfSurjective sur
  have he (f : StrongDual ℂ X) : e (Submodule.Quotient.mk f) = r f :=
    r.quotKerEquivOfSurjective_apply_mk sur f
  have hn (x : StrongDual ℂ X ⧸ LinearMap.ker r) : ‖e x‖ = ‖x‖ := by
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro δ hδ
      obtain ⟨f, hf, hlt⟩ := Submodule.Quotient.norm_mk_lt x hδ
      rw [← hf, he, hf]
      exact (bound f).trans hlt.le
    · obtain ⟨f,hf,hg⟩ := extn (e x)
      have hx := e.injective ((he f).trans hf)
      exact le_trans (le_of_eq (congrArg norm hx.symm)) ((Submodule.Quotient.norm_mk_le (LinearMap.ker r) f).trans hg.le)
  exact ⟨{ toLinearEquiv := e, norm_map' := hn }, he⟩
