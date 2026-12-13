import OMAStatements.S_mo_364843
import Mathlib

/-!
Evaluation at embeddings gives an algebra homomorphism. Products of
normalized differences interpolate the individual coordinate vectors.
Separability identifies the dimension of the source with the number
of coordinates, so surjectivity suffices.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_364843.main := by
  classical
  intro F K L _ _ _ _ _ _ _ _
  let e (i : K →ₐ[F] L) : L ⊗[F] K →ₐ[L] L :=
    Algebra.TensorProduct.lift (AlgHom.id L L) i (fun _ _ => Commute.all _ _)
  let f : L ⊗[F] K →ₐ[L] ((K →ₐ[F] L) → L) := AlgHom.pi e
  have sep (i j : K →ₐ[F] L) :
      ∃ z : L ⊗[F] K, e i z = 1 ∧ (j ≠ i → e j z = 0) := by
    by_cases h : j = i
    · exact ⟨1, map_one _, fun h' => (h' h).elim⟩
    obtain ⟨x, hx⟩ : ∃ x : K, i x ≠ j x := by
      by_contra! he
      exact h (AlgHom.ext fun x => (he x).symm)
    have ev (k : K →ₐ[F] L) : e k (1 ⊗ₜ[F] x) = k x := by
      simp [e, Algebra.TensorProduct.lift_tmul]
    refine ⟨(i x - j x)⁻¹ • ((1 ⊗ₜ[F] x) - algebraMap L (L ⊗[F] K) (j x)), ?_, ?_⟩
    · rw [map_smul, map_sub, ev, AlgHom.commutes,
        show algebraMap L L (j x) = j x from rfl, smul_eq_mul,
        inv_mul_cancel₀ (sub_ne_zero.mpr hx)]
    · intro _
      rw [map_smul, map_sub, ev, AlgHom.commutes,
        show algebraMap L L (j x) = j x from rfl, sub_self, smul_zero]
  choose z hz using sep
  let d (i : K →ₐ[F] L) := ∏ j, z i j
  have diag (i : K →ₐ[F] L) : e i (d i) = 1 := by
    unfold d
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ => (hz i j).1
  have off (i j : K →ₐ[F] L) (h : i ≠ j) : e j (d i) = 0 := by
    unfold d
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hz i j).2 h.symm)
  have sur : Function.Surjective f := by
    intro g
    refine ⟨∑ i, g i • d i, ?_⟩
    funext j
    change e j (∑ i, g i • d i) = g j
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, diag, smul_eq_mul, mul_one]
    · intro i _ h
      rw [map_smul, off i j h, smul_zero]
    · exact fun h => (h (Finset.mem_univ j)).elim
  have dim : Module.finrank L (L ⊗[F] K) = Module.finrank L ((K →ₐ[F] L) → L) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, AlgHom.card]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) dim).mpr sur
  exact ⟨AlgEquiv.ofBijective f ⟨inj, sur⟩⟩
