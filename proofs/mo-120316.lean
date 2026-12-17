import OMAStatements.S_mo_120316
import Mathlib

/-!
Change the first term of the constant real line sequence to a point.
Topological convergence persists, but injectivity of the first derivative fails.
-/

open Filter Manifold OMA.S_mo_120316 in
open scoped ContDiff Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120316.main) := by
  rintro ⟨t, ht⟩
  let flat (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] : PointedRiemannian :=
    { model := E
      carrier := E
      point := 0
      metric := { riemannianMetricVectorSpace E with
        contMDiff := (riemannianMetricVectorSpace E).contMDiff.of_le le_top }
      intrinsic := by
        exact (inferInstance : IsRiemannianManifold 𝓘(ℝ, E) E) }
  let M := flat ℝ
  let P := flat (EuclideanSpace ℝ (Fin 0))
  let seq : ℕ → PointedRiemannian := fun n => if n = 0 then P else M
  have hc : Tendsto seq atTop (𝓝 M) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (if_neg hn.ne').symm
  obtain ⟨f, hf, _⟩ := (ht seq M).mpr hc 1 one_pos
  have hi := (hf 0).2.2.2 M.point (by
    simp [ball])
  have he := hi (a₁ := (0 : ℝ)) (a₂ := (1 : ℝ)) (by
    change (_ : EuclideanSpace ℝ (Fin 0)) = _
    exact Subsingleton.elim _ _)
  exact zero_ne_one (α := ℝ) he
