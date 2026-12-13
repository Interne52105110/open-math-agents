import OMAStatements.S_mo_290260
import Mathlib

/-!
Read the coaction as a finitely supported family of homogeneous components.
For each degree use a partition of unity in opposite degrees to lift a single
coordinate. Tensor balancing shows this lift also inverts the map on the left.
-/

open scoped TensorProduct in
open OMA.S_mo_290260 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_290260.main := by
  intro R _ G _ _ B _ _ 𝒜 _
  let E := finsuppScalarRight R R B G
  have single (g : G) (a : B) :
      E (a ⊗ₜ[R] Finsupp.single g (1 : R)) = Finsupp.single g a := by
    apply E.symm.injective
    simp [E]
  have hom (g : G) (b : B) (hb : b ∈ 𝒜 g) :
      coact 𝒜 b = b ⊗ₜ[R] Finsupp.single g (1 : R) := by
    simp only [coact, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hb]
    change (DirectSum.toModule R G (B ⊗[R] (G →₀ R)) _)
      (DirectSum.lof R G (fun i => 𝒜 i) g ⟨b, hb⟩) = _
    simp [DirectSum.toModule_lof]
  constructor
  · intro b
    refine ⟨fun h => ?_, hom 0 b⟩
    have mem : E (coact 𝒜 b) 0 ∈ 𝒜 0 := by
      clear h
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous g x =>
        rw [hom g _ x.2, single]
        by_cases hg : g = 0
        · subst g
          simp
        · simp [hg]
      | add x y hx hy =>
        rw [map_add, map_add, Finsupp.add_apply]
        exact (𝒜 0).add_mem hx hy
    rwa [h, single, Finsupp.single_eq_same] at mem
  intro strong
  choose s hs using strong
  let A := degZeroSubalgebra 𝒜
  let F := galoisMap 𝒜
  have evalF (g : G) (a b : B) (hb : b ∈ 𝒜 g) :
      F (a ⊗ₜ[A] b) = (a * b) ⊗ₜ[R] Finsupp.single g (1 : R) := by
    change mulLeftTensor a (coact 𝒜 b) = _
    rw [hom g b hb]
    simp [mulLeftTensor]
  let L : (G →₀ B) →ₗ[A] (B ⊗[A] B) :=
    Finsupp.lsum A fun g => ∑ p ∈ s g,
      ((TensorProduct.mk A B B).flip p.2).comp (LinearMap.mulRight A p.1)
  have liftOne (g : G) (a : B) :
      L (Finsupp.single g a) = ∑ p ∈ s g, (a * p.1) ⊗ₜ[A] p.2 := by
    unfold L
    rw [Finsupp.lsum_single]
    exact LinearMap.sum_apply (s g) (fun p =>
      ((TensorProduct.mk A B B).flip p.2).comp (LinearMap.mulRight A p.1)) a
  constructor
  · have left (t : B ⊗[A] B) : L (E (F t)) = t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | tmul a b =>
        induction b using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | add x y hx hy => rw [tmul_add, map_add, map_add, map_add, hx, hy]
        | @homogeneous g x =>
          rw [evalF g _ _ x.2, single, liftOne]
          calc
            _ = ∑ p ∈ s g, a ⊗ₜ[A] ((x : B) * (p.1 * p.2)) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hx : (x : B) * p.1 ∈ 𝒜 0 := by
                simpa using SetLike.GradedMul.mul_mem x.2 ((hs g).1 p hp).1
              let c : A := ⟨(x : B) * p.1, hx⟩
              rw [mul_assoc a, mul_comm a, ← mul_assoc (x : B)]
              exact TensorProduct.smul_tmul c a p.2
            _ = _ := by rw [← tmul_sum, ← Finset.mul_sum, (hs g).2, mul_one]
    exact (show Function.LeftInverse (fun z => L (E z)) F from left).injective
  · have right (v : G →₀ B) : F (L v) = E.symm v := by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | single g a =>
        rw [liftOne, map_sum, ← single g a, E.symm_apply_apply]
        calc
          _ = ∑ p ∈ s g, (a * (p.1 * p.2)) ⊗ₜ[R] Finsupp.single g (1 : R) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [evalF g _ _ ((hs g).1 p hp).2, mul_assoc]
          _ = _ := by rw [← sum_tmul, ← Finset.mul_sum, (hs g).2, mul_one]
    exact fun z => ⟨L (E z), (right _).trans (E.symm_apply_apply z)⟩
