import OMAStatements.S_mo_203781
import Mathlib

/-!
The frame rule is a computation in a group: `F i * g i j = F j` gives
`p (F j) = p (F i) * p (g i j)`, which determines the transition, and it gives
`g i j * g j k = g i k`, which is the cocycle identity. For matrices take the map induced by the
ring homomorphism on general linear groups, and conjugation by the inverse of `a`. For the cover
take `V (i, j) = U i ∩ σ ⁻¹' U j`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203781.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ p
    unfold OMA.S_mo_203781.FrameRule
    intro ι F a g hg t
    refine ⟨fun i j b => ?_, fun i j k => ?_⟩
    · have hF : p (F j) = p (F i) * p (g i j) := by rw [← map_mul, hg]
      constructor
      · intro h
        show b = (a i)⁻¹ * p (g i j) * a j
        rw [eq_inv_mul_of_mul_eq h, hF]
        group
      · rintro rfl
        show p (F i) * a i * ((a i)⁻¹ * p (g i j) * a j) = p (F j) * a j
        rw [hF]
        group
    · have hgg : g i j * g j k = g i k := by
        apply mul_left_cancel (a := F i)
        rw [← mul_assoc, hg, hg, hg]
      show (a i)⁻¹ * p (g i j) * a j * ((a j)⁻¹ * p (g j k) * a k) = (a i)⁻¹ * p (g i k) * a k
      rw [← hgg, map_mul]
      group
  · intro R S _ _ n _ _ s
    refine ⟨Matrix.GeneralLinearGroup.map (n := n) s, ?_, fun g i j => rfl,
      fun a => ⟨MulAut.conj a⁻¹, fun g => by rw [MulAut.conj_apply, inv_inv]⟩⟩
    generalize Matrix.GeneralLinearGroup.map (n := n) s = p
    unfold OMA.S_mo_203781.FrameRule
    intro ι F a g hg t
    refine ⟨fun i j b => ?_, fun i j k => ?_⟩
    · have hF : p (F j) = p (F i) * p (g i j) := by rw [← map_mul, hg]
      constructor
      · intro h
        show b = (a i)⁻¹ * p (g i j) * a j
        rw [eq_inv_mul_of_mul_eq h, hF]
        group
      · rintro rfl
        show p (F i) * a i * ((a i)⁻¹ * p (g i j) * a j) = p (F j) * a j
        rw [hF]
        group
    · have hgg : g i j * g j k = g i k := by
        apply mul_left_cancel (a := F i)
        rw [← mul_assoc, hg, hg, hg]
      show (a i)⁻¹ * p (g i j) * a j * ((a j)⁻¹ * p (g j k) * a k) = (a i)⁻¹ * p (g i k) * a k
      rw [← hgg, map_mul]
      group
  · intro X ι _ σ hσ hinv U hU hcov
    refine ⟨fun q => U q.1 ∩ σ ⁻¹' U q.2,
      fun q => ⟨(hU q.1).inter ((hU q.2).preimage hσ), Set.inter_subset_left⟩,
      fun x => ?_, fun q => ?_⟩
    · obtain ⟨i, hi⟩ := hcov x
      obtain ⟨j, hj⟩ := hcov (σ x)
      exact ⟨(i, j), hi, hj⟩
    · ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Prod.fst_swap, Prod.snd_swap, hinv x]
      exact and_comm
