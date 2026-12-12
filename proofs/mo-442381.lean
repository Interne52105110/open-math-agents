import OMAStatements.S_mo_442381
import Mathlib

/-!
Disproof: the complement of `ℝP²` is the image under the (continuous) quotient map of the
set of nonzero vectors with positive last coordinate (a vector with negative last coordinate
is equivalent to its negative). That set is connected, since its image in `ℝ⁴` is an open
half-space, which is convex. Hence the complement is connected.
-/

open OMA.S_mo_442381 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442381.main) := by
  intro h
  apply h
  let S : Set {v : Fin 4 → ℝ // v ≠ 0} := {x | 0 < x.val 3}
  have hT : Convex ℝ {v : Fin 4 → ℝ | 0 < v 3} :=
    convex_halfSpace_gt (f := fun v : Fin 4 → ℝ => v 3) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have himg : Subtype.val '' S = {v : Fin 4 → ℝ | 0 < v 3} := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hv
      refine ⟨⟨v, fun h0 => ?_⟩, hv, rfl⟩
      rw [h0] at hv
      simp at hv
  have hS : IsConnected S := by
    refine ⟨⟨⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 3)⟩, ?_⟩, ?_⟩
    · show (0 : ℝ) < 1
      exact one_pos
    · have hpre : IsPreconnected (Subtype.val '' S) := by
        rw [himg]
        exact hT.isPreconnected
      exact Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp hpre
  have heq : (RP2Subᶜ : Set RP3) = Quotient.mk projSetoid '' S := by
    ext p
    refine Quotient.inductionOn p fun x => ?_
    constructor
    · intro hp
      rcases lt_trichotomy (x.val 3) 0 with hlt | heq0 | hgt
      · let y : {v : Fin 4 → ℝ // v ≠ 0} := ⟨-x.val, neg_ne_zero.2 x.2⟩
        have hrel : ∃ c : ℝ, c ≠ 0 ∧ y.val = c • x.val :=
          ⟨-1, by norm_num, (neg_one_smul ℝ x.val).symm⟩
        have hy : 0 < y.val 3 := by
          show 0 < -(x.val 3)
          linarith
        exact ⟨y, hy, Quotient.sound hrel⟩
      · exact (hp ⟨x, heq0, rfl⟩).elim
      · exact ⟨x, hgt, rfl⟩
    · rintro ⟨y, hy, hyx⟩ ⟨z, hz3, hz⟩
      obtain ⟨c, _, hc⟩ :=
        (Quotient.exact (hyx.trans hz) : ∃ c : ℝ, c ≠ 0 ∧ y.val = c • z.val)
      have h3 := congrFun hc 3
      rw [Pi.smul_apply, smul_eq_mul, hz3, mul_zero] at h3
      have hy' : 0 < y.val 3 := hy
      rw [h3] at hy'
      exact lt_irrefl 0 hy'
  rw [heq]
  exact hS.image _ continuous_quotient_mk'.continuousOn
