import OMAStatements.S_mo_237837
import Mathlib

/-!
The unilateral shift is an isometry. The segment to the shift avoids
zero by induction on coordinates. The segment from the shift to the
first basis vector avoids zero by inspection of its first coordinate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237837.main := by
  let E : Type := lp (fun _ : ℕ => ℂ) 2
  let U := {x : E // x ≠ 0}
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  let S : E → E := fun x => ⟨fun i => Nat.casesOn (motive := fun _ => ℂ) i 0 (fun n => x n), by
    apply (memℓp_gen_iff hp).mpr
    rw [← summable_nat_add_iff 1]
    exact (lp.hasSum_norm hp x).summable⟩
  have s0 (x : E) : S x 0 = 0 := rfl
  have ss (x : E) (i : ℕ) : S x (i+1) = x i := rfl
  have iso : Isometry S := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp,
      ((lp.hasSum_norm hp (S x - S y)).summable).tsum_eq_zero_add]
    have hz : (S x - S y) 0 = (0 : ℂ) := sub_zero (0 : ℂ)
    rw [hz, norm_zero, Real.zero_rpow hp.ne', zero_add]
    rfl
  have sn (x : U) : S x.val ≠ 0 := by
    intro he
    apply x.property
    apply lp.ext
    funext i
    exact congrArg (fun z : E => z (i+1)) he
  let g : C(U, U) := ⟨fun x => ⟨S x.val, sn x⟩,
    (iso.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let e : E := lp.single (E := fun _ : ℕ => ℂ) 2 0 1
  have e0 : e 0 = 1 := lp.single_apply_self _ _ _
  have en : e ≠ 0 := fun h => one_ne_zero (e0.symm.trans
    (congrArg (fun z : E => z 0) h))
  have line (f k : C(U, U))
      (h : ∀ (x : U) (t : ℂ), (1 - t) • (f x).val + t • (k x).val ≠ (0 : E)) :
      f.Homotopic k := by
    refine ⟨{ toFun := fun p => ⟨_, h p.2 (p.1.val : ℂ)⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · apply Continuous.subtype_mk
      have ht : Continuous (fun p : unitInterval × U => (p.1.val : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have hv : Continuous (fun x : U => (x.val : E)) := continuous_subtype_val
      exact ((continuous_const.sub ht).smul (hv.comp (f.continuous.comp continuous_snd))).add
        (ht.smul (hv.comp (k.continuous.comp continuous_snd)))
    · intro x
      apply Subtype.ext
      simp
    · intro x
      apply Subtype.ext
      simp
  apply (contractible_iff_id_nullhomotopic U).mpr
  refine ⟨⟨e, en⟩, ContinuousMap.Homotopic.trans (line _ g ?_) (line g _ ?_)⟩
  · intro x t
    change (1 - t) • x.val + t • S x.val ≠ (0 : E)
    by_cases ht : 1 - t = 0
    · rw [← sub_eq_zero.mp ht, sub_self, zero_smul, one_smul, zero_add]
      exact sn x
    intro he
    have hc (i : ℕ) : (1 - t) * x.val i + t * S x.val i = 0 :=
      congrArg (fun z : E => z i) he
    apply x.property
    apply lp.ext
    funext i
    change x.val i = 0
    induction i with
    | zero =>
      have a := hc 0
      rw [s0, mul_zero, add_zero] at a
      exact (mul_eq_zero.mp a).resolve_left ht
    | succ i ih =>
      have a := hc (i+1)
      rw [ss, ih, mul_zero, add_zero] at a
      exact (mul_eq_zero.mp a).resolve_left ht
  · intro x t he
    change (1 - t) • S x.val + t • e = (0 : E) at he
    have a : (1 - t) * S x.val 0 + t * e 0 = 0 := congrArg (fun z : E => z 0) he
    rw [s0, mul_zero, zero_add, e0, mul_one] at a
    rw [a, sub_zero, one_smul, zero_smul, add_zero] at he
    exact sn x he
