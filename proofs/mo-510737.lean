import OMAStatements.S_mo_510737
import Mathlib

/-!
The transform is `u ↦ ∑ j, χ (j * r) * u j` with `χ = ZMod.stdAddChar`. Every `n`-th root of unity is
a power of the primitive root `χ 1`, which gives the twist. The twisted identity is obtained by
expanding both sides and reindexing `b = b' + j`. The reindexed transforms are bijective because
`ZMod.dft` is a linear equivalence, and the matrix product identity follows from the twisted identity
with `c = 1` after reindexing `t = r - i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_510737.main := by
  intro n _
  have htr : ∀ (u : ZMod n → ℂ) (r : ZMod n),
      OMA.S_mo_510737.transform u r = ∑ j, ZMod.stdAddChar (j * r) * u j := by
    intro u r
    rw [OMA.S_mo_510737.transform, ZMod.dft_apply]
    simp only [mul_neg, neg_neg, smul_eq_mul]
  have h2 : ∀ (c a l : ZMod n) (X Y : Matrix (ZMod n) (ZMod n) ℂ),
      OMA.S_mo_510737.transform (OMA.S_mo_510737.twisted c X Y a) l =
        ∑ i, OMA.S_mo_510737.transform (X i) (c * a + l) *
          OMA.S_mo_510737.transform (Y (a - i)) l := by
    intro c a l X Y
    simp only [htr, OMA.S_mo_510737.twisted, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight j)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, mul_add, AddChar.map_add_eq_mul]
    ring
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod n)) n := by
    have h := ZMod.stdAddChar_coe (N := n) 1
    simp only [Int.cast_one, mul_one] at h
    rw [h]
    exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hpow : ∀ m : ℕ, ZMod.stdAddChar (m : ZMod n) = ZMod.stdAddChar (1 : ZMod n) ^ m := by
    intro m
    rw [← nsmul_one, AddChar.map_nsmul_eq_pow]
  refine ⟨?_, h2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro ω hω
    obtain ⟨i, _, hζ⟩ := hprim.eq_pow_of_pow_eq_one hω
    refine ⟨(i : ZMod n), fun a j => ?_⟩
    have hc : j * ((i : ZMod n) * a) = ((j.val * (i * a.val) : ℕ) : ZMod n) := by
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hc, hpow, ← hζ, ← pow_mul]
    congr 1
    ring
  · intro X X' h
    refine Matrix.ext fun t k => congrFun (ZMod.dft.injective (funext fun k' => ?_)) k
    have := congrFun (congrFun h (-k')) (-k' - t)
    simpa [OMA.S_mo_510737.leftTransform, OMA.S_mo_510737.transform] using this
  · intro Z
    refine ⟨fun t => ZMod.dft.symm (fun k => Z (-k) (-k - t)), Matrix.ext fun r s => ?_⟩
    simp [OMA.S_mo_510737.leftTransform, OMA.S_mo_510737.transform]
  · intro X X' h
    refine Matrix.ext fun t k => congrFun (ZMod.dft.injective (funext fun k' => ?_)) k
    have := congrFun (congrFun h (t - k')) (-k')
    simpa [OMA.S_mo_510737.rightTransform, OMA.S_mo_510737.transform] using this
  · intro Z
    refine ⟨fun t => ZMod.dft.symm (fun k => Z (t - k) (-k)), Matrix.ext fun r s => ?_⟩
    simp [OMA.S_mo_510737.rightTransform, OMA.S_mo_510737.transform]
  · intro X Y
    refine Matrix.ext fun r s => ?_
    rw [Matrix.mul_apply]
    simp only [OMA.S_mo_510737.rightTransform, OMA.S_mo_510737.leftTransform]
    rw [h2]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.subLeft r)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, one_mul, sub_add_cancel]
    rw [sub_right_comm r s i]
