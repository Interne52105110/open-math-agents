import OMAStatements.S_mo_486469
import Mathlib

/-!
Cancel a nonzero zeta value after moving the twist.
On the parameter side move the character across the tensor product,
using its inverse for the dual factors.
-/

open OMA.S_mo_486469 in
theorem OMA.solution : type_of% @OMA.S_mo_486469.main := by
  have shift (J : RankinSelbergJPSS) {n m : Nat} (s : J.Complex)
      (π : J.Rep n) (σ : J.Rep m) (χ : J.Char) (ψ : J.AddChar) :
      J.gamma s (J.twist π χ) σ ψ = J.gamma s π (J.twist σ χ) ψ := by
    obtain ⟨U, V, h⟩ := J.exists_nonzero_zeta s (J.twist π χ) σ
    obtain ⟨W, rfl⟩ := J.twistWhit_surj χ U
    apply J.mul_right_cancel _ _ _ h
    rw [← J.func_eq, J.dualZeta_twist_shift, J.zeta_twist_shift, J.func_eq]
  refine ⟨@shift, ?_, ?_⟩
  · intro L n m s π σ χ ψ
    have move (a b c d e : L.WDRep) (ha : L.WDIso a (L.tensor b c))
        (he : L.WDIso e (L.tensor d c)) :
        L.WDIso (L.tensor a d) (L.tensor b e) :=
      L.iso_trans (L.tensor_congr ha (L.iso_refl d))
        (L.iso_trans (L.tensor_assoc b c d)
          (L.tensor_congr (L.iso_refl b) (L.iso_trans (L.tensor_comm c d) (L.iso_symm he))))
    have h := move _ _ _ _ _ (L.llc_twist π χ) (L.llc_twist σ χ)
    have hd := move _ _ _ _ _ (L.llc_dual_twist π χ) (L.llc_dual_twist σ χ)
    have hd' := L.iso_trans (L.tensor_congr (L.iso_refl _) (L.llc_dual σ))
      (L.iso_trans hd (L.tensor_congr (L.iso_symm (L.llc_dual π)) (L.iso_refl _)))
    simp only [L.gamma_def, L.L_eq, L.eps_eq, L.L_wd_iso s h, L.eps_wd_iso s ψ h,
      L.L_wd_iso (L.oneMinus s) hd', and_self]
  · intro J n m s π σ a b ψ
    rw [← shift J s (J.twist π a) σ b ψ, ← shift J s (J.twist π a) σ (J.charInv a) ψ,
      J.twist_mul, J.twist_mul, J.charMul_inv_right, J.twist_one]
    exact ⟨rfl, rfl⟩
