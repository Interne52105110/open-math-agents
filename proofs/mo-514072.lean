import OMAStatements.S_mo_514072
import Mathlib

/-!
Testing the trace pairing against one bounds the trace dual for the identity extension.
Thus every finite factor is one, and the remaining equality is the zeta functional equation.
-/

open OMA.S_mo_514072 in
theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  have hd : ∀ (p : ℕ) [Fact p.Prime], differentIdeal ℤ_[p] ℤ_[p] = ⊤ := by
    intro p _
    apply (Ideal.eq_top_iff_one _).mpr
    have ho : (1 : ℚ_[p]) ∈ IsLocalization.coeSubmodule ℚ_[p] (differentIdeal ℤ_[p] ℤ_[p]) := by
      rw [coeSubmodule_differentIdeal ℤ_[p] ℚ_[p], Submodule.one_mem_div]
      intro x hx
      have ht := Submodule.mem_traceDual.mp hx 1 (Submodule.mem_one.mpr ⟨1, map_one _⟩)
      rw [Algebra.traceForm_apply, mul_one, Algebra.trace_self_apply] at ht
      exact Submodule.mem_one.mpr ht
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp ho
    have he' : x = 1 := IsFractionRing.injective ℤ_[p] ℚ_[p] (he.trans (map_one _).symm)
    exact he' ▸ hx
  have hp : ∀ s : ℂ, HasProd (finiteFactor s) 1 := by
    intro s
    have hf : finiteFactor s = fun _ => 1 := by
      funext p
      let _ : Fact p.val.Prime := ⟨p.property⟩
      simp [finiteFactor, hd, Submodule.cardQuot_top]
    rw [hf]
    exact hasProd_one
  refine ⟨hd, hp, ?_⟩
  intro s hs hn
  dsimp only
  rw [(hp s).tprod_eq, mul_one, and_self, riemannZeta_one_sub hs hn]
  have hm := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    Real.pi_pos.le (-s)
  rw [Complex.ofReal_ofNat] at hm
  rw [hm, sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_one]
  ring
