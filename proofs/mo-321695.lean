import OMAStatements.S_mo_321695
import Mathlib

/-!
Disproof, with `p = 3`, `z = 1` (a unitary principal series parameter) and `K₀` the kernel of
reduction mod `3`. By the Iwasawa decomposition `G = B K` (explicit matrices), a `K₀`-invariant
vector `f` is determined by its values on representatives of `K ⧸ K₀`, so `f ↦ (f (out q))_q` is
an injective linear map into `K ⧸ K₀ → ℂ`. It is not surjective: `w = -1` lies in `B ∩ K` with
`chi w = 1`, so `f w = f 1`, while the cosets of `w` and `1` differ (`w ∉ K₀`). Hence
`dim V^{K₀} < [K : K₀]`.
-/

open OMA.S_mo_321695 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321695.main) := by
  classical
  intro hmain
  let K₀ : Subgroup (SL2Zp 3) := (SpecialLinearGroup.map (PadicInt.toZMod (p := 3))).ker
  have hK₀ : K₀.FiniteIndex := Subgroup.finiteIndex_ker _
  have h := hmain 3 1 (Or.inl ⟨by simp, by norm_num⟩) K₀ hK₀
  let W := Representation.invariants ((pi 3 1).comp ((incl 3).comp K₀.subtype))
  have hinv : ∀ (f : W) (g : G 3) (k : K₀), f.1.1 (g * incl 3 k) = f.1.1 g :=
    fun f g k => congrArg (fun v : V 3 1 => v.1 g) (f.2 k)
  have hk : ∀ (f : W) (k : SL2Zp 3),
      f.1.1 (incl 3 k) = f.1.1 (incl 3 (QuotientGroup.mk k : SL2Zp 3 ⧸ K₀).out) := by
    intro f k
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K₀ k
    rw [hh, map_mul]
    exact (hinv f _ h).symm
  have hiw : ∀ g : G 3, ∃ m : SL2Zp 3, g * incl 3 m ∈ Borel 3 := by
    intro g
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    by_cases hcd : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 1‖
    · have hd : (g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 1 ≠ 0 := by
        intro hd
        rw [hd, norm_zero, norm_le_zero_iff] at hcd
        rw [hd, hcd] at hdet
        simp at hdet
      have hx : ‖-((g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 / g 1 1)‖ ≤ 1 := by
        rw [norm_neg, norm_div]
        exact div_le_one_of_le₀ hcd (norm_nonneg _)
      obtain ⟨x, hxe⟩ : ∃ x : ℤ_[3],
          (x : ℚ_[3]) = -((g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 / g 1 1) := ⟨⟨_, hx⟩, rfl⟩
      let m : SL2Zp 3 := ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two_of]⟩
      have e : ((g * incl 3 m : G 3) : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 =
          (g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 * 1 + g 1 1 * (x : ℚ_[3]) := by
        show ((g : Matrix (Fin 2) (Fin 2) ℚ_[3]) *
          ((incl 3 m : G 3) : Matrix (Fin 2) (Fin 2) ℚ_[3])) 1 0 = _
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        rfl
      refine ⟨m, ?_⟩
      show ((g * incl 3 m : G 3) : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 = 0
      rw [e, hxe]
      linear_combination (-(g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0) * mul_inv_cancel₀ hd
    · rw [not_le] at hcd
      have hc : (g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 ≠ 0 := by
        intro hc
        rw [hc, norm_zero] at hcd
        exact absurd hcd (not_lt.2 (norm_nonneg _))
      have hx : ‖-((g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 1 / g 1 0)‖ ≤ 1 := by
        rw [norm_neg, norm_div]
        exact div_le_one_of_le₀ hcd.le (norm_nonneg _)
      obtain ⟨x, hxe⟩ : ∃ x : ℤ_[3],
          (x : ℚ_[3]) = -((g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 1 / g 1 0) := ⟨⟨_, hx⟩, rfl⟩
      let m : SL2Zp 3 := ⟨!![x, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
      have e : ((g * incl 3 m : G 3) : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 =
          (g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 * (x : ℚ_[3]) + g 1 1 * 1 := by
        show ((g : Matrix (Fin 2) (Fin 2) ℚ_[3]) *
          ((incl 3 m : G 3) : Matrix (Fin 2) (Fin 2) ℚ_[3])) 1 0 = _
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        rfl
      refine ⟨m, ?_⟩
      show ((g * incl 3 m : G 3) : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 = 0
      rw [e, hxe]
      linear_combination (-(g : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 1) * mul_inv_cancel₀ hc
  let Φ : W →ₗ[ℂ] (SL2Zp 3 ⧸ K₀ → ℂ) :=
    { toFun := fun f q => f.1.1 (incl 3 q.out)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hval : ∀ g : G 3, ∃ (c : ℂ) (k : SL2Zp 3), ∀ f : W,
      f.1.1 g = c * f.1.1 (incl 3 (QuotientGroup.mk k : SL2Zp 3 ⧸ K₀).out) := by
    intro g
    obtain ⟨m, hm⟩ := hiw g
    refine ⟨chi 3 1 (g * incl 3 m), m⁻¹, fun f => ?_⟩
    have := f.1.2.2 _ hm (incl 3 m⁻¹)
    rw [map_inv, mul_inv_cancel_right] at this
    rw [this, ← map_inv, hk f m⁻¹]
  have hinj : Function.Injective Φ := by
    intro f₁ f₂ hf
    apply Subtype.ext
    apply Subtype.ext
    funext g
    show f₁.1.1 g = f₂.1.1 g
    obtain ⟨c, k, hck⟩ := hval g
    have h0 : f₁.1.1 (incl 3 (QuotientGroup.mk k : SL2Zp 3 ⧸ K₀).out) =
        f₂.1.1 (incl 3 (QuotientGroup.mk k : SL2Zp 3 ⧸ K₀).out) := congrFun hf _
    rw [hck f₁, hck f₂, h0]
  let w : SL2Zp 3 := ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two_of]⟩
  have hw : w ∉ K₀ := by
    intro hw
    have := congrArg (fun A : SpecialLinearGroup (Fin 2) (ZMod 3) =>
      (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) (MonoidHom.mem_ker.1 hw)
    have h2 : (PadicInt.toZMod (-1 : ℤ_[3]) : ZMod 3) = 1 := this
    rw [map_neg, map_one] at h2
    exact absurd h2 (by decide)
  have hne : (QuotientGroup.mk w : SL2Zp 3 ⧸ K₀) ≠ QuotientGroup.mk 1 := fun h => hw (by
    have := QuotientGroup.eq.1 h
    rwa [mul_one, inv_mem_iff] at this)
  have hwB : incl 3 w ∈ Borel 3 := by
    show ((incl 3 w : G 3) : Matrix (Fin 2) (Fin 2) ℚ_[3]) 1 0 = 0
    rfl
  have hchi : chi 3 1 (incl 3 w) = 1 := by
    have he : ((incl 3 w : G 3) : Matrix (Fin 2) (Fin 2) ℚ_[3]) 0 0 = -1 := rfl
    unfold chi
    rw [he]
    simp
  let δ : SL2Zp 3 ⧸ K₀ → ℂ := fun q => if q = QuotientGroup.mk 1 then 1 else 0
  have hns : LinearMap.range Φ ≠ ⊤ := by
    intro htop
    obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 htop δ
    have h1 : Φ f (QuotientGroup.mk 1) = 1 := (congrFun hf _).trans (if_pos rfl)
    have h2 : Φ f (QuotientGroup.mk w) = 0 := (congrFun hf _).trans (if_neg hne)
    have e1 : Φ f (QuotientGroup.mk 1) = f.1.1 (incl 3 1) := (hk f 1).symm
    have e2 : Φ f (QuotientGroup.mk w) = f.1.1 (incl 3 w) := (hk f w).symm
    have e3 : f.1.1 (incl 3 w) = f.1.1 (incl 3 1) := by
      have := f.1.2.2 (incl 3 w) hwB 1
      rw [mul_one, hchi, one_mul] at this
      rw [this, map_one]
    rw [e1] at h1
    rw [e2, e3, h1] at h2
    exact one_ne_zero h2
  let _ : Fintype (SL2Zp 3 ⧸ K₀) := Fintype.ofFinite _
  have hr : Module.rank ℂ W = Module.finrank ℂ (LinearMap.range Φ) := by
    rw [(LinearEquiv.ofInjective Φ hinj).rank_eq, Module.finrank_eq_rank]
  have hlt : Module.finrank ℂ (LinearMap.range Φ) < K₀.index := by
    have := Submodule.finrank_lt hns
    rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this
  have h4 : (K₀.index : Cardinal) = (Module.finrank ℂ (LinearMap.range Φ) : Cardinal) :=
    h.symm.trans hr
  exact hlt.ne' (Nat.cast_injective h4)
