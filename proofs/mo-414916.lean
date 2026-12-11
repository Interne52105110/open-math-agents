import OMAStatements.S_mo_414916
import Mathlib

/-!
A holomorphic function on the torus pulls back to an entire function on the plane that is
invariant under the lattice; it is bounded, because every point is a lattice translate of a point
of the compact fundamental parallelogram, hence constant by Liouville. So a holomorphic function
vanishing at `0` is identically zero and the zero function generates the ideal (condition (a)),
while no holomorphic function has a nonzero derivative at `0` (condition (b) fails).
-/

open OMA.S_mo_414916 in
theorem OMA.solution : type_of% @OMA.S_mo_414916.main := by
  intro τ hτ
  have hconst : ∀ F : Torus τ → ℂ, IsHol τ F →
      ∀ z : ℂ, F (QuotientAddGroup.mk z) = F (QuotientAddGroup.mk 0) := by
    intro F hF
    have hF' : Differentiable ℂ (fun z : ℂ => F (QuotientAddGroup.mk z)) := hF
    have h1 : (1 : ℂ) ∈ lattice τ := AddSubgroup.subset_closure (Set.mem_insert 1 {τ})
    have h2 : τ ∈ lattice τ :=
      AddSubgroup.subset_closure (Set.mem_insert_of_mem 1 (Set.mem_singleton τ))
    have hper : ∀ (w : ℂ) (m n : ℤ),
        F (QuotientAddGroup.mk (w + ((m : ℂ) + (n : ℂ) * τ))) = F (QuotientAddGroup.mk w) := by
      intro w m n
      have e : (m : ℂ) + (n : ℂ) * τ = m • (1 : ℂ) + n • τ := by
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
      have hmem : (m : ℂ) + (n : ℂ) * τ ∈ lattice τ := by
        rw [e]
        exact add_mem (zsmul_mem h1 m) (zsmul_mem h2 n)
      rw [QuotientAddGroup.mk_add_of_mem w hmem]
    have hK : IsCompact ((fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * τ) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hb : Bornology.IsBounded (Set.range (fun z : ℂ => F (QuotientAddGroup.mk z))) := by
      refine ((hK.image hF'.continuous).isBounded).subset ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y * τ.im = z.im := ⟨z.im / τ.im, div_mul_cancel₀ _ hτ.ne'⟩
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x + y * τ.re = z.re := ⟨z.re - y * τ.re, sub_add_cancel _ _⟩
      have hxy : z = (x : ℂ) + (y : ℂ) * τ := by
        apply Complex.ext
        · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
            Complex.ofReal_im]
          linear_combination -hx
        · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
            Complex.ofReal_im]
          linear_combination -hy
      have ex : (x : ℂ) = ((Int.fract x : ℝ) : ℂ) + ((⌊x⌋ : ℤ) : ℂ) := by
        exact_mod_cast (Int.fract_add_floor x).symm
      have ey : (y : ℂ) = ((Int.fract y : ℝ) : ℂ) + ((⌊y⌋ : ℤ) : ℂ) := by
        exact_mod_cast (Int.fract_add_floor y).symm
      have hzw : z = ((Int.fract x : ℝ) : ℂ) + ((Int.fract y : ℝ) : ℂ) * τ +
          (((⌊x⌋ : ℤ) : ℂ) + ((⌊y⌋ : ℤ) : ℂ) * τ) := by
        linear_combination hxy + ex + τ * ey
      refine ⟨((Int.fract x : ℝ) : ℂ) + ((Int.fract y : ℝ) : ℂ) * τ,
        ⟨(Int.fract x, Int.fract y),
          ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
            ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩⟩, rfl⟩, ?_⟩
      show F (QuotientAddGroup.mk (((Int.fract x : ℝ) : ℂ) + ((Int.fract y : ℝ) : ℂ) * τ)) =
        F (QuotientAddGroup.mk z)
      rw [hzw]
      exact (hper _ ⌊x⌋ ⌊y⌋).symm
    intro z
    exact hF'.apply_eq_apply_of_bounded hb z 0
  refine ⟨⟨fun _ => 0, differentiable_const 0, fun g hg hg0 =>
    ⟨fun _ => 0, differentiable_const 0, ?_⟩⟩, ?_⟩
  · funext x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hconst g hg z).trans (hg0.trans (mul_zero 0).symm)
  · rintro ⟨F, hF, -, hd⟩
    apply hd
    have hfun : (fun z : ℂ => F (QuotientAddGroup.mk z)) =
        fun _ => F (QuotientAddGroup.mk 0) := funext (hconst F hF)
    exact (congrArg (fun f => deriv f 0) hfun).trans (deriv_const 0 _)
