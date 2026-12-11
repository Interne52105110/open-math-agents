import OMAStatements.S_mo_184499
import Mathlib

/-!
The statement is false over a field that is not algebraically closed. Take `k = ℝ`, `V = ℂ`,
`G = ℂˣ` acting by multiplication. It is irreducible (any nonzero `w` generates everything since
`v = (v / w) * w`). The set `P` of `ℂ`-linear maps (`f x = f 1 * x`) is a subrepresentation
for post-composition, contains the identity, but does not contain complex conjugation.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184499.main) := by
  intro hmain
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation ℝ ℂˣ ℂ, ∀ (g : ℂˣ) (x : ℂ), ρ g x = (g : ℂ) * x :=
    ⟨{ toFun := fun g => LinearMap.mulLeft ℝ (g : ℂ)
       map_one' := LinearMap.ext fun x => one_mul x
       map_mul' := fun a b => LinearMap.ext fun x => mul_assoc (a : ℂ) (b : ℂ) x },
      fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℝ (ℂ →ₗ[ℝ] ℂ), ∀ f, f ∈ P ↔ ∀ x, f x = f 1 * x :=
    ⟨{ carrier := {f | ∀ x, f x = f 1 * x}
       add_mem' := fun {f g} hf hg x => by
         rw [LinearMap.add_apply, LinearMap.add_apply, hf x, hg x, add_mul]
       zero_mem' := fun x => by simp
       smul_mem' := fun c f hf x => by
         rw [LinearMap.smul_apply, LinearMap.smul_apply, hf x, smul_mul_assoc] },
      fun _ => Iff.rfl⟩
  have hirr : OMA.S_mo_184499.IsIrred ρ := by
    refine ⟨inferInstance, fun W hW => ?_⟩
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · right
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      rw [Submodule.eq_top_iff']
      intro v
      by_cases hv : v = 0
      · rw [hv]
        exact W.zero_mem
      · have h1 := hW (Units.mk0 (v / w) (div_ne_zero hv hw0)) w hw
        rw [hρ, Units.val_mk0, div_mul_cancel₀ v hw0] at h1
        exact h1
  have hinv : ∀ g : ℂˣ, ∀ f ∈ P, ρ g ∘ₗ f ∈ P := by
    intro g f hf
    refine (hP _).mpr fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hρ, hρ, (hP f).mp hf x, mul_assoc]
  have hid : (LinearMap.id : ℂ →ₗ[ℝ] ℂ) ∈ P := (hP _).mpr fun x => by simp
  have htop := hmain ℝ ℂˣ ℂ ρ hirr P hinv hid
  have hmem : Complex.conjAe.toLinearMap ∈ P := by
    rw [htop]
    exact Submodule.mem_top
  have h5 : (starRingEnd ℂ) Complex.I = (starRingEnd ℂ) 1 * Complex.I :=
    (hP _).mp hmem Complex.I
  rw [Complex.conj_I, map_one, one_mul] at h5
  have h6 := congrArg Complex.im h5
  rw [Complex.neg_im, Complex.I_im] at h6
  norm_num at h6
