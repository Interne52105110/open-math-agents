import OMAStatements.S_arxiv_1902_06560
import Mathlib

/-!
(→) A := F μ works, by multiplicativity of F. (←) With A ^ 2 = 1, define F on H by ρ and on
the coset H μ by F (h μ) = ρ h * A. Multiplicativity is checked on the four coset cases,
rewriting each product as a product of elements of H (using normality, μ ^ 2 ∈ H and
ρ (μ ^ 2) = 1) and using that conjugation by μ corresponds to conjugation by A = A⁻¹.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_06560.main := by
  intro G K _ _ H _ μ hμH hdich hμ ρ hρ
  constructor
  · rintro ⟨F, hF⟩
    have hFH : ∀ b : H, F b = ρ b := fun b => DFunLike.congr_fun hF b
    refine ⟨F μ, ?_, fun b => ?_⟩
    · rw [← map_pow]
      exact (hFH ⟨μ ^ 2, hμ⟩).trans hρ
    · rw [← hFH b, ← map_inv, ← map_mul, ← map_mul]
      exact hFH ⟨μ * b * μ⁻¹, Subgroup.Normal.conj_mem inferInstance _ b.property μ⟩
  · rintro ⟨A, hA2, hA⟩
    classical
    have hAA : A * A = 1 := by
      rw [← pow_two]
      exact hA2
    have hAinv : A⁻¹ = A := inv_eq_of_mul_eq_one_left hAA
    have hconj : ∀ (b : G) (hb : b ∈ H),
        ρ ⟨μ * b * μ⁻¹, Subgroup.Normal.conj_mem inferInstance b hb μ⟩ = A * ρ ⟨b, hb⟩ * A := by
      intro b hb
      have h := hA ⟨b, hb⟩
      rw [hAinv] at h
      exact h.symm
    let f : G → K := fun g =>
      if h : g ∈ H then ρ ⟨g, h⟩ else ρ ⟨g * μ⁻¹, (hdich g).resolve_left h⟩ * A
    have hf_in : ∀ (g : G) (h : g ∈ H), f g = ρ ⟨g, h⟩ := fun _ h => dif_pos h
    have hf_out : ∀ (g : G) (h : g ∉ H), f g = ρ ⟨g * μ⁻¹, (hdich g).resolve_left h⟩ * A :=
      fun _ h => dif_neg h
    have hmul : ∀ x y : G, f (x * y) = f x * f y := by
      intro x y
      by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
      · rw [hf_in x hx, hf_in y hy, hf_in (x * y) (H.mul_mem hx hy)]
        exact map_mul ρ ⟨x, hx⟩ ⟨y, hy⟩
      · have hxy : x * y ∉ H := fun h => hy ((H.mul_mem_cancel_left hx).mp h)
        rw [hf_in x hx, hf_out y hy, hf_out (x * y) hxy, ← mul_assoc, ← map_mul]
        congr 1
        exact congrArg ρ (Subtype.ext (mul_assoc x y μ⁻¹))
      · have hxy : x * y ∉ H := fun h => hx ((H.mul_mem_cancel_right hy).mp h)
        have e1 : (⟨x * y * μ⁻¹, (hdich (x * y)).resolve_left hxy⟩ : H) =
            ⟨x * μ⁻¹, (hdich x).resolve_left hx⟩ *
              ⟨μ * y * μ⁻¹, Subgroup.Normal.conj_mem inferInstance y hy μ⟩ :=
          Subtype.ext (show x * y * μ⁻¹ = x * μ⁻¹ * (μ * y * μ⁻¹) by group)
        rw [hf_out x hx, hf_in y hy, hf_out (x * y) hxy, e1, map_mul, hconj y hy]
        simp only [mul_assoc, hAA, mul_one]
      · have hy' : y * μ⁻¹ ∈ H := (hdich y).resolve_left hy
        have e : x * y = x * μ⁻¹ * (μ * (y * μ⁻¹) * μ⁻¹) * μ ^ 2 := by group
        have hxy : x * y ∈ H := by
          rw [e]
          exact H.mul_mem (H.mul_mem ((hdich x).resolve_left hx)
            (Subgroup.Normal.conj_mem inferInstance _ hy' μ)) hμ
        have e2 : (⟨x * y, hxy⟩ : H) = ⟨x * μ⁻¹, (hdich x).resolve_left hx⟩ *
            ⟨μ * (y * μ⁻¹) * μ⁻¹, Subgroup.Normal.conj_mem inferInstance _ hy' μ⟩ *
              ⟨μ ^ 2, hμ⟩ := Subtype.ext e
        rw [hf_in (x * y) hxy, hf_out x hx, hf_out y hy, e2, map_mul, map_mul, hρ,
          hconj _ hy', mul_one]
        simp only [mul_assoc]
    exact ⟨MonoidHom.mk' f hmul, MonoidHom.ext fun b => hf_in b b.2⟩
