import OMAStatements.S_mo_352357
import Mathlib

/-!
Let I be the annihilator of a, essential in a direct summand K with complement L. Writing
1 = e + f with e in K and f in L gives k = k * e for every k in K, so e is idempotent.
For k in K, the annihilator of k * a is essential (a left ideal J either kills k, or J * k is a
nonzero left ideal inside K that meets I), so nonsingularity gives k * a = 0. Hence the
annihilator of a is exactly K = {y * e}.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352357.main := by
  intro R _ hns hext a
  have hann : ∀ (b x : Rᵐᵒᵖ), x ∈ OMA.S_mo_352357.annihilator b ↔ x * b = 0 := by
    intro b x
    simp [OMA.S_mo_352357.annihilator]
  obtain ⟨K, L, hKL, hIK, hess⟩ := hext (OMA.S_mo_352357.annihilator a)
  have h1 : (1 : Rᵐᵒᵖ) ∈ K ⊔ L := by
    rw [hKL.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  have hf' : f = 1 - e := by
    rw [← hef]
    abel
  have hke : ∀ k ∈ K, k * e = k := by
    intro k hk
    have h2 : k * f ∈ K ⊓ L := by
      refine Submodule.mem_inf.mpr ⟨?_, L.smul_mem k hf⟩
      rw [hf', mul_sub, mul_one]
      exact K.sub_mem hk (K.smul_mem k he)
    rw [hKL.inf_eq_bot, Submodule.mem_bot, hf', mul_sub, mul_one, sub_eq_zero] at h2
    exact h2.symm
  have hKa : ∀ k ∈ K, k * a = 0 := by
    intro k hk
    apply hns
    refine ⟨le_top, ?_⟩
    intro J _ hJ
    let φ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := (LinearMap.id : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ).smulRight k
    have hφ : ∀ y, φ y = y * k := fun y => rfl
    by_cases hJ0 : Submodule.map φ J = ⊥
    · obtain ⟨j, hj, hj0⟩ := (Submodule.ne_bot_iff J).mp hJ
      have hjk : j * k = 0 := by
        have hm : φ j ∈ Submodule.map φ J := Submodule.mem_map_of_mem hj
        rw [hJ0, Submodule.mem_bot, hφ] at hm
        exact hm
      refine ⟨j, hj, ?_, hj0⟩
      rw [hann, ← mul_assoc, hjk, zero_mul]
    · have hle : Submodule.map φ J ≤ K := by
        rintro x ⟨y, -, rfl⟩
        exact K.smul_mem y hk
      obtain ⟨x, hx, hxI, hx0⟩ := hess _ hle hJ0
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      refine ⟨y, hy, ?_, ?_⟩
      · rw [hann] at hxI ⊢
        rw [hφ] at hxI
        rw [← mul_assoc]
        exact hxI
      · rintro rfl
        exact hx0 (map_zero φ)
  refine ⟨e, hke e he, fun x => ⟨fun hx => ⟨x, (hke x (hIK ((hann a x).mpr hx))).symm⟩, ?_⟩⟩
  rintro ⟨y, rfl⟩
  exact hKa _ (K.smul_mem y he)
