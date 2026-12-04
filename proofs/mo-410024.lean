import OMAStatements.S_mo_410024
import Mathlib

/-!
No submodule U can satisfy IrrSymp: take a nonzero x in U of minimal support. For each w,
act w x - (chi j0 w) x lies in U and has strictly smaller support, so it vanishes; hence the
line spanned by x is stable, so it equals U. Then U is one dimensional and an alternating
form on it vanishes, contradicting nondegeneracy. So I is empty and card S = 2 ^ 0 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_410024.main := by
  classical
  intro W n χ I S _ _ _ h hS
  have key : ∀ U : Submodule ℂ (Fin n → ℂ), ¬ OMA.S_mo_410024.IrrSymp χ U := by
    intro U hU
    obtain ⟨hne, hst, hirr, B, halt, hnd, -⟩ := hU
    have hex : ∃ k, ∃ x ∈ U, x ≠ 0 ∧ (Finset.univ.filter fun j => x j ≠ 0).card = k := by
      obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨_, x, hxU, hx0, rfl⟩
    obtain ⟨x, hxU, hx0, hxs⟩ := Nat.find_spec hex
    have hmin : ∀ y ∈ U, y ≠ 0 →
        (Finset.univ.filter fun j => x j ≠ 0).card ≤ (Finset.univ.filter fun j => y j ≠ 0).card := by
      intro y hyU hy0
      rw [hxs]
      exact Nat.find_min' hex ⟨y, hyU, hy0, rfl⟩
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
    have hj₀' : x j₀ ≠ 0 := hj₀
    have heig : ∀ w, OMA.S_mo_410024.act χ w x = χ j₀ w • x := by
      intro w
      by_contra hne'
      have hyU : OMA.S_mo_410024.act χ w x - χ j₀ w • x ∈ U :=
        U.sub_mem (hst w x hxU) (U.smul_mem _ hxU)
      have hy0 : OMA.S_mo_410024.act χ w x - χ j₀ w • x ≠ 0 := sub_ne_zero.mpr hne'
      have hle := hmin _ hyU hy0
      have hlt : (Finset.univ.filter fun j => (OMA.S_mo_410024.act χ w x - χ j₀ w • x) j ≠ 0).card
          < (Finset.univ.filter fun j => x j ≠ 0).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j₀, ?_, ?_⟩
          · simp [hj₀']
          · rw [Finset.mem_filter]
            simp [OMA.S_mo_410024.act]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro hxj
          apply hj
          simp [OMA.S_mo_410024.act, hxj]
      omega
    have hLst : OMA.S_mo_410024.Stable χ (Submodule.span ℂ {x}) := by
      intro w y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hc : OMA.S_mo_410024.act χ w (c • x) = (c * χ j₀ w) • x := by
        rw [mul_smul, ← heig w]
        funext j
        simp only [OMA.S_mo_410024.act, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    have hLle : Submodule.span ℂ {x} ≤ U := (Submodule.span_singleton_le_iff_mem x U).mpr hxU
    have hLU : Submodule.span ℂ {x} = U := by
      rcases hirr _ hLle hLst with h0 | h1
      · have hm := Submodule.mem_span_singleton_self (R := ℂ) x
        rw [h0, Submodule.mem_bot] at hm
        exact absurd hm hx0
      · exact h1
    apply hx0
    have hx' : (⟨x, hxU⟩ : U) = 0 := by
      apply hnd
      intro y
      have hy : y.1 ∈ Submodule.span ℂ {x} := by
        rw [hLU]
        exact y.2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
      have hyc : y = c • (⟨x, hxU⟩ : U) := Subtype.ext hc.symm
      rw [hyc, map_smul, halt, smul_zero]
    exact congrArg Subtype.val hx'
  have hI : IsEmpty I := ⟨fun i => by
    obtain ⟨U, hU⟩ := h i
    exact key U hU⟩
  rw [hS, Fintype.card_eq_zero_iff.mpr hI, pow_zero]
