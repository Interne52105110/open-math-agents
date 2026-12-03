import OMAStatements.S_mo_304136
import Mathlib

/-!
Each term c * x i * x j has derivative 0 at 0, so the sum does too. If some sign s i is false,
the landscape along the line t • e_i equals -(t*t) < 0 = value at 0 for t ≠ 0, so 0 is not a
local minimum: only the all-true sign vector can give a local minimum. The cardinality is by simp.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304136.main := by
  intro n a
  refine ⟨fun s => ?_, ?_, by simp⟩
  · have key : ∀ (c : ℝ) (i j : Fin n), HasFDerivAt (𝕜 := ℝ)
        (fun x : Fin n → ℝ => c * x i * x j) (0 : (Fin n → ℝ) →L[ℝ] ℝ) 0 := by
      intro c i j
      have h := ((hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin n → ℝ)).const_mul c).mul
        (hasFDerivAt_apply (𝕜 := ℝ) j (0 : Fin n → ℝ))
      simp at h
      exact h
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        key (if i = j then (if s i then 1 else -1) else a s i j) i j
    simp only [Finset.sum_const_zero] at h
    exact h
  · have hall : ∀ s ∈ {s : Fin n → Bool | IsLocalMin (OMA.S_mo_304136.landscape (a s) s) 0},
        s = fun _ => true := by
      intro s hs
      have hs' : IsLocalMin (OMA.S_mo_304136.landscape (a s) s) 0 := hs
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, s i = false := by
        by_contra h
        apply hne
        funext k
        simpa using (not_exists.mp h) k
      have hc : Continuous fun t : ℝ => t • (Pi.single i (1 : ℝ) : Fin n → ℝ) :=
        continuous_id.smul continuous_const
      have hcont : Filter.Tendsto (fun t : ℝ => t • (Pi.single i (1 : ℝ) : Fin n → ℝ))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
        (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht1, ht2⟩ := ((hcont.eventually hs').and eventually_mem_nhdsWithin).exists
      have e0 : OMA.S_mo_304136.landscape (a s) s 0 = 0 := by
        simp [OMA.S_mo_304136.landscape]
      have e1 : OMA.S_mo_304136.landscape (a s) s (t • Pi.single i 1) = -(t * t) := by
        unfold OMA.S_mo_304136.landscape
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
        · simp [hi]
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
        · intro b _ hb
          apply Finset.sum_eq_zero
          intro j _
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [e0, e1] at ht1
      have ht : t ≠ 0 := ht2
      nlinarith [mul_self_pos.mpr ht]
    exact (Set.ncard_le_one (Set.toFinite _)).mpr fun x hx y hy =>
      (hall x hx).trans (hall y hy).symm
