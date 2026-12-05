import OMAStatements.S_mo_16856
import Mathlib

/-!
Take four points on the horizontal axis, the intervals `[0, 3)` and `[1, 4)`, and the two point
masses at the data paired with each interval. Both are supported on exact fits, they have the
same evidence (one at the data, zero elsewhere), and their posteriors are point masses at
different intervals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_16856.main := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : OMA.S_mo_16856.Data 4, d = (fun t => (t.val : ℝ), fun _ => 0) :=
    ⟨_, rfl⟩
  have hfit : ∀ K : ℕ × ℕ, K.1 + 3 ≤ K.2 → K.2 ≤ 4 → OMA.S_mo_16856.Fits d K := by
    intro K h1 h2
    refine ⟨h1, h2, 0, 0, fun t _ _ => ?_⟩
    simp [hd]
  have hev : ∀ (K0 : ℕ × ℕ) (e : OMA.S_mo_16856.Data 4),
      OMA.S_mo_16856.evidence (PMF.pure (d, K0)) e = if e = d then 1 else 0 := by
    intro K0 e
    by_cases he : e = d
    · subst he
      simp [OMA.S_mo_16856.evidence]
    · simp [OMA.S_mo_16856.evidence, he]
  have hsupp : ∀ K0 : ℕ × ℕ, OMA.S_mo_16856.Fits d K0 → ∀ (e : OMA.S_mo_16856.Data 4)
      (K : ℕ × ℕ), PMF.pure (d, K0) (e, K) ≠ 0 → OMA.S_mo_16856.Fits e K := by
    intro K0 hK0 e K h
    rw [PMF.pure_apply] at h
    split_ifs at h with hEq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact hK0
    · exact absurd rfl h
  have hpost : ∀ K0 K : ℕ × ℕ, K ≠ K0 →
      OMA.S_mo_16856.posterior (PMF.pure (d, K0)) d K <
        OMA.S_mo_16856.posterior (PMF.pure (d, K0)) d K0 := by
    intro K0 K hK
    simp [OMA.S_mo_16856.posterior, hev, hK]
  refine ⟨4, d, (0, 3), (1, 4), PMF.pure (d, (0, 3)), PMF.pure (d, (1, 4)), ?_, by decide,
    hfit _ (by norm_num) (by norm_num), hfit _ (by norm_num) (by norm_num),
    hsupp _ (hfit _ (by norm_num) (by norm_num)), hsupp _ (hfit _ (by norm_num) (by norm_num)),
    fun e => by rw [hev, hev], by rw [hev, if_pos rfl], hpost _, hpost _⟩
  intro a b h
  subst hd
  exact Fin.ext (Nat.cast_injective h)
