import OMAStatements.S_mo_313605
import Mathlib

/-!
Test on coordinate vectors and their sum to characterize scalar matrices.
Conjugation fixes those tests but changes the line of a vector with entries
one and the imaginary unit. The inner product identities follow by adjunction.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_313605.main := by
  intro N ip fsProb tau
  have scalar (A : Matrix (Fin N) (Fin N) ℂ)
      (h : ∀ v, tau v = v → ∃ c : ℂ, A.mulVec v = c • v) :
      ∃ c : ℂ, A = c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    obtain ⟨c, hc⟩ := h (fun _ => 1) (by funext i; simp [tau])
    have off (i j : Fin N) (hne : i ≠ j) : A i j = 0 := by
      obtain ⟨d, hd⟩ := h (Pi.single j 1) (by
        funext k
        simp [tau, Pi.single_apply])
      rw [mulVec_single_one] at hd
      simpa [Pi.single_apply, hne] using congrFun hd i
    refine ⟨c, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      have hi := congrFun hc i
      simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at hi
      rw [Finset.sum_eq_single i (fun j _ hj => off i j hj.symm)
        (by simp)] at hi
      simp [hi]
    · simp [one_apply, hij, off i j hij]
  have conjip (u v) : ip (tau u) (tau v) = star (ip u v) := by
    simp [ip, tau, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU
    have preserve (u v) : ip (U.mulVec u) (U.mulVec v) = ip u v := by
      change star (U.mulVec u) ⬝ᵥ U.mulVec v = star u ⬝ᵥ v
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]
    refine ⟨fun u v => ⟨preserve u v, by simp only [fsProb, preserve]⟩, ?_⟩
    constructor
    · intro h
      obtain ⟨c, he⟩ := scalar U (fun v _ => h v)
      cases isEmpty_or_nonempty (Fin N) with
      | inl hempty => exact ⟨1, norm_one, Subsingleton.elim _ _⟩
      | inr hne =>
        obtain ⟨i⟩ := hne
        rw [he, conjTranspose_smul, conjTranspose_one, smul_mul_assoc,
          one_mul, smul_smul] at hU
        have hn := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => ‖A i i‖) hU
        simp at hn
        exact ⟨c, by nlinarith [norm_nonneg c], he⟩
    · rintro ⟨c, _, rfl⟩ v
      exact ⟨c, by rw [smul_mulVec, one_mulVec]⟩
  · intro u v
    exact ⟨by funext i; simp [tau], by simp [fsProb, conjip]⟩
  · intro U hU
    constructor
    · ext i j
      have he := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => star (A i j)) hU
      simpa [mul_apply, one_apply, mul_comm] using he
    · intro v
      funext i
      simp [tau, mulVec, dotProduct, mul_comm]
  · rintro hN ⟨M, hM⟩
    obtain ⟨d, rfl⟩ := scalar M (by
      intro v hv
      obtain ⟨c, hc, he⟩ := hM v
      rw [hv] at he
      exact ⟨c⁻¹, (inv_smul_smul₀ hc (M.mulVec v)).symm.trans
        (congrArg (fun w => c⁻¹ • w) he.symm)⟩)
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    obtain ⟨c, _, he⟩ := hM (fun k => if k = i then 1 else Complex.I)
    rw [smul_mulVec, one_mulVec, smul_smul] at he
    have hi : 1 = c * d := by simpa [tau] using congrFun he i
    rw [← hi, one_smul] at he
    have hj := congrArg Complex.im (congrFun he j)
    norm_num [tau, hij.symm, Complex.star_def] at hj
