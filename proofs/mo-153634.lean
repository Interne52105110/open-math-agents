import OMAStatements.S_mo_153634
import Mathlib

/-!
Simple roots evaluate positively. The highest root bounds every evaluation above,
with equality only there. Negation gives the lower bound. Split on the integer level
and use invariance under the affine reflection.
-/

open OMA.S_mo_153634 in
theorem OMA.solution : type_of% @OMA.S_mo_153634.main := by
  classical
  intro ι M N _ _ _ _ P _ b θ _ high x hx hθ
  let L : M →ₗ[ℝ] ℝ := P.toLinearMap.flip x
  let v (i : ι) := L (P.root i)
  change ∀ j ∈ b.support, 0 < L (P.root j) at hx
  change L (P.root θ) = 1 at hθ
  have pos (i : ι) : (b.IsPos i ∧ 0 < v i) ∨ (¬ b.IsPos i ∧ v i < 0) := by
    obtain ⟨f,_,hf,e⟩ := b.exists_root_eq_sum_int i
    have hn := b.height_ne_zero i
    unfold RootPairing.Base.IsPos v
    rw [RootPairing.Base.height_eq_sum (b := b) e] at hn ⊢
    rw [e, map_sum]
    simp only [map_zsmul, zsmul_eq_mul]
    rcases hf with h | h
    · have hp : 0 < ∑ j ∈ b.support, f j :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => h.le j) (Ne.symm hn)
      left
      refine ⟨hp, Finset.sum_pos' (fun j hj => mul_nonneg (by exact_mod_cast (show 0 ≤ f j from h.le j))
        (hx j hj).le) ?_⟩
      have ex : ∃ j ∈ b.support, 0 < f j := by
        by_contra! hle
        exact hp.not_ge (Finset.sum_nonpos hle)
      obtain ⟨j,hj,hj'⟩ := ex
      exact ⟨j,hj,mul_pos (Int.cast_pos.mpr hj') (hx j hj)⟩
    · have hp : (∑ j ∈ b.support, f j) < 0 :=
        lt_of_le_of_ne (Finset.sum_nonpos fun j _ => h.le j) hn
      right
      refine ⟨not_lt.mpr hp.le, Finset.sum_neg' (fun j hj =>
        mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (h.le j)) (hx j hj).le) ?_⟩
      have ex : ∃ j ∈ b.support, f j < 0 := by
        by_contra! hle
        exact hp.not_ge (Finset.sum_nonneg hle)
      obtain ⟨j,hj,hj'⟩ := ex
      exact ⟨j,hj,mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hj') (hx j hj)⟩
  have upper (i : ι) : v i ≤ 1 ∧ (v i = 1 ↔ i = θ) := by
    obtain ⟨c,e⟩ := high i
    have he := congrArg L e
    rw [map_sub, hθ, map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    have hn (j) (hj : j ∈ b.support) : 0 ≤ (c j : ℝ) * L (P.root j) :=
      mul_nonneg (by positivity) (hx j hj).le
    change 1 - v i = _ at he
    refine ⟨by linarith [Finset.sum_nonneg hn], ?_, fun h => by rw [h]; exact hθ⟩
    intro hi
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (he.symm.trans (sub_eq_zero.mpr hi.symm))
    apply P.root.injective
    symm
    apply sub_eq_zero.mp
    rw [e]
    apply Finset.sum_eq_zero
    intro j hj
    rw [(mul_eq_zero.mp (hz j hj)).resolve_right (hx j hj).ne', zero_smul]
  let a := P.reflectionPerm θ θ
  have va : v a = -1 := by
    unfold v a
    rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, hθ]
  have lower (i : ι) : -1 ≤ v i ∧ (v i = -1 ↔ i = a) := by
    have h := upper (P.reflectionPerm i i)
    have neg : v (P.reflectionPerm i i) = -v i := by
      unfold v
      rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg]
    rw [neg] at h
    refine ⟨by linarith [h.1], ?_, fun e => by rw [e]; exact va⟩
    intro hi
    have he := congrArg P.root (h.2.mp (by linarith))
    rw [P.root_reflectionPerm, P.reflection_apply_self] at he
    apply P.root.injective
    unfold a
    rw [P.root_reflectionPerm, P.reflection_apply_self, ← he, neg_neg]
  have inv (γ : ι × ℤ) : affineReflection P θ (affineReflection P θ γ) = γ := by
    rcases γ with ⟨i,k⟩
    simp only [affineReflection, P.reflectionPerm_involutive θ i,
      ← P.pairingIn_reflectionPerm ℤ θ i θ, P.pairingIn_reflectionPerm_self_right]
    simp
  have swap : affineReflection P θ (a,1) = (θ,-1) := by
    simp only [a, affineReflection, P.reflectionPerm_involutive θ θ,
      P.pairingIn_reflectionPerm_self_left, P.pairingIn_same]
    norm_num
  have fixed (γ : ι × ℤ) : affRootEval P x (affineReflection P θ γ) = affRootEval P x γ := by
    rcases γ with ⟨i,k⟩
    change ((k + P.pairingIn ℤ i θ : ℤ) : ℝ) + L (P.root (P.reflectionPerm θ i)) =
      (k : ℝ) + L (P.root i)
    rw [P.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ, map_sub, map_zsmul,
      zsmul_eq_mul, hθ, Int.cast_add]
    ring
  have classify (γ : ι × ℤ) :
      (0 < affRootEval P x γ ↔ isPosAffRoot b γ ∧ γ ≠ (a,1)) ∧
      (0 ≤ affRootEval P x γ ↔ isPosAffRoot b γ ∨ γ = (θ,-1)) ∧
      (affRootEval P x γ = 0 ↔ γ = (a,1) ∨ γ = (θ,-1)) := by
    rcases γ with ⟨i,k⟩
    have hu := upper i
    have hl := lower i
    have hs := pos i
    have he : affRootEval P x (i,k) = (k : ℝ) + v i := rfl
    rw [he]
    simp only [isPosAffRoot, Prod.mk.injEq]
    rcases show k < -1 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 1 < k by omega with h|h|h|h|h
    · have hk : (k : ℝ) < -1 := by exact_mod_cast h
      grind
    · subst k
      norm_num
      grind
    · subst k
      norm_num
      grind
    · subst k
      norm_num
      grind
    · have hk : 1 < (k : ℝ) := by exact_mod_cast h
      grind
  refine ⟨inv, swap, ?_, fun γ => (classify γ).1, ?_,
    fun γ => (classify γ).2.1, fun γ => (classify γ).2.2, ?_⟩
  · rintro ⟨i,k⟩
    rw [(classify _).1]
    have hn : ¬ b.IsPos a := by
      rcases pos a with h|h
      · linarith [h.2]
      · exact h.1
    change _ ↔ (b.IsPos i ∧ 0 ≤ k) ∨ (i = a ∧ 2 ≤ k) ∨ (¬b.IsPos i ∧ i ≠ a ∧ 1 ≤ k)
    simp only [isPosAffRoot]
    grind
  · intro γ
    constructor
    · intro h
      exact ⟨((classify γ).1.mp h).1,
        ((classify _).1.mp ((fixed γ).symm ▸ h : 0 < affRootEval P x (affineReflection P θ γ))).1⟩
    · rintro ⟨h,h'⟩
      apply (classify γ).1.mpr
      refine ⟨h, ?_⟩
      rintro rfl
      rw [swap] at h'
      norm_num [isPosAffRoot] at h'
  · rintro ⟨i,k⟩ ⟨j,l⟩ β h₁ h₂ e
    change 0 ≤ (k : ℝ) + L (P.root i) at h₁
    change 0 < (l : ℝ) + L (P.root j) at h₂
    change 0 < ((k+l : ℤ) : ℝ) + L (P.root β)
    change P.root β = P.root i + P.root j at e
    rw [Int.cast_add, e, map_add]
    linarith
