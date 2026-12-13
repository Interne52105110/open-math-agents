import OMAStatements.S_mo_398376
import Mathlib

/-!
Reindex the square sum by a permutation of the disjoint union.
Split a vector by zeroing its natural-number coordinates and taking the remainder.
-/

theorem OMA.solution : type_of% @OMA.S_mo_398376.main := by
  intro H _
  let V := lp (fun _ : H ⊕ ℕ => ℂ) 2
  let e (h : H) := Equiv.sumCongr (Equiv.mulLeft h⁻¹) (Equiv.refl ℕ)
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  let P (h : H) : V →ₗᵢ[ℂ] V :=
    { toFun := fun f => ⟨fun i => f (e h i), by
        apply (memℓp_gen_iff hp).mpr
        exact (e h).summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp f))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := by
        intro f
        rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
        exact congrArg (fun x : ℝ => x ^ (1 / (2 : ENNReal).toReal))
          ((e h).tsum_eq (fun i => ‖f i‖ ^ (2 : ENNReal).toReal)) }
  let A : Submodule ℂ V :=
    { carrier := {f | ∀ n : ℕ, f (.inr n) = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun {f g} hf hg n => by simp [hf n, hg n]
      smul_mem' := fun c {f} hf n => by
        change c • (f (.inr n)) = 0
        rw [hf n, smul_zero] }
  let B : Submodule ℂ V :=
    { carrier := {f | ∀ x : H, f (.inl x) = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun {f g} hf hg x => by simp [hf x, hg x]
      smul_mem' := fun c {f} hf x => by
        change c • (f (.inl x)) = 0
        rw [hf x, smul_zero] }
  refine ⟨P, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, A, B, ?_, ?_, ?_⟩
  · intro f
    apply lp.ext
    funext i
    change f (e 1 i) = f i
    cases i <;> simp [e]
  · intro g h f
    apply lp.ext
    funext i
    change f (e (g * h) i) = f (e h (e g i))
    cases i <;> simp [e, mul_assoc]
  · intro f hf g hg
    rw [lp.inner_eq_tsum]
    refine Eq.trans (b := ∑' _i : H ⊕ ℕ, (0 : ℂ)) (tsum_congr ?_) (by simp)
    rintro (x | n)
    · rw [show g (.inl x) = 0 from hg x, inner_zero_right]
    · rw [show f (.inr n) = 0 from hf n, inner_zero_left]
  · intro h
    refine ⟨fun f hf n => hf n, ?_⟩
    intro g hg
    apply lp.ext
    funext i
    cases i with
    | inl x => exact (hg (h⁻¹ * x)).trans (hg x).symm
    | inr n => rfl
  · intro f
    let u : V := ⟨Sum.elim (fun x => f (.inl x)) (fun _ => 0), by
      apply (lp.memℓp f).mono'
      rintro (x | n)
      · exact le_rfl
      · exact (norm_zero (E := ℂ)).le.trans (norm_nonneg _)⟩
    refine ⟨u, fun _ => rfl, f - u, ?_, by abel⟩
    intro x
    exact sub_self (f (.inl x))
