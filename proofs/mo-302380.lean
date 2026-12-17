import OMAStatements.S_mo_302380
import Mathlib

/-!
Embed the parameter set into the basis indices and change each proposed
functional on its own index. The off-diagonal entries grow as square roots.
-/

open OMA.S_mo_302380 in
theorem OMA.solution : type_of% @OMA.S_mo_302380.main := by
  constructor
  · intro I j hj
    have hc : Cardinal.mk (ℕ → ℂ) ≤ Cardinal.mk ℂ := by
      rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mk_complex,
        Cardinal.continuum_power_aleph0]
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hc
    have aux (H : Type) (a : H → I) (ha : Function.Injective a) :
        ¬ ∃ f : H → Dual I, Function.Surjective f := by
      classical
      rintro ⟨f,hf⟩
      let g : H → ℂ := fun x => f x (Finsupp.single (a x) 1) + 1
      let b := Function.extend a g (fun _ => 0)
      obtain ⟨x,hx⟩ := hf (Finsupp.linearCombination ℂ b)
      have h := DFunLike.congr_fun hx (Finsupp.single (a x) 1)
      rw [Finsupp.linearCombination_single, one_smul] at h
      unfold b at h
      rw [ha.extend_apply] at h
      exact one_ne_zero (add_left_cancel ((add_zero (f x (Finsupp.single (a x) 1))).trans h) : (0 : ℂ) = 1).symm
    refine ⟨aux ℂ j hj, aux Fock (fun x => j (e x.val)) ?_, ?_⟩
    · intro x y he
      exact Subtype.ext (e.injective (hj he))
    · intro H a ha
      exact aux H (fun x => j (e (a x))) (hj.comp (e.injective.comp ha))
  · refine ⟨fun m n => add_comm _ _, ?_, ?_, ?_⟩
    · norm_num [fieldEntry]
    · norm_num [fieldEntry]
    · intro C
      obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
      refine ⟨n+1,n,?_⟩
      have h : n ≠ n + 1 + 1 := by omega
      simp only [fieldEntry, if_neg h, add_zero]
      exact lt_of_le_of_lt (le_abs_self C) (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg C) (by linarith))

