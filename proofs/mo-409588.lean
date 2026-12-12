import OMAStatements.S_mo_409588
import Mathlib

/-!
At integral turns of the first component, the second component runs through
irrational multiples of a turn. Density follows from the subgroup generated
by one and the square root of two.
-/

open OMA.S_mo_409588 Complex Real in
theorem OMA.solution : type_of% @OMA.S_mo_409588.main := by
  let S := Set.range (fun t : ℝ => irrFlow t (1,1))
  have hn : ((1 : ℂ),(-1 : ℂ)) ∉ S := by
    rintro ⟨t,ht⟩
    simp [irrFlow] at ht
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp ht.1
    have h := Complex.exp_eq_one_iff.mp (show Complex.exp
        (I * ↑(Real.sqrt 2 * t) + I * ↑(Real.sqrt 2 * t)) = 1 by
      rw [Complex.exp_add, Complex.ofReal_mul, ht.2]; norm_num)
    obtain ⟨m,hm⟩ := h
    have a := congrArg Complex.im hn
    have b := congrArg Complex.im hm
    simp at a b
    have nz : (n : ℝ) ≠ 0 := by
      intro e
      rw [e, zero_mul] at a
      have h' := ht.2
      norm_num [a] at h'
    apply irrational_sqrt_two
    refine ⟨(m : ℚ) / (2 * n), ?_⟩
    push_cast
    rw [div_eq_iff (by positivity)]
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [a] at b
    linarith
  have hc : ((1 : ℂ),(-1 : ℂ)) ∈ closure S := by
    let A : AddSubgroup ℝ :=
      { carrier := {x | ∃ n m : ℤ, x = n * Real.sqrt 2 + m}
        zero_mem' := ⟨0,0,by simp⟩
        add_mem' := by
          rintro _ _ ⟨n,m,rfl⟩ ⟨k,l,rfl⟩
          exact ⟨n+k,m+l,by push_cast; ring⟩
        neg_mem' := by
          rintro _ ⟨n,m,rfl⟩
          exact ⟨-n,-m,by push_cast; ring⟩ }
    have hd : Dense (A : Set ℝ) := by
      have h : Dense (AddSubgroup.closure {Real.sqrt 2,1} : Set ℝ) :=
        dense_addSubgroupClosure_pair_iff.mpr (by rw [div_one]; exact irrational_sqrt_two)
      apply h.mono
      rw [SetLike.coe_subset_coe, AddSubgroup.closure_le, Set.pair_subset_iff]
      exact ⟨⟨1,0,by simp⟩,⟨0,1,by simp⟩⟩
    let F := fun x : ℝ => ((1 : ℂ), Complex.exp (x * (2 * π * I)))
    have hf : Continuous F := by unfold F; fun_prop
    have sub : F '' (A : Set ℝ) ⊆ S := by
      rintro _ ⟨x,⟨n,m,rfl⟩,rfl⟩
      refine ⟨n * (2 * π), ?_⟩
      dsimp [irrFlow,F]
      push_cast
      rw [mul_one, mul_one, add_mul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        mul_one, show I * (n * (2 * (π : ℂ))) = n * (2 * π * I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
      congr 2
      ring
    have he : F (1/2) = (1,-1) := by
      dsimp [F]
      push_cast
      rw [show (1 : ℂ)/2 * (2 * π * I) = π * I by ring, Complex.exp_pi_mul_I]
    rw [← he]
    exact closure_mono sub (image_closure_subset_closure_image hf ⟨_, hd (1/2), rfl⟩)
  refine ⟨?_, ?_, hn, hc, fun h => hn (closure_minimal (Set.Subset.refl S) h hc)⟩
  · intro p
    simp [irrFlow]
  · intro s t p
    simp [irrFlow, mul_add, Complex.exp_add, mul_assoc]
