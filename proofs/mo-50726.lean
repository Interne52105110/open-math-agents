import OMAStatements.S_mo_50726
import Mathlib

/-!
Counterexample: take the cocycle with c = (0, single (-1) 1). Any c' in the kernel of the de Rham
half satisfies a two-step recursion whose coefficients never vanish, and c'.2 (-1) = 1 is forced,
so c'.2 is nonzero at every -1 + 2 j: its support would be infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_50726.main := by
  intro K _ _ _ h
  have hcyc : OMA.S_mo_50726.Cyc
      ((Finsupp.single (1 : ℤ) (-(1/2) : K), (0 : ℤ →₀ K)) : OMA.S_mo_50726.L K)
      ((Finsupp.single (-1 : ℤ) ((1/2) : K), (0 : ℤ →₀ K)))
      (((0 : ℤ →₀ K), Finsupp.single (-1 : ℤ) (1 : K))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      refine ⟨?_, rfl⟩
      simp only [Finsupp.single_apply]
      rw [if_neg (by omega)]
    · refine ⟨?_, fun _ _ => rfl⟩
      intro n hn
      simp only [Finsupp.single_apply]
      rw [if_neg (by omega)]
    · intro n
      by_cases h1 : n = 1
      · subst h1
        norm_num [OMA.S_mo_50726.D, Finsupp.single_apply]
      by_cases h2 : n = -1
      · subst h2
        norm_num [OMA.S_mo_50726.D, Finsupp.single_apply]
      have h3 : (-1 : ℤ) ≠ n := fun e => h2 e.symm
      have h4 : (1 : ℤ) ≠ n := fun e => h1 e.symm
      have h5 : (-1 : ℤ) ≠ n - 2 := by omega
      simp [OMA.S_mo_50726.D, h3, h4, h5]
  obtain ⟨-, -, c', a, b, -, hD, hUa, hVb, -, -, hcc⟩ := h _ _ _ hcyc
  have hrel : ∀ n : ℤ, ((n:K) - 2 + 3/2) * c'.2 (n-2) - ((n:K) + 1/2) * c'.2 n = 0 := by
    intro n
    exact congrArg Prod.fst (hD n)
  have hg : c'.2 (-1) = 1 := by
    have e := congrArg (fun f : OMA.S_mo_50726.L K => f.2 (-1)) hcc
    simp only [Prod.snd_sub, Finsupp.sub_apply, Finsupp.single_eq_same] at e
    rw [hVb.2 (-1) (by norm_num), (hUa (-1) (by norm_num)).2] at e
    linear_combination -e
  have claim : ∀ j : ℕ, c'.2 (-1 + 2 * (j:ℤ)) ≠ 0 := by
    intro j
    induction j with
    | zero => simp [hg]
    | succ j ih =>
      have hr := hrel (-1 + 2 * ((j:ℤ) + 1))
      have hidx : (-1 + 2 * ((j:ℤ) + 1)) - 2 = -1 + 2 * (j:ℤ) := by ring
      rw [hidx] at hr
      have hne : ((((-1 + 2 * ((j:ℤ) + 1)) : ℤ) : K) - 2 + 3/2) ≠ 0 := by
        have h2 : (((2 * (-1 + 2 * ((j:ℤ) + 1)) - 1 : ℤ)) : K) ≠ 0 := by
          exact_mod_cast (show (2 * (-1 + 2 * ((j:ℤ) + 1)) - 1 : ℤ) ≠ 0 by omega)
        intro h0
        apply h2
        push_cast at h0 ⊢
        linear_combination 2 * h0
      push_cast
      intro h0
      rw [h0, mul_zero, sub_zero] at hr
      exact mul_ne_zero hne ih hr
  have hinj : Function.Injective (fun j : ℕ => (-1 + 2 * (j:ℤ))) := by
    intro x y hxy
    simp only at hxy
    omega
  exact Set.infinite_of_injective_forall_mem hinj
    (fun j => Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (claim j))) c'.2.support.finite_toSet
