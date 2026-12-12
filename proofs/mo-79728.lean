import OMAStatements.S_mo_79728
import Mathlib

/-!
All parts are elementary. The recursive `eulerPoly n x` equals the finite product
`∏ i, x i`; multiplicativity, invariance under a transposition (reindexing by
`Equiv.swap`), `p_n = e^2` and sign invariance follow. The witness for the sign
ambiguity is `x = (1, ..., 1)` and `y = (-1, 1, ..., 1)`.
-/

open OMA.S_mo_79728 in
theorem OMA.solution : type_of% @OMA.S_mo_79728.main := by
  have hprod : ∀ (R : Type) [CommRing R] (n : ℕ) (x : Fin n → R),
      eulerPoly n x = ∏ i, x i := by
    intro R _ n
    induction n with
    | zero =>
      intro x
      simp [eulerPoly]
    | succ k ih =>
      intro x
      rw [Fin.prod_univ_succ, ← ih]
      simp only [eulerPoly]
  have hmul : ∀ (R : Type) [CommRing R] (n : ℕ) (ε x : Fin n → R),
      eulerPoly n (fun i => ε i * x i) = eulerPoly n ε * eulerPoly n x := by
    intro R _ n ε x
    rw [hprod, hprod, hprod, Finset.prod_mul_distrib]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _
    refine ⟨?_, ?_⟩
    · intro h2 e he
      have h : (2 : F) * e = 0 := by linear_combination (-1 : F) * he
      exact (mul_eq_zero.mp h).resolve_left h2
    · intro h2
      refine ⟨1, one_ne_zero, ?_⟩
      linear_combination (-1 : F) * h2
  · intro R _ n ε x
    exact hmul R n ε x
  · intro R _ n ε x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hmul, h, one_mul]
    · rw [hmul, h, neg_one_mul]
  · intro R _ n a b x
    have hsw : swapFin a b x = fun i => x (Equiv.swap a b i) := by
      funext i
      unfold swapFin
      rw [Equiv.swap_apply_def]
      split_ifs <;> rfl
    rw [hsw, hprod, hprod]
    exact Equiv.prod_comp (Equiv.swap a b) x
  · intro R _ n x
    unfold topPontryagin
    have hsq : (fun i => x i ^ 2) = fun i => x i * x i := by
      funext i
      ring
    rw [hsq, hmul]
    ring
  · intro R _ n ε x hε
    unfold topPontryagin
    congr 1
    funext i
    show (ε i * x i) ^ 2 = x i ^ 2
    rcases hε i with h | h <;> rw [h] <;> ring
  · intro F _ h2 n hn
    have hx : eulerPoly n (fun _ : Fin n => (1 : F)) = 1 := by
      rw [hprod]
      simp
    have hy : eulerPoly n (fun i : Fin n => if i = ⟨0, hn⟩ then (-1 : F) else 1) = -1 := by
      rw [hprod]
      simp
    refine ⟨fun _ => 1, fun i => if i = ⟨0, hn⟩ then -1 else 1, ?_, ?_, ?_⟩
    · unfold topPontryagin
      congr 1
      funext i
      show (1 : F) ^ 2 = (if i = ⟨0, hn⟩ then (-1 : F) else 1) ^ 2
      split_ifs <;> ring
    · rw [hy, hx]
    · rw [hx, hy]
      intro h
      apply h2
      linear_combination h
  · intro HM HN g t e₁ e₂ hinj h₁ h₂
    exact hinj (h₁.trans h₂.symm)
  · intro HM HN _ _ g hadd hk e
    obtain ⟨k, hk, hk0⟩ := hk
    refine ⟨e + k, ?_, ?_⟩
    · intro h
      exact hk (add_left_cancel (h.trans (add_zero e).symm))
    · rw [hadd, hk0, add_zero]
