import OMAStatements.S_mo_421838
import Mathlib

/-!
We compute the values of `form` and `cometric` on the four kinds of slot pairs, split every sum
over `Fin n ⊕ Fin n` into its two halves, and observe that only two blocks survive; each equals
the claimed sum (using `I * I = -1`), so their average is that sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421838.main := by
  intro n H A B _
  have f1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      OMA.S_mo_421838.form M (Sum.inl i) (Sum.inr j) = Complex.I * M i j := by
    intro M i j
    simp [OMA.S_mo_421838.form, OMA.S_mo_421838.wedge, OMA.S_mo_421838.dz,
      OMA.S_mo_421838.dbar]
  have f2 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      OMA.S_mo_421838.form M (Sum.inr j) (Sum.inl i) = -(Complex.I * M i j) := by
    intro M i j
    simp [OMA.S_mo_421838.form, OMA.S_mo_421838.wedge, OMA.S_mo_421838.dz,
      OMA.S_mo_421838.dbar]
  have f3 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      OMA.S_mo_421838.form M (Sum.inl i) (Sum.inl j) = 0 := by
    intro M i j
    simp [OMA.S_mo_421838.form, OMA.S_mo_421838.wedge, OMA.S_mo_421838.dz,
      OMA.S_mo_421838.dbar]
  have f4 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      OMA.S_mo_421838.form M (Sum.inr i) (Sum.inr j) = 0 := by
    intro M i j
    simp [OMA.S_mo_421838.form, OMA.S_mo_421838.wedge, OMA.S_mo_421838.dz,
      OMA.S_mo_421838.dbar]
  have c1 : ∀ i j : Fin n,
      OMA.S_mo_421838.cometric H (Sum.inl i) (Sum.inr j) = H i j := fun _ _ => rfl
  have c2 : ∀ i j : Fin n,
      OMA.S_mo_421838.cometric H (Sum.inr j) (Sum.inl i) = H i j := fun _ _ => rfl
  have c3 : ∀ i j : Fin n,
      OMA.S_mo_421838.cometric H (Sum.inl i) (Sum.inl j) = 0 := fun _ _ => rfl
  have c4 : ∀ i j : Fin n,
      OMA.S_mo_421838.cometric H (Sum.inr i) (Sum.inr j) = 0 := fun _ _ => rfl
  have hX : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      H i k * H l j * (Complex.I * A i j) * -(Complex.I * B l k)) =
      ∑ i, ∑ j, ∑ d, ∑ k, H i d * H k j * A i j * B k d :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        linear_combination (-(H i k * H l j * A i j * B l k)) * Complex.I_mul_I
  have hY : (∑ j : Fin n, ∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
      H l j * H i k * -(Complex.I * A i j) * (Complex.I * B l k)) =
      ∑ i, ∑ j, ∑ d, ∑ k, H i d * H k j * A i j * B k d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      linear_combination (-(H i k * H l j * A i j * B l k)) * Complex.I_mul_I
  unfold OMA.S_mo_421838.exteriorPair
  simp only [Fintype.sum_sum_type, f1, f2, f3, f4, c1, c2, c3, c4, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  rw [hX, hY]
  ring
