import OMAStatements.S_mo_293474
import Mathlib

/-!
The three claims hold for arbitrary functions on G; nothing about the walk is used. The fibre sums
of d are those of l plus those of r, which gives the triangle inequality, and the Cauchy-Schwarz
inequality over the fibres, with weights the fibre sizes (which add up to the size of G), bounds
the observed norm of r by the square root of |G| times its energy. Cauchy-Schwarz inside each fibre
bounds the energy by the sum of squares, and the last identity is the expansion of a square of a
linear combination followed by an exchange of finite sums.
-/

open OMA.S_mo_293474 in
private lemma mo_293474_tri (G H : Type) [Fintype G] [Fintype H] [DecidableEq H]
    (F : G → H) (d l : G → ℝ) :
    observed F d ≤ observed F l + observed F (fun g => d g - l g) := by
  show ∑ h, |push F d h| ≤ ∑ h, |push F l h| + ∑ h, |push F (fun g => d g - l g) h|
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun h _ => ?_)
  have e : push F d h = push F l h + push F (fun g => d g - l g) h := by
    show ∑ g ∈ fiber F h, d g = ∑ g ∈ fiber F h, l g + ∑ g ∈ fiber F h, (d g - l g)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  rw [e]
  exact abs_add_le _ _

open OMA.S_mo_293474 in
private lemma mo_293474_cs (G H : Type) [Fintype G] [Fintype H] [DecidableEq H]
    (F : G → H) (r : G → ℝ) :
    observed F r ≤ Real.sqrt ((Fintype.card G : ℝ) * energy F r) := by
  have key : (∑ h, |push F r h|) ^ 2 ≤
      (∑ h, (push F r h) ^ 2 / ((fiber F h).card : ℝ)) * ∑ h, ((fiber F h).card : ℝ) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun h _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (fun h _ => Nat.cast_nonneg _) (fun h _ => ?_)
    show |push F r h| ^ 2 ≤
      push F r h ^ 2 / ((fiber F h).card : ℝ) * ((fiber F h).card : ℝ)
    rw [sq_abs]
    by_cases hc : ((fiber F h).card : ℝ) = 0
    · have hemp : fiber F h = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hc)
      have hp : push F r h = 0 := by
        show ∑ g ∈ fiber F h, r g = 0
        rw [hemp]
        exact Finset.sum_empty
      rw [hp]
      simp
    · exact (div_mul_cancel₀ (push F r h ^ 2) hc).ge
  have hcard : ∑ h, ((fiber F h).card : ℝ) = (Fintype.card G : ℝ) := by
    have h1 : (Finset.univ : Finset G).card =
        ∑ b ∈ (Finset.univ : Finset H), (fiber F b).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
    rw [← Finset.card_univ, h1, Nat.cast_sum]
  have hsq : observed F r ^ 2 ≤ (Fintype.card G : ℝ) * energy F r := by
    have h2 := key
    rw [hcard] at h2
    exact h2.trans (le_of_eq (mul_comm _ _))
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

open OMA.S_mo_293474 in
private lemma mo_293474_energy (G H : Type) [Fintype G] [Fintype H] [DecidableEq H]
    (F : G → H) (r : G → ℝ) : energy F r ≤ ∑ g, r g ^ 2 := by
  have h1 : ∀ h : H, (push F r h) ^ 2 / ((fiber F h).card : ℝ) ≤ ∑ g ∈ fiber F h, r g ^ 2 := by
    intro h
    have hcs : (∑ g ∈ fiber F h, r g) ^ 2 ≤
        ((fiber F h).card : ℝ) * ∑ g ∈ fiber F h, r g ^ 2 := sq_sum_le_card_mul_sum_sq
    by_cases hc : ((fiber F h).card : ℝ) = 0
    · rw [hc, div_zero]
      exact Finset.sum_nonneg (fun g _ => sq_nonneg _)
    · have hpos : (0 : ℝ) < (fiber F h).card := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc)
      rw [div_le_iff₀ hpos]
      exact hcs.trans (le_of_eq (mul_comm _ _))
  calc energy F r = ∑ h, (push F r h) ^ 2 / ((fiber F h).card : ℝ) := rfl
    _ ≤ ∑ h, ∑ g ∈ fiber F h, r g ^ 2 := Finset.sum_le_sum (fun h _ => h1 h)
    _ = ∑ g, r g ^ 2 := Finset.sum_fiberwise Finset.univ F (fun g => r g ^ 2)

open OMA.S_mo_293474 in
private lemma mo_293474_gram (G H I : Type) [Fintype G] [Fintype H] [DecidableEq H] [Fintype I]
    (F : G → H) (r : G → ℝ) (a : I → ℝ) (φ : I → G → ℝ)
    (hr : ∀ g, r g = ∑ i, a i * φ i g) :
    energy F r = ∑ i, ∑ j, a i * a j * gram F φ i j := by
  have hp : ∀ h, push F r h = ∑ i, a i * push F (φ i) h := by
    intro h
    show ∑ g ∈ fiber F h, r g = ∑ i, a i * ∑ g ∈ fiber F h, φ i g
    have e : ∑ g ∈ fiber F h, r g = ∑ g ∈ fiber F h, ∑ i, a i * φ i g :=
      Finset.sum_congr rfl (fun g _ => hr g)
    rw [e, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  have e1 : ∀ h, (push F r h) ^ 2 / ((fiber F h).card : ℝ) =
      ∑ i, ∑ j, a i * a j *
        (push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)) := by
    intro h
    rw [hp h, sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have e2 : ∑ h, (push F r h) ^ 2 / ((fiber F h).card : ℝ) =
      ∑ h, ∑ i, ∑ j, a i * a j *
        (push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)) :=
    Finset.sum_congr rfl (fun h _ => e1 h)
  show ∑ h, (push F r h) ^ 2 / ((fiber F h).card : ℝ) =
    ∑ i, ∑ j, a i * a j *
      ∑ h, push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)
  rw [e2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact (Finset.mul_sum _ _ _).symm

open OMA.S_mo_293474 in
theorem OMA.solution : type_of% @OMA.S_mo_293474.main := by
  intro G H _ _ _ _ _ Q F _ k _ _ _ _ l
  exact ⟨(mo_293474_tri G H F (discrepancy Q k) l).trans
      (add_le_add (le_refl _) (mo_293474_cs G H F _)),
    mo_293474_energy G H F _,
    fun I _ a φ hr => mo_293474_gram G H I F _ a φ hr⟩
