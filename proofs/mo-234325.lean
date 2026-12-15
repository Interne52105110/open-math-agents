import OMAStatements.S_mo_234325
import Mathlib

/-!
Contract the cyclic cocycle sum in all three indices with the inverse matrix.
Each contraction is injective, and the remaining two factors give the three
Yang-Baxter terms. Jacobi gives the coboundary case. For the examples use a
diagonal matrix and upper triangular matrix units.
-/

open OMA.S_mo_234325 in
theorem OMA.solution : type_of% @OMA.S_mo_234325.main := by
  have corr : ∀ {k : Type} [Field k] {m : ℕ} (L : LieStruct k m) (B R : Fin m → Fin m → k),
      IsSkew B → IsSkew R → IsMatInv B R → (Is2Cocycle L B ↔ IsCYBE L R) := by
    intro k _ m L B R hB hR hI
    have inj (f : Fin m → k) (h : ∀ a, ∑ i, R i a * f i = 0) (j : Fin m) : f j = 0 := by
      calc
        f j = ∑ i, (∑ a, R i a * B a j) * f i := by simp [hI.2]
        _ = ∑ a, B a j * ∑ i, R i a * f i := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by simp [h]
    let T := fun i j l => ∑ s, L.c i j s * B s l
    let U := fun i j l => T i j l + T j l i + T l i j
    let V := fun a b c => ∑ i, ∑ j, R i a * R j b * L.c i j c
    have contract (a b c : Fin m) :
        (∑ i, R i a * ∑ j, R j b * ∑ l, R l c * T i j l) = V a b c := by
      have aux (i j : Fin m) : (∑ l, R l c * T i j l) = L.c i j c := by
        unfold T
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [show ∀ s l, R l c * (L.c i j s * B s l) =
          L.c i j s * (B s l * R l c) from fun s l => by ring, ← Finset.mul_sum, hI.1]
        simp
      simp only [aux, V, Finset.mul_sum, mul_assoc]
    have rot (a b c : Fin m) (g : Fin m → Fin m → Fin m → k) :
        (∑ i, R i a * ∑ j, R j b * ∑ l, R l c * g j l i) =
        ∑ j, R j b * ∑ l, R l c * ∑ i, R i a * g j l i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    have key (a b c : Fin m) :
        (∑ i, R i a * ∑ j, R j b * ∑ l, R l c * U i j l) =
        ∑ p, ∑ q, (R p b * R q c * L.c p q a +
          R a p * R q c * L.c p q b + R a p * R b q * L.c p q c) := by
      have mid : V c a b = ∑ p, ∑ q, R a p * R q c * L.c p q b := by
        unfold V
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        rw [hR p a, L.skew q p b]
        ring
      have last : V a b c = ∑ p, ∑ q, R a p * R b q * L.c p q c := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        rw [hR p a, hR q b, neg_mul_neg]
      simp only [U, mul_add, Finset.sum_add_distrib]
      rw [rot a b c T, rot a b c (fun i j l => T j l i), rot b c a T,
        contract, contract, contract, mid, last]
      unfold V
      ring
    constructor
    · intro h
      refine ⟨hR, fun a b c => ?_⟩
      have hu (i j l : Fin m) : U i j l = 0 := by
        simpa only [U, T, Finset.sum_add_distrib] using h.2 i j l
      rw [← key]
      simp [hu]
    · intro h
      refine ⟨hB, fun i j l => ?_⟩
      have hu : U i j l = 0 :=
        inj (U i j) (fun c => inj (fun y => ∑ z, R z c * U i y z)
          (fun b => inj (fun x => ∑ y, R y b * ∑ z, R z c * U x y z)
            (fun a => (key a b c).trans (h.2 a b c)) i) j) l
      simpa only [U, T, Finset.sum_add_distrib] using hu
  have cob : ∀ {k : Type} [Field k] {m : ℕ} (L : LieStruct k m) (ℓ : Fin m → k),
      Is2Cocycle L (coboundaryForm L ℓ) ∧
      ∀ R, IsSkew R → IsMatInv (coboundaryForm L ℓ) R → IsCYBE L R := by
    intro k _ m L ℓ
    have hc : Is2Cocycle L (coboundaryForm L ℓ) := by
      constructor
      · intro i j
        simp only [coboundaryForm, L.skew i j, neg_mul, Finset.sum_neg_distrib]
      · intro i j l
        simp only [coboundaryForm, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro t _
        simp only [← mul_assoc, ← add_mul, ← Finset.sum_mul, L.jacobi, zero_mul]
    exact ⟨hc, fun R hr hi => (corr L _ R hc.1 hr hi).mp hc⟩
  refine ⟨corr, cob, ?_, ?_⟩
  · let d : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j s =>
      if i = 0 ∧ j = 1 ∧ s = 1 then 2 else if i = 1 ∧ j = 0 ∧ s = 1 then -2 else 0
    let L : LieStruct ℚ 2 := ⟨d, by decide +kernel, by decide +kernel⟩
    let e : Fin 2 → SL3 := fun i =>
      ⟨fun u v => if i = 0 then (if u = 0 ∧ v = 0 then 1 else
        if u = 1 ∧ v = 1 then -1 else 0)
        else if u = 0 ∧ v = 1 then 1 else 0,
        by fin_cases i <;> decide +kernel⟩
    let ℓ : Fin 2 → ℚ := fun i => if i = 1 then 1 else 0
    let R : Fin 2 → Fin 2 → ℚ := fun i j =>
      if i = 0 ∧ j = 1 then -1/2 else if i = 1 ∧ j = 0 then 1/2 else
      0
    have hr : IsSkew R := by unfold IsSkew; decide +kernel
    have hi : IsMatInv (coboundaryForm L ℓ) R := by unfold IsMatInv; decide +kernel
    refine ⟨L, e, ℓ, R, ⟨?_, ?_⟩, hr, hi, (cob L ℓ).2 R hr hi⟩
    · intro f hf i
      fin_cases i
      · simpa [e, Fin.sum_univ_succ] using hf 0 0
      · simpa [e, Fin.sum_univ_succ] using hf 0 1
    · decide +kernel
  · let d : Fin 4 → Fin 4 → Fin 4 → ℚ := fun i j s =>
      if i = 0 ∧ j = s ∧ s ≠ 0 then (if s = 1 then 2 else 1)
      else if j = 0 ∧ i = s ∧ s ≠ 0 then (if s = 1 then -2 else -1)
      else if i = 2 ∧ j = 3 ∧ s = 1 then 1
      else if i = 3 ∧ j = 2 ∧ s = 1 then -1 else 0
    let L : LieStruct ℚ 4 := ⟨d, by decide +kernel, by decide +kernel⟩
    let e : Fin 4 → SL3 := fun i =>
      ⟨fun u v => if i = 0 then (if u = 0 ∧ v = 0 then 1 else
        if u = 2 ∧ v = 2 then -1 else 0)
        else if (i = 1 ∧ u = 0 ∧ v = 2) ∨ (i = 2 ∧ u = 0 ∧ v = 1) ∨ (i = 3 ∧ u = 1 ∧ v = 2) then 1 else 0,
        by fin_cases i <;> decide +kernel⟩
    let ℓ : Fin 4 → ℚ := fun i => if i = 1 then 1 else 0
    let R : Fin 4 → Fin 4 → ℚ := fun i j =>
      if i = 0 ∧ j = 1 then -1/2 else if i = 1 ∧ j = 0 then 1/2 else
      if i = 2 ∧ j = 3 then -1 else if i = 3 ∧ j = 2 then 1 else 0
    have hr : IsSkew R := by unfold IsSkew; decide +kernel
    have hi : IsMatInv (coboundaryForm L ℓ) R := by unfold IsMatInv; decide +kernel
    refine ⟨L, e, ℓ, R, ⟨?_, ?_⟩, hr, hi, (cob L ℓ).2 R hr hi⟩
    · intro f hf i
      fin_cases i
      · simpa [e, Fin.sum_univ_succ] using hf 0 0
      · simpa [e, Fin.sum_univ_succ] using hf 0 2
      · simpa [e, Fin.sum_univ_succ] using hf 0 1
      · simpa [e, Fin.sum_univ_succ] using hf 1 2
    · decide +kernel
