import OMAStatements.S_mo_467342
import Mathlib

/-!
The derivation `D` is an additive map killing signs, so all identities are telescoping sums.
Part 1 follows from the recursion `Θ_k + D Θ_{k+1} = ω_{k+1}` and `E + D Θ_0 = ω_0`; Part 2 sums
it against `D^k Q`; Part 3 is a telescoping sum; Part 4 is a downward induction; Part 5 uses
`d_{H,1} d_{H,2} = d_{H,2} d_{H,1}`, and the witness is `ℤ` with zero derivations.
-/

open OMA.S_mo_467342 in
theorem OMA.solution : type_of% @OMA.S_mo_467342.main := by
  have hD0 : ∀ (R : DiffRing), R.D 0 = 0 := fun R => map_zero (AddMonoidHom.mk' R.D R.D_add)
  have hDneg : ∀ (R : DiffRing) (a : R.carrier), R.D (-a) = -R.D a :=
    fun R a => map_neg (AddMonoidHom.mk' R.D R.D_add) a
  have hDsum : ∀ (R : DiffRing) (s : Finset ℕ) (f : ℕ → R.carrier),
      R.D (∑ i ∈ s, f i) = ∑ i ∈ s, R.D (f i) :=
    fun R s f => map_sum (AddMonoidHom.mk' R.D R.D_add) f s
  have hDsign : ∀ (R : DiffRing) (m : ℕ) (a : R.carrier),
      R.D ((-1) ^ m * a) = (-1) ^ m * R.D a := by
    intro R m a
    rcases neg_one_pow_eq_or R.carrier m with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, hDneg]
  have hIadd : ∀ (R : DiffRing) (k : ℕ) (a b : R.carrier),
      iterD R k (a + b) = iterD R k a + iterD R k b := by
    intro R k a b
    induction k with
    | zero => rfl
    | succ k ih =>
      show R.D (iterD R k (a + b)) = R.D (iterD R k a) + R.D (iterD R k b)
      rw [ih, R.D_add]
  have hIzero : ∀ (R : DiffRing) (k : ℕ), iterD R k 0 = 0 := by
    intro R k
    induction k with
    | zero => rfl
    | succ k ih =>
      show R.D (iterD R k 0) = 0
      rw [ih, hD0]
  have hIcomm : ∀ (R : DiffRing) (k : ℕ) (a : R.carrier), iterD R k (R.D a) = R.D (iterD R k a) := by
    intro R k a
    induction k with
    | zero => rfl
    | succ k ih =>
      show R.D (iterD R k (R.D a)) = R.D (R.D (iterD R k a))
      rw [ih]
  -- Part 1
  have P1 : ∀ (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier),
      HasOrderLe R r ω →
      (∀ j : ℕ, r ≤ j → boundaryCurrent R r ω j = 0) ∧
      (∀ j : ℕ, ω j = sourceForm R (eulerLagrange R r ω) j +
        horizDiff R (boundaryCurrent R r ω) j) := by
    intro R r ω hω
    have hz : ∀ j : ℕ, r ≤ j → boundaryCurrent R r ω j = 0 := by
      intro j hj
      unfold boundaryCurrent
      rw [if_neg (by omega)]
    have hrec : ∀ k, boundaryCurrent R r ω k + R.D (boundaryCurrent R r ω (k + 1)) = ω (k + 1) := by
      intro k
      by_cases hk : k + 1 < r
      · unfold boundaryCurrent
        rw [if_pos (by omega), if_pos hk, hDsum]
        have hrk : r - k = (r - (k + 1)) + 1 := by omega
        rw [hrk, Finset.sum_range_succ']
        have hterm : ∀ m, (-1 : R.carrier) ^ (m + 1) * iterD R (m + 1) (ω (k + 1 + (m + 1))) +
            R.D ((-1) ^ m * iterD R m (ω (k + 1 + 1 + m))) = 0 := by
          intro m
          rw [hDsign, show k + 1 + 1 + m = k + 1 + (m + 1) by omega]
          show (-1 : R.carrier) ^ (m + 1) * R.D (iterD R m (ω (k + 1 + (m + 1)))) +
            (-1) ^ m * R.D (iterD R m (ω (k + 1 + (m + 1)))) = 0
          ring
        rw [add_right_comm, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun m _ => hterm m),
          Finset.sum_const_zero, zero_add, pow_zero, one_mul]
        rfl
      · rw [hz (k + 1) (by omega), hD0, add_zero]
        by_cases hk' : k < r
        · unfold boundaryCurrent
          rw [if_pos hk', show r - k = 1 by omega, Finset.sum_range_one, pow_zero, one_mul]
          rfl
        · rw [hz k (by omega), hω (k + 1) (by omega)]
    have hE : eulerLagrange R r ω + R.D (boundaryCurrent R r ω 0) = ω 0 := by
      unfold eulerLagrange boundaryCurrent
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · subst h0
        rw [if_neg (lt_irrefl 0), hD0, add_zero, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, pow_zero, one_mul]
        rfl
      · rw [if_pos hpos, hDsum, Nat.sub_zero, Finset.sum_range_succ', add_right_comm,
          ← Finset.sum_add_distrib]
        have hterm : ∀ m, (-1 : R.carrier) ^ (m + 1) * iterD R (m + 1) (ω (m + 1)) +
            R.D ((-1) ^ m * iterD R m (ω (0 + 1 + m))) = 0 := by
          intro m
          rw [hDsign, show 0 + 1 + m = m + 1 by omega]
          show (-1 : R.carrier) ^ (m + 1) * R.D (iterD R m (ω (m + 1))) +
            (-1) ^ m * R.D (iterD R m (ω (m + 1))) = 0
          ring
        rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_const_zero, zero_add, pow_zero,
          one_mul]
        rfl
    refine ⟨hz, fun j => ?_⟩
    cases j with
    | zero =>
      show ω 0 = eulerLagrange R r ω + R.D (boundaryCurrent R r ω 0)
      exact hE.symm
    | succ k =>
      show ω (k + 1) = 0 + (R.D (boundaryCurrent R r ω (k + 1)) + boundaryCurrent R r ω k)
      rw [zero_add]
      exact ((add_comm _ _).trans (hrec k)).symm
  -- Part 2
  have P2 : ∀ (R : DiffRing) (r : ℕ) (Q : R.carrier) (ω : ℕ → R.carrier),
      HasOrderLe R r ω →
      contractEvol R r Q ω =
        eulerLagrange R r ω * Q + R.D (contractEvol R r Q (boundaryCurrent R r ω)) := by
    intro R r Q ω hω
    obtain ⟨hz, hid⟩ := P1 R r ω hω
    generalize boundaryCurrent R r ω = Θ at hz hid ⊢
    generalize eulerLagrange R r ω = E at hid ⊢
    have hw : ∀ k, ω (k + 1) * iterD R (k + 1) Q =
        R.D (Θ (k + 1)) * iterD R (k + 1) Q + Θ k * R.D (iterD R k Q) := by
      intro k
      rw [hid (k + 1)]
      show (0 + (R.D (Θ (k + 1)) + Θ k)) * R.D (iterD R k Q) =
        R.D (Θ (k + 1)) * R.D (iterD R k Q) + Θ k * R.D (iterD R k Q)
      ring
    have hω0 : ω 0 = E + R.D (Θ 0) := hid 0
    have h1 : ∑ k ∈ Finset.range (r + 1), ω k * iterD R k Q =
        ∑ k ∈ Finset.range r, ω (k + 1) * iterD R (k + 1) Q + ω 0 * iterD R 0 Q :=
      Finset.sum_range_succ' _ _
    have h2 : ∑ k ∈ Finset.range (r + 1), R.D (Θ k) * iterD R k Q =
        ∑ k ∈ Finset.range r, R.D (Θ (k + 1)) * iterD R (k + 1) Q + R.D (Θ 0) * iterD R 0 Q :=
      Finset.sum_range_succ' _ _
    have h3 : ∑ k ∈ Finset.range (r + 1), Θ k * R.D (iterD R k Q) =
        ∑ k ∈ Finset.range r, Θ k * R.D (iterD R k Q) + Θ r * R.D (iterD R r Q) :=
      Finset.sum_range_succ _ _
    have h4 : ∑ k ∈ Finset.range r, ω (k + 1) * iterD R (k + 1) Q =
        ∑ k ∈ Finset.range r, R.D (Θ (k + 1)) * iterD R (k + 1) Q +
          ∑ k ∈ Finset.range r, Θ k * R.D (iterD R k Q) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => hw k)
    have h5 : R.D (∑ k ∈ Finset.range (r + 1), Θ k * iterD R k Q) =
        ∑ k ∈ Finset.range (r + 1), R.D (Θ k) * iterD R k Q +
          ∑ k ∈ Finset.range (r + 1), Θ k * R.D (iterD R k Q) := by
      rw [hDsum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => R.D_mul _ _)
    have hI0 : iterD R 0 Q = Q := rfl
    unfold contractEvol
    rw [h5, h1, h2, h3, h4, hz r le_rfl, hω0, hI0]
    ring
  -- Part 3
  have P3 : ∀ (R : DiffRing) (r : ℕ) (η : ℕ → R.carrier),
      HasOrderLe R r η → eulerLagrange R (r + 1) (horizDiff R η) = 0 := by
    intro R r η hη
    unfold eulerLagrange
    rw [Finset.sum_range_succ']
    have hterm : ∀ k, (-1 : R.carrier) ^ (k + 1) * iterD R (k + 1) (horizDiff R η (k + 1)) =
        (-1) ^ (k + 1) * iterD R (k + 1 + 1) (η (k + 1)) - (-1) ^ k * iterD R (k + 1) (η k) := by
      intro k
      show (-1 : R.carrier) ^ (k + 1) * iterD R (k + 1) (R.D (η (k + 1)) + η k) = _
      rw [hIadd, hIcomm]
      show (-1 : R.carrier) ^ (k + 1) * (R.D (iterD R (k + 1) (η (k + 1))) + iterD R (k + 1) (η k)) =
        (-1) ^ (k + 1) * R.D (iterD R (k + 1) (η (k + 1))) - (-1) ^ k * iterD R (k + 1) (η k)
      ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k),
      Finset.sum_range_sub (fun i => (-1 : R.carrier) ^ i * iterD R (i + 1) (η i)),
      hη (r + 1) (by omega), hIzero]
    show (-1 : R.carrier) ^ (r + 1) * 0 - (-1) ^ 0 * R.D (η 0) + (-1) ^ 0 * R.D (η 0) = 0
    ring
  -- Part 4
  have P4 : ∀ (R : DiffRing) (r : ℕ) (e₁ e₂ : R.carrier) (Θ₁ Θ₂ : ℕ → R.carrier),
      HasOrderLe R r Θ₁ → HasOrderLe R r Θ₂ →
      (∀ j : ℕ, sourceForm R e₁ j + horizDiff R Θ₁ j =
        sourceForm R e₂ j + horizDiff R Θ₂ j) →
      e₁ = e₂ ∧ Θ₁ = Θ₂ := by
    intro R r e₁ e₂ Θ₁ Θ₂ h₁ h₂ h
    have key : ∀ n k, r + 1 ≤ k + n → Θ₁ k = Θ₂ k := by
      intro n
      induction n with
      | zero =>
        intro k hk
        rw [h₁ k (by omega), h₂ k (by omega)]
      | succ n ih =>
        intro k hk
        have e1 := ih (k + 1) (by omega)
        have e2 := h (k + 1)
        change 0 + (R.D (Θ₁ (k + 1)) + Θ₁ k) = 0 + (R.D (Θ₂ (k + 1)) + Θ₂ k) at e2
        rw [e1] at e2
        exact add_left_cancel (add_left_cancel e2)
    have hΘ : Θ₁ = Θ₂ := funext fun k => key (r + 1) k (by omega)
    refine ⟨?_, hΘ⟩
    have e0 := h 0
    change e₁ + R.D (Θ₁ 0) = e₂ + R.D (Θ₂ 0) at e0
    rw [hΘ] at e0
    exact add_right_cancel e0
  -- two derivations
  have hcomm : ∀ (R : DiffRing2) (Λ : ℕ → R.carrier) (j : ℕ),
      horizDiff1 R (horizDiff2 R Λ) j = horizDiff2 R (horizDiff1 R Λ) j := by
    intro R Λ j
    cases j with
    | zero => exact R.D_comm (Λ 0)
    | succ k =>
      cases k with
      | zero =>
        show R.D₁ (R.D₂ (Λ (0 + 1)) + Λ 0) + R.D₂ (Λ 0) = R.D₂ (R.D₁ (Λ (0 + 1)) + Λ 0) + R.D₁ (Λ 0)
        rw [R.D₁_add, R.D₂_add, R.D_comm]
        abel
      | succ k =>
        show R.D₁ (R.D₂ (Λ (k + 1 + 1)) + Λ (k + 1)) + (R.D₂ (Λ (k + 1)) + Λ k) =
          R.D₂ (R.D₁ (Λ (k + 1 + 1)) + Λ (k + 1)) + (R.D₁ (Λ (k + 1)) + Λ k)
        rw [R.D₁_add, R.D₂_add, R.D_comm]
        abel
  have hlin1 : ∀ (R : DiffRing2) (a b : ℕ → R.carrier) (j : ℕ),
      horizDiff1 R (fun k => a k + b k) j = horizDiff1 R a j + horizDiff1 R b j := by
    intro R a b j
    cases j with
    | zero => exact R.D₁_add _ _
    | succ k =>
      show R.D₁ (a (k + 1) + b (k + 1)) + (a k + b k) = (R.D₁ (a (k + 1)) + a k) + (R.D₁ (b (k + 1)) + b k)
      rw [R.D₁_add]
      abel
  have hlin2 : ∀ (R : DiffRing2) (a b : ℕ → R.carrier) (j : ℕ),
      horizDiff2 R (fun k => a k - b k) j = horizDiff2 R a j - horizDiff2 R b j := by
    intro R a b j
    have hsub : ∀ x y : R.carrier, R.D₂ (x - y) = R.D₂ x - R.D₂ y :=
      fun x y => map_sub (AddMonoidHom.mk' R.D₂ R.D₂_add) x y
    cases j with
    | zero => exact hsub _ _
    | succ k =>
      show R.D₂ (a (k + 1) - b (k + 1)) + (a k - b k) = (R.D₂ (a (k + 1)) + a k) - (R.D₂ (b (k + 1)) + b k)
      rw [hsub]
      abel
  have P5 : ∀ (R : DiffRing2) (Θ₁ Θ₂ Λ : ℕ → R.carrier) (j : ℕ),
      horizDiff1 R (fun k => Θ₁ k + horizDiff2 R Λ k) j +
        horizDiff2 R (fun k => Θ₂ k - horizDiff1 R Λ k) j =
      horizDiff1 R Θ₁ j + horizDiff2 R Θ₂ j := by
    intro R Θ₁ Θ₂ Λ j
    rw [hlin1, hlin2, hcomm]
    abel
  refine ⟨P1, P2, P3, P4, P5, ?_⟩
  refine ⟨⟨ℤ, inferInstance, fun _ => 0, fun _ => 0, fun _ _ => by simp, fun _ _ => by simp,
    fun _ _ => by simp, fun _ _ => by simp, fun _ => rfl⟩, fun _ => 1, ⟨1, ?_⟩,
    fun j => sub_eq_zero.mpr (hcomm _ _ j)⟩
  show (0 : ℤ) + 1 ≠ 0
  norm_num
