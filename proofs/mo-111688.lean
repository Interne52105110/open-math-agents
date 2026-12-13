import OMAStatements.S_mo_111688
import Mathlib

/-!
Work coefficient by coefficient. The mixed identities kill the square
of each differential. Split periodic sequences at index zero to lift
cyclic chains and identify the kernel of projection.
-/

open OMA.S_mo_111688 in
theorem OMA.solution : type_of% @OMA.S_mo_111688.main := by
  intro M _ H b B hm
  obtain ⟨⟨hz, ha, _⟩, ab, aB, db, dB, bb, BB, mix⟩ := hm
  have castn (n : ℕ) : Int.ofNat n = (n : ℤ) := rfl
  have az {U V : Type} [AddCommGroup U] [AddCommGroup V] {f : U → V}
      (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
    have e := h 0 0
    rw [zero_add] at e
    exact add_left_cancel ((add_zero (f 0)).trans e).symm
  have bz := az ab
  have Bz := az aB
  have low {n m : ℤ} {u : M} (h : H n u) (e : n - 1 = m) : H m (b u) :=
    e ▸ db n u h
  have high {n m : ℤ} {u : M} (h : H n u) (e : n + 1 = m) : H m (B u) :=
    e ▸ dB n u h
  have sq (x y z : M) : b (b x + B y) + B (b y + B z) = 0 := by
    rw [ab, aB, bb, BB, zero_add, add_zero, mix]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n x h k
    cases k with
    | zero => exact low (h 0) (by omega)
    | succ k =>
      rw [diffNeg]
      exact ha _ _ _ (low (h (k+1)) (by simp only [castn]; omega)) (high (h k) (by simp only [castn]; omega))
  · intro x k
    match k with
    | 0 => exact bb _
    | 1 => simp only [diffNeg, ab, bb, zero_add, mix]
    | k + 2 => exact sq _ _ _
  · rintro n x ⟨h, K, hk⟩
    refine ⟨fun k => ha _ _ _ (low (h k) (by omega)) (high (h (k-1)) (by omega)), K, ?_⟩
    intro k e
    rw [diffPer, hk k e, hk (k-1) (by omega), bz, Bz, zero_add]
  · intro x k
    exact sq (x k) (x (k-1)) (x (k-1-1))
  · rintro n x ⟨h, K, hk⟩
    refine ⟨fun k => ha _ _ _ (low (h k) (by simp only [castn]; omega)) (high (h (k+1)) (by simp only [castn]; omega)), K, ?_⟩
    intro k e
    rw [diffCyc, hk k e, hk (k+1) (by omega), bz, Bz, zero_add]
  · intro x k
    exact sq (x k) (x (k+1)) (x (k+2))
  · rintro n x ⟨h, K, hk⟩
    refine ⟨?_, K + 1, fun k e => hk (k-1) (by omega)⟩
    intro k
    rw [shiftPer, show n - 2 + 2*k = n + 2*(k-1) by omega]
    exact h _
  · rintro n x ⟨h, K, hk⟩
    refine ⟨?_, K - 1, fun k e => hk (k+1) (by omega)⟩
    intro k
    rw [unshiftPer, show n + 2*k = n - 2 + 2*(k+1) by omega]
    exact h _
  · intros; rfl
  · intro x k
    simp [shiftPer, unshiftPer]
  · intro n x h
    refine ⟨?_, 0, fun k e => if_neg (by omega)⟩
    intro k
    unfold inclNegToPer
    split
    · have e := h k.toNat
      rw [show Int.ofNat k.toNat = k by simp only [castn]; omega] at e
      exact e
    · exact hz _
  · intro x k
    rcases lt_trichotomy k 0 with h | h | h
    · unfold diffPer inclNegToPer
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), bz, Bz, zero_add]
    · subst k
      norm_num [inclNegToPer, diffNeg, diffPer, Bz]
    · unfold diffPer inclNegToPer
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      conv => lhs; rw [show k.toNat = (k-1).toNat + 1 by omega, diffNeg]
      rw [show (k-1).toNat + 1 = k.toNat by omega]
  · intro x y h k
    simpa [inclNegToPer] using h k
  · rintro n x ⟨h, K, hk⟩
    refine ⟨?_, (-K).toNat, fun j e => hk (-1 - Int.ofNat j) (by simp only [castn]; omega)⟩
    intro j
    rw [projPerToCyc, show n - 2 - 2*Int.ofNat j = n + 2*(-1-Int.ofNat j) by omega]
    exact h _
  · intro x j
    unfold projPerToCyc diffCyc diffPer
    rw [show -1 - Int.ofNat j - 1 = -1 - Int.ofNat (j+1) by simp only [castn]; omega]
  · rintro n y ⟨h, J, hj⟩
    refine ⟨fun k => if k < 0 then y (-1-k).toNat else 0, ⟨?_, -(J : ℤ), ?_⟩, ?_⟩
    · intro k
      change H (n + 2*k) (if k < 0 then y (-1-k).toNat else 0)
      split
      · rw [show n + 2*k = n - 2 - 2*Int.ofNat (-1-k).toNat by simp only [castn]; omega]
        exact h _
      · exact hz _
    · intro k e
      change (if k < 0 then y (-1-k).toNat else 0) = 0
      rw [if_pos (by omega)]
      exact hj _ (by omega)
    · intro j
      change (if -1 - Int.ofNat j < 0 then y (-1 - (-1 - Int.ofNat j)).toNat else 0) = y j
      rw [if_pos (by simp only [castn]; omega), show (-1 - (-1 - Int.ofNat j)).toNat = j by simp only [castn]; omega]
  · intro n x h
    constructor
    · intro e
      refine ⟨fun k => x k, fun k => h.1 k, ?_⟩
      intro k
      unfold inclNegToPer
      split
      · exact congrArg x (Int.toNat_of_nonneg (by omega))
      · have t := e (-1-k).toNat
        unfold projPerToCyc at t
        rw [show -1 - Int.ofNat (-1-k).toNat = k by simp only [castn]; omega] at t
        exact t.symm
    · rintro ⟨z, _, e⟩ j
      rw [projPerToCyc, ← e, inclNegToPer, if_neg (by simp only [castn]; omega)]
  · intro n x h k
    cases k with
    | zero => exact hz _
    | succ k =>
      rw [uShiftNeg, show n + 2*Int.ofNat (k+1) = n + 2 + 2*Int.ofNat k by simp only [castn]; omega]
      exact h k
  · intro x k
    match k with
    | 0 => exact bz.symm
    | 1 => simp [uShiftNeg, diffNeg, Bz]
    | _ + 2 => rfl
  · intro n x h
    constructor
    · intro e
      refine ⟨fun k => x (k+1), ?_, ?_⟩
      · intro k
        rw [show n + 2 + 2*Int.ofNat k = n + 2*Int.ofNat (k+1) by simp only [castn]; omega]
        exact h _
      · intro k
        cases k
        · exact e.symm
        · rfl
    · rintro ⟨z, _, e⟩
      exact (e 0).symm
  · intro n m h
    refine ⟨⟨?_, 1, ?_⟩, ?_⟩
    · intro j
      cases j
      · change H (n - 2 * Int.ofNat 0) m
        simp only [castn, Nat.cast_zero, mul_zero, sub_zero]; exact h
      · exact hz _
    · intro j e
      cases j
      · omega
      · rfl
    · intro j
      cases j <;> simp [inclHochToCyc, diffCyc, bz, Bz]
  · rintro n y ⟨h, J, hj⟩
    refine ⟨⟨?_, J, fun j e => hj (j+1) (by omega)⟩, fun _ => rfl, ?_⟩
    · intro j
      rw [shiftCyc, show n - 2 - 2*Int.ofNat j = n - 2*Int.ofNat (j+1) by simp only [castn]; omega]
      exact h _
    · constructor
      · intro e
        refine ⟨y 0, by simpa [castn] using h 0, ?_⟩
        intro j
        cases j with
        | zero => rfl
        | succ j => exact (e j).symm
      · rintro ⟨m, _, e⟩ j
        exact (e (j+1)).symm
  · rintro N _ H' c C f ⟨af, hf, fc, fC⟩
    refine ⟨fun _ _ h k => hf _ _ (h k), ?_, ?_, ?_, fun _ _ => rfl⟩
    · intro x k
      cases k <;> simp [diffNeg, af, fc, fC]
    · rintro n x ⟨h, K, hk⟩
      exact ⟨fun k => hf _ _ (h k), K, fun k e => (congrArg f (hk k e)).trans (az af)⟩
    · intro x k
      rw [diffPer, diffPer, af, fc, fC]
  · rintro i L ⟨ai, hi, bi, Bi⟩
    constructor
    · rintro n x ⟨h, K, hk⟩
      refine ⟨?_, K-1, fun k e => (congrArg i (hk (k+1) (by omega))).trans (az ai)⟩
      intro k
      rw [cartanPerHomotopy, show n + 1 + 2*k = n + 2*(k+1) - 1 by omega]
      exact hi _ _ (h _)
    · intro x k
      change b (i (x (k+1))) + B (i (x (k-1+1))) +
        i (b (x (k+1)) + B (x (k+1-1))) = L (x k)
      rw [sub_add_cancel, add_sub_cancel_right, ai, add_add_add_comm, bi, zero_add, Bi]
