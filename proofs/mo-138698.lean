import OMAStatements.S_mo_138698
import Mathlib

/-!
The chain condition is common to both sides, so it suffices to show that the absence of a
zero cycle is equivalent to a positive infimum of the cycle maxima. One direction is direct;
for the other, if the infimum is zero, approximate zero cycles exist and saturation produces
an exact zero cycle.
-/

theorem OMA.solution : type_of% @OMA.S_mo_138698.main := by
  intro A _ F val hsat n hn φ edge hedge
  have hn0 : 0 < n := by omega
  have U : ∀ (x : Fin n → A) (i : Fin n),
      (φ (x i) (x (finRotate n i)) : ℝ) ≤ OMA.S_mo_138698.cycleMax hn0 φ x := by
    intro x i
    unfold OMA.S_mo_138698.cycleMax
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun j : Fin n => (φ (x j) (x (finRotate n j)) : ℝ)) (Finset.mem_univ i))
  have Ax : ∀ x : Fin n → A, ∃ i,
      OMA.S_mo_138698.cycleMax hn0 φ x = (φ (x i) (x (finRotate n i)) : ℝ) := by
    intro x
    have : NeZero n := ⟨by omega⟩
    have hm := Finset.max'_mem
      (Finset.univ.image fun i : Fin n => (φ (x i) (x (finRotate n i)) : ℝ))
      (Finset.univ_nonempty.image _)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi.symm⟩
  have N : ∀ x, 0 ≤ OMA.S_mo_138698.cycleMax hn0 φ x := by
    intro x
    obtain ⟨i, hi⟩ := Ax x
    rw [hi]
    exact (φ _ _).2.1
  have key : (¬ ∃ x : Fin n → A, ∀ i, (φ (x i) (x (finRotate n i)) : ℝ) = 0) ↔
      0 < sInf (Set.range (OMA.S_mo_138698.cycleMax hn0 φ)) := by
    have hbdd : BddBelow (Set.range (OMA.S_mo_138698.cycleMax hn0 φ)) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact N x⟩
    have hne : (Set.range (OMA.S_mo_138698.cycleMax hn0 φ)).Nonempty :=
      ⟨_, ⟨fun _ => Classical.arbitrary A, rfl⟩⟩
    constructor
    · intro hno
      by_contra hpos
      rw [not_lt] at hpos
      apply hno
      obtain ⟨x, hx⟩ := hsat n
        (fun k => edge (if hk : k < n then ⟨k, hk⟩ else ⟨0, hn0⟩)) (fun _ => 0) (by
          intro s ε hε
          obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt hpos hε)
          refine ⟨x, fun k _ => ?_⟩
          show (val (edge (if hk : k < n then (⟨k, hk⟩ : Fin n) else ⟨0, hn0⟩)) x : ℝ) ≤ 0 + ε
          rw [hedge]
          linarith [U x (if hk : k < n then (⟨k, hk⟩ : Fin n) else ⟨0, hn0⟩)])
      refine ⟨x, fun i => le_antisymm ?_ (φ _ _).2.1⟩
      have h1 : (val (edge (if hk : i.val < n then (⟨i.val, hk⟩ : Fin n) else ⟨0, hn0⟩)) x : ℝ)
          ≤ 0 := hx i.val
      have h2 : (if hk : i.val < n then (⟨i.val, hk⟩ : Fin n) else ⟨0, hn0⟩) = i := by
        rw [dif_pos i.2]
      rw [h2, hedge] at h1
      exact h1
    · rintro hpos ⟨x, hx⟩
      obtain ⟨i, hi⟩ := Ax x
      have := csInf_le hbdd ⟨x, rfl⟩
      linarith [hx i]
  exact exists_congr fun a => and_congr_right fun _ => key
