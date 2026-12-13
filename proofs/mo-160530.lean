import OMAStatements.S_mo_160530
import Mathlib

/-!
For two rows, flip two entries of the first row whose contributions cancel.
For three rows, multiply all three pointwise. Four Walsh rows exhaust the space.
-/

open OMA.S_mo_160530 in
theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  have sq (x : Bool) : sgn x * sgn x = 1 := by cases x <;> rfl
  have flip (x : Bool) : sgn (!x) = -sgn x := by cases x <;> rfl
  constructor
  · let W : Fin 4 → Fin 4 → Bool :=
      ![![true,true,true,true], ![true,true,false,false],
        ![true,false,true,false], ![true,false,false,true]]
    refine ⟨W, ?_, ?_⟩
    · unfold Ortho W
      simp only [dot, Fin.sum_univ_four]
      decide
    · rintro ⟨r, hr⟩
      have h := And.intro (hr 0) (And.intro (hr 1) (And.intro (hr 2) (hr 3)))
      simp only [dot, Fin.sum_univ_four] at h
      have ht : sgn true = 1 := rfl
      have hf : sgn false = -1 := rfl
      simp [W, ht, hf] at h
      have hz : sgn (r 0) = 0 := by omega
      exact (by cases r 0 <;> decide : sgn (r 0) ≠ 0) hz
  · rintro m ⟨M, hM, hn⟩
    by_contra! h
    apply hn
    interval_cases m
    · exact ⟨fun _ => true, fun i => Fin.elim0 i⟩
    · refine ⟨![!(M 0 0), !(M 0 1), M 0 2, M 0 3], ?_⟩
      intro i
      fin_cases i
      simp [dot, Fin.sum_univ_four, flip, sq]
    · have h01 := hM 0 1 (by decide)
      simp only [dot, Fin.sum_univ_four] at h01
      have pair (a b c d : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
          (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
          (hs : a + b + c + d = 0) : a + b = 0 ∨ a + c = 0 := by omega
      have pm (x y : Bool) : sgn x * sgn y = 1 ∨ sgn x * sgn y = -1 := by
        cases x <;> cases y <;> decide
      rcases pair _ _ _ _ (pm _ _) (pm _ _) (pm _ _) (pm _ _) h01 with hab | hac
      · refine ⟨![!(M 0 0), !(M 0 1), M 0 2, M 0 3], ?_⟩
        intro i
        fin_cases i
        · simp [dot, Fin.sum_univ_four, flip, sq]
        · simp [dot, Fin.sum_univ_four, flip]
          omega
      · refine ⟨![!(M 0 0), M 0 1, !(M 0 2), M 0 3], ?_⟩
        intro i
        fin_cases i
        · simp [dot, Fin.sum_univ_four, flip, sq]
        · simp [dot, Fin.sum_univ_four, flip]
          omega
    · let f (x y z : Bool) := xor (xor x y) z
      have prod (x y z : Bool) :
          sgn (f x y z) * sgn x = sgn y * sgn z ∧
          sgn (f x y z) * sgn y = sgn x * sgn z ∧
          sgn (f x y z) * sgn z = sgn x * sgn y := by
        unfold f
        cases x <;> cases y <;> cases z <;> decide
      refine ⟨fun k => f (M 0 k) (M 1 k) (M 2 k), ?_⟩
      intro i
      fin_cases i
      · refine Eq.trans ?_ (hM 1 2 (by decide))
        unfold dot
        exact Finset.sum_congr rfl fun k _ => (prod (M 0 k) (M 1 k) (M 2 k)).1
      · refine Eq.trans ?_ (hM 0 2 (by decide))
        unfold dot
        exact Finset.sum_congr rfl fun k _ => (prod (M 0 k) (M 1 k) (M 2 k)).2.1
      · refine Eq.trans ?_ (hM 0 1 (by decide))
        unfold dot
        exact Finset.sum_congr rfl fun k _ => (prod (M 0 k) (M 1 k) (M 2 k)).2.2
