import OMAStatements.S_mo_58722
import Mathlib

/-!
The middle slope lies strictly between the two factor slopes. Applying
compatibility in both directions gives uniqueness. Constant lists are
semistable since all their sublists have the same entries.
-/

open OMA.S_mo_58722 in
theorem OMA.solution : type_of% @OMA.S_mo_58722.main := by
  have line (C : SlopeCategory) (L) (h : C.rk L = 1) : IsSemistable C L := by
    refine ⟨by omega, ?_⟩
    intro A B e ha hb
    have := C.rk_add e
    omega
  have bounds {C : SlopeCategory} {E F Q} (h : IsTwoStepHN C E F Q) :
      slopeLt C Q E ∧ slopeLt C E F := by
    have t := h.2.2.2
    unfold slopeLt at t ⊢
    rw [C.rk_add h.1, C.deg_add h.1, Nat.cast_add]
    constructor <;> linarith
  have sub {C : SlopeCategory} {E F Q G P} (h : IsTwoStepHN C E F Q)
      (k : IsTwoStepHN C E G P) :
      (C.rk F = C.rk G ∧ C.deg F = C.deg G) ∨ C.rk F < C.rk G := by
    have a := (bounds k).1
    have b := (bounds h).2
    have pf : (0 : Int) < C.rk F := by exact_mod_cast h.2.1.1
    have pp : (0 : Int) < C.rk P := by exact_mod_cast k.2.2.1.1
    have pe : (0 : Int) < C.rk E := by
      rw [C.rk_add h.1, Nat.cast_add]
      positivity
    have lt : slopeLt C P F := by
      unfold slopeLt at a b ⊢
      apply lt_of_mul_lt_mul_right _ pe.le
      linarith only [mul_lt_mul_of_pos_right a pf, mul_lt_mul_of_pos_right b pp]
    exact (C.hn_sub_compat h.1 k.1 h.2.1.1 h.2.2.1.1 k.2.1.1 k.2.2.1.1
      h.2.1.2 k.2.2.1.2 lt).imp_right And.left
  refine ⟨line, ?_, ?_, ?_, ?_⟩
  · intro C E F Q G P h k
    rcases sub h k with e | e
    · exact e
    · rcases sub k h with f | f
      · omega
      · omega
  · rintro C E r s ⟨F,Q,h,_,_⟩ hs
    exact (not_le_of_gt (bounds h).2) (hs.2 F Q h.1 h.2.1.1 h.2.2.1.1)
  · intro C E _
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rintro ⟨F,Q,⟨e,hf,hq,t⟩,a,b⟩
      refine ⟨F,Q,e,a,b,hf,?_⟩
      unfold slopeLt at t
      rw [a,b] at t
      rw [C.deg_add e]
      norm_num at t
      linarith
    · rintro ⟨F,Q,e,a,b,hf,t⟩
      refine ⟨F,Q,⟨e,hf,line C Q b,?_⟩,a,b⟩
      rw [C.deg_add e] at t
      unfold slopeLt
      rw [a,b]
      norm_num
      linarith
    · rintro ⟨F,Q,⟨e,hf,hq,t⟩,a,b⟩
      refine ⟨F,Q,e,a,b,hq,?_⟩
      unfold slopeLt at t
      rw [a,b] at t
      rw [C.deg_add e]
      norm_num at t
      linarith
    · rintro ⟨F,Q,e,a,b,hq,t⟩
      refine ⟨F,Q,⟨e,line C F a,hq,?_⟩,a,b⟩
      rw [C.deg_add e] at t
      unfold slopeLt
      rw [a,b]
      norm_num
      linarith
    · rintro ⟨F,Q,⟨e,hf,hq,t⟩,a,b⟩
      refine ⟨F,Q,e,a,b,hf,hq,?_⟩
      unfold slopeLt at t
      rw [a,b] at t
      rw [C.deg_add e]
      norm_num at t
      linarith
    · rintro ⟨F,Q,e,a,b,hf,hq,t⟩
      refine ⟨F,Q,⟨e,hf,hq,?_⟩,a,b⟩
      rw [C.deg_add e] at t
      unfold slopeLt
      rw [a,b]
      norm_num
      linarith
  · have uniform (c : Int) (L : List Int) (hn : 0 < L.length)
        (hc : ∀ x, x ≠ c → countInt x L = 0) : IsSemistable splitSlopeCat L := by
      have total (l : List Int) (h : ∀ x, x ≠ c → countInt x l = 0) :
          intListSum l = c * l.length := by
        induction l with
        | nil => simp [intListSum]
        | cons a l ih =>
          have ha : a = c := by
            by_contra ne
            have := h a ne
            simp [countInt] at this
          subst a
          have t := ih (fun x hx => by simpa [countInt,hx] using h x hx)
          rw [intListSum,t,List.length_cons,Nat.cast_add,Nat.cast_one]
          ring
      refine ⟨hn, ?_⟩
      intro A B e _ _
      change List Int at A B
      change SplitShortExact A L B at e
      have ha (x) (hx : x ≠ c) : countInt x A = 0 := by
        have := e x
        rw [hc x hx] at this
        omega
      change intListSum A * (L.length : Int) ≤ intListSum L * (A.length : Int)
      rw [total A ha,total L hc]
      exact le_of_eq (by ring)
    refine ⟨?_,?_,?_⟩
    · refine ⟨([1,1,1] : List Int),([0] : List Int),⟨?_,uniform 1 [1,1,1] (by decide)
        (by intro x h; simp [countInt,h]), uniform 0 [0] (by decide)
        (by intro x h; simp [countInt,h]),?_⟩,rfl,rfl⟩
      · intro x
        simp only [countInt]
        split_ifs <;> omega
      · change intListSum [0] * (3 : Int) < intListSum [1,1,1] * (1 : Int)
        decide
    · refine ⟨([1,1] : List Int),([0,0] : List Int),⟨?_,uniform 1 [1,1] (by decide)
        (by intro x h; simp [countInt,h]), uniform 0 [0,0] (by decide)
        (by intro x h; simp [countInt,h]),?_⟩,rfl,rfl⟩
      · intro x
        simp only [countInt]
        split_ifs <;> omega
      · change intListSum [0,0] * (2 : Int) < intListSum [1,1] * (2 : Int)
        decide
    · refine ⟨([1] : List Int),([0,0,0] : List Int),⟨?_,uniform 1 [1] (by decide)
        (by intro x h; simp [countInt,h]), uniform 0 [0,0,0] (by decide)
        (by intro x h; simp [countInt,h]),?_⟩,rfl,rfl⟩
      · intro x
        simp only [countInt]
        split_ifs <;> omega
      · change intListSum [0,0,0] * (1 : Int) < intListSum [1] * (3 : Int)
        decide
