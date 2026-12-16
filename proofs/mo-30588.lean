import OMAStatements.S_mo_30588
import Mathlib

/-!
Expand pairings by bilinearity. Compute each chain word once in coordinates and iterate its action.
-/

open OMA.S_mo_30588 in
theorem OMA.solution : type_of% @OMA.S_mo_30588.main := by
  have lin (g : ℕ) (u v w : Vec2 g) (a : ℤ) :
      sympForm g (fun i => ((u i).1 + a*(v i).1,(u i).2 + a*(v i).2)) w =
      sympForm g u w + a * sympForm g v w := by
    induction g with
    | zero => simp [sympForm,sumFin]
    | succ g ih =>
      unfold sympForm at ih ⊢
      simp only [sumFin]
      have e := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => w i.succ)
      rw [e]
      ring
  have skew (g : ℕ) (u v : Vec2 g) : sympForm g u v = -sympForm g v u := by
    induction g with
    | zero => simp [sympForm,sumFin]
    | succ g ih =>
      unfold sympForm at ih ⊢
      simp only [sumFin]
      have e := ih (fun i => u i.succ) (fun i => v i.succ)
      rw [e]
      ring
  have self (g : ℕ) (v : Vec2 g) : sympForm g v v = 0 := by
    have := skew g v v
    omega
  have tw (g : ℕ) (c u v : Vec2 g) :
      sympForm g (dehnTwist g c u) v = sympForm g u v + sympForm g u c * sympForm g c v :=
    lin g u c v _
  have inv (g : ℕ) (c u v : Vec2 g) :
      sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v := by
    rw [tw,skew g u,skew g c,tw,tw,self,skew g v u,skew g c u]
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro g c u v
    refine ⟨inv g c u v,?_,?_⟩
    · simp only [dehnTwistInv]
      rw [tw,self]
      funext i
      simp [dehnTwist]
    · have h : sympForm g (dehnTwistInv g c v) c = sympForm g v c := by
        unfold dehnTwistInv
        simp only [sub_eq_add_neg, ← neg_mul]
        rw [lin,self]
        ring
      simp only [dehnTwist]
      rw [h]
      funext i
      simp [dehnTwistInv]
  · intro g a b v
    have app (c x : Vec2 g) (j : Fin g) : dehnTwist g c x j =
        ((x j).1 + sympForm g x c * (c j).1,(x j).2 + sympForm g x c * (c j).2) := rfl
    have e := skew g b a
    constructor
    · intro h
      funext i
      apply Prod.ext <;> simp only [app,tw,e,h] <;> ring
    · intro h
      have l : sympForm g a b = 1 ∨ sympForm g a b = -1 := by
        have := mul_eq_zero.mp (show (sympForm g a b - 1)*(sympForm g a b + 1) = 0 by nlinarith)
        omega
      funext i
      rcases l with h1|h1 <;> apply Prod.ext <;> simp only [app,tw,self,e,h1] <;> ring
  · intro g w u v
    induction w with
    | nil => rfl
    | cons c w ih => rw [applyWord,applyWord,inv,ih]
  · have t1 (v : Vec2 1) : dehnTwist 1 g1A v = ![((v 0).1 - (v 0).2, (v 0).2)] := by
      funext i
      fin_cases i; apply Prod.ext <;> norm_num [dehnTwist,sympForm,sumFin,g1A]
      all_goals ring
    have t2 (v : Vec2 1) : dehnTwist 1 g1B v = ![((v 0).1, (v 0).1 + (v 0).2)] := by
      funext i
      fin_cases i; apply Prod.ext <;> norm_num [dehnTwist,sympForm,sumFin,g1B]
      all_goals ring
    have w0 (v : Vec2 1) : applyWord 1 [g1A,g1B] v = ![(-(v 0).2, (v 0).1 + (v 0).2)] := by
      funext i
      fin_cases i; apply Prod.ext <;> simp [applyWord,t1,t2]
    have w1 (v : Vec2 1) : applyWord 1 [g1A,g1B,g1A] v = ![(-(v 0).2, (v 0).1)] := by
      funext i
      fin_cases i; apply Prod.ext <;> simp [applyWord,t1,t2]
    have w2 (v : Vec2 1) : applyWord 1 [g1A,g1B,g1A,g1B] v = ![(-(v 0).1 - (v 0).2, (v 0).1)] := by
      funext i
      fin_cases i; apply Prod.ext <;> simp [applyWord,t1,t2]
      all_goals ring
    have w3 (v : Vec2 1) : applyWord 1 [g1A,g1B,g1A,g1B,g1A,g1B] v = ![(-(v 0).1, -(v 0).2)] := by
      funext i
      fin_cases i; apply Prod.ext <;> simp [applyWord,t1,t2]
      all_goals ring
    refine ⟨by decide,?_,?_,?_,?_,?_,?_⟩
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i; apply Prod.ext <;> simp [iterWord,w0]
      · intro k hk hl h
        have e := h ![(1,2)]
        interval_cases k <;> norm_num [iterWord,w0, funext_iff, Fin.forall_fin_succ] at e
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i; apply Prod.ext <;> simp [iterWord,w1]
      · intro k hk hl h
        have e := h ![(1,2)]
        interval_cases k <;> norm_num [iterWord,w1, funext_iff, Fin.forall_fin_succ] at e
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i; apply Prod.ext <;> simp [iterWord,w2]
        all_goals ring
      · intro k hk hl h
        have e := h ![(1,2)]
        interval_cases k <;> norm_num [iterWord,w2, funext_iff, Fin.forall_fin_succ] at e
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i; apply Prod.ext <;> simp [iterWord,w3]
      · intro k hk hl h
        have e := h ![(1,2)]
        interval_cases k; norm_num [iterWord,w3, funext_iff, Fin.forall_fin_succ] at e
    · intro v
      funext i
      fin_cases i; apply Prod.ext <;> simp [iterWord,w0,vecNeg]
    · intro v
      funext i
      fin_cases i; apply Prod.ext <;> simp [iterWord,w1,vecNeg]
  · have t1 (v : Vec2 2) : dehnTwist 2 g2C1 v = ![((v 0).1 - (v 0).2, (v 0).2), ((v 1).1, (v 1).2)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> norm_num [dehnTwist,sympForm,sumFin,g2C1]
      all_goals ring
    have t2 (v : Vec2 2) : dehnTwist 2 g2C2 v = ![((v 0).1, (v 0).1 + (v 0).2), ((v 1).1, (v 1).2)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> norm_num [dehnTwist,sympForm,sumFin,g2C2]
      all_goals ring
    have t3 (v : Vec2 2) : dehnTwist 2 g2C3 v = ![((v 0).1 - (v 0).2 + (v 1).2, (v 0).2), ((v 0).2 + (v 1).1 - (v 1).2, (v 1).2)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> norm_num [dehnTwist,sympForm,sumFin,g2C3]
      all_goals ring
    have t4 (v : Vec2 2) : dehnTwist 2 g2C4 v = ![((v 0).1, (v 0).2), ((v 1).1, (v 1).1 + (v 1).2)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> norm_num [dehnTwist,sympForm,sumFin,g2C4]
      all_goals ring
    have t5 (v : Vec2 2) : dehnTwist 2 g2C5 v = ![((v 0).1, (v 0).2), ((v 1).1 - (v 1).2, (v 1).2)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> norm_num [dehnTwist,sympForm,sumFin,g2C5]
      all_goals ring
    have w0 (v : Vec2 2) : applyWord 2 [g2C1,g2C2,g2C3,g2C4] v = ![(-(v 0).2, (v 0).1 + (v 1).1 + (v 1).2), ((v 0).2 - (v 1).2, (v 1).1 + (v 1).2)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> simp [applyWord,t1,t2,t3,t4]
      all_goals ring
    have w1 (v : Vec2 2) : applyWord 2 [g2C1,g2C2,g2C3,g2C4,g2C5] v = ![(-(v 0).2, (v 0).1 + (v 1).1), ((v 0).2 - (v 1).2, (v 1).1)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> simp [applyWord,t1,t2,t3,t4,t5]
      all_goals ring
    have w2 (v : Vec2 2) : applyWord 2 [g2C1,g2C2,g2C3,g2C4,g2C1,g2C2,g2C3,g2C4] v = ![(-(v 0).1 - (v 1).1 - (v 1).2, (v 1).1), ((v 0).1, (v 0).2 + (v 1).1)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> simp [applyWord,t1,t2,t3,t4]
      all_goals ring
    have w3 (v : Vec2 2) : applyWord 2 [g2C1,g2C2,g2C3,g2C4,g2C5,g2C1,g2C2,g2C3,g2C4,g2C5] v = ![(-(v 0).1 - (v 1).1, -(v 1).2), ((v 0).1, (v 0).2 - (v 1).2)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> simp [applyWord,t1,t2,t3,t4,t5]
      all_goals ring
    have w4 (v : Vec2 2) : applyWord 2 [g2C1,g2C2,g2C3,g2C4,g2C5,g2C5,g2C4,g2C3,g2C2,g2C1] v = ![(-(v 0).1, -(v 0).2), (-(v 1).1, -(v 1).2)] := by
      funext i
      fin_cases i <;> apply Prod.ext <;> simp [applyWord,t1,t2,t3,t4,t5]
      all_goals ring
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i <;> apply Prod.ext <;> simp [iterWord,w0]
        all_goals ring
      · intro k hk hl h
        have e := h ![(1,2),(3,4)]
        interval_cases k <;> norm_num [iterWord,w0, funext_iff, Fin.forall_fin_succ] at e
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i <;> apply Prod.ext <;> simp [iterWord,w1]
      · intro k hk hl h
        have e := h ![(1,2),(3,4)]
        interval_cases k <;> norm_num [iterWord,w1, funext_iff, Fin.forall_fin_succ] at e
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i <;> apply Prod.ext <;> simp [iterWord,w2]
        all_goals ring
      · intro k hk hl h
        have e := h ![(1,2),(3,4)]
        interval_cases k <;> norm_num [iterWord,w2, funext_iff, Fin.forall_fin_succ] at e
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i <;> apply Prod.ext <;> simp [iterWord,w3]
        all_goals ring
      · intro k hk hl h
        have e := h ![(1,2),(3,4)]
        interval_cases k <;> norm_num [iterWord,w3, funext_iff, Fin.forall_fin_succ] at e
    · refine ⟨by decide,?_,?_⟩
      · intro v
        funext i
        fin_cases i <;> apply Prod.ext <;> simp [iterWord,w4]
      · intro k hk hl h
        have e := h ![(1,2),(3,4)]
        interval_cases k; norm_num [iterWord,w4, funext_iff, Fin.forall_fin_succ] at e
    · intro v
      funext i
      fin_cases i <;> apply Prod.ext <;> simp [iterWord,w0,vecNeg]
      all_goals ring
    · intro h
      have e := congrFun h 0
      norm_num [iterWord,w1,g2C1,vecNeg] at e
    · intro v
      rw [w4]
      funext i
      fin_cases i <;> rfl
