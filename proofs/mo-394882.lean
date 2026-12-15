import OMAStatements.S_mo_394882
import Mathlib

/-!
For a rank zero class the polynomial is affine. Evaluate at three points
for uniqueness and induct on the cycle for positivity.
-/

open OMA.S_mo_394882 in
theorem OMA.solution : type_of% @OMA.S_mo_394882.main := by
  have formula (u : ChQ) (h : u.rk = 0) (x y : ℤ) :
      hilbBiPoly u x y = u.c1.2 * x + u.c1.1 * y + hrrChi u := by
    simp [hilbBiPoly, hrrChi, chMul, chLine, toddQ, interQ, picAdd, picScale, h]
    ring
  have unique (D : PicQ) (a m n t : ℤ)
      (h : ∀ x y : ℤ, D.2 * x + D.1 * y + a = m * x + n * y + t) :
      D = (n,m) ∧ a = t := by
    have e := h 0 0
    have f := h 1 0
    have g := h 0 1
    simp at e f g
    exact ⟨Prod.ext (by change D.1 = n; omega) (by change D.2 = m; omega),e⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b x y
    simp only [hilbBiPoly, chIdealCurve, chSub, picSub, hrrChi, chMul, chLine,
      toddQ, interQ, picAdd, picScale]
    exact ⟨by ring,by ring,by ring,by ring,by ring⟩
  · intro r a b c d u D
    have f : ∀ x y, hilbBiPoly u x y = D.2 * x + D.1 * y + hrrChi u :=
      formula u (sub_self r)
    refine ⟨f,?_,?_,?_⟩
    · intro m n t h
      exact unique D _ m n t (fun x y => (f x y).symm.trans (h x y))
    · rw [f,f]; ring
    · rw [f,f]; ring
  · have aux (l : List (ℕ × PicQ)) : (chCycle l).rk = 0 ∧
        (chCycle l).c1 = cycleClass l ∧
        ((∀ p ∈ l, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) →
          0 ≤ (cycleClass l).1 ∧ 0 ≤ (cycleClass l).2) := by
      induction l with
      | nil => exact ⟨rfl,rfl,fun _ => ⟨le_rfl,le_rfl⟩⟩
      | cons p l ih =>
        rcases p with ⟨r,a,b⟩
        refine ⟨?_,?_,?_⟩
        · simp [chCycle,chAdd,chScale,chIdealCurve,chSub,chLine,ih.1]
        · simp [chCycle,chAdd,chScale,chIdealCurve,chSub,chLine,picSub,ih.2.1,cycleClass]
        · intro h
          obtain ⟨ha,hb⟩ : 0 ≤ a ∧ 0 ≤ b := h (r,a,b) (by simp)
          obtain ⟨hx,hy⟩ := ih.2.2 (fun p hp => h p (List.mem_cons_of_mem _ hp))
          exact ⟨add_nonneg (mul_nonneg (Int.natCast_nonneg r) ha) hx,
            add_nonneg (mul_nonneg (Int.natCast_nonneg r) hb) hy⟩
    intro l len u D
    have hr : u.rk = 0 := by simp [u,chAdd,chZeroDim,(aux l).1]
    have hc : u.c1 = D := by simp [u,D,chAdd,chZeroDim,picAdd,(aux l).2.1]
    have f := formula u hr
    rw [hc] at f
    refine ⟨hr,hc,f,?_⟩
    intro m n t h
    have e := (unique D _ m n t (fun x y => (f x y).symm.trans (h x y))).1
    refine ⟨e,fun hp => ?_⟩
    have pos : 0 ≤ D.1 ∧ 0 ≤ D.2 := (aux l).2.2 hp
    rwa [e] at pos
  · intro u v
    simp only [chMul,picAdd,picScale,interQ,ChQ.mk.injEq,Prod.mk.injEq]
    exact ⟨by ring,⟨by ring,by ring⟩,by ring⟩
  · intro u v w
    simp only [chMul,picAdd,picScale,interQ,ChQ.mk.injEq,Prod.mk.injEq]
    exact ⟨by ring,⟨by ring,by ring⟩,by ring⟩
  · intro u
    simp [chMul,chLine,picAdd,picScale,interQ]
  · intro D E
    simp [chMul,chLine,picAdd,picScale,interQ]
    ring_nf
    trivial
  · intro u a b c d
    simp only [hilbBiPoly,hrrChi,chMul,chLine,picAdd,picScale,interQ,toddQ]
    ring
  · intro D E; unfold interQ; ring
  · intro D; unfold interQ; ring
  · intro D h
    have a := h (0,1)
    have b := h (1,0)
    simp [interQ] at a b
    exact Prod.ext a b
  · intro D
    simp only [hilbBiPoly,hrrChi,chMul,chLine,picAdd,picScale,interQ,toddQ,picSub,canonicalQ]
    ring
