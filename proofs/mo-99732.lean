import OMAStatements.S_mo_99732
import Mathlib

/-!
On each closed unit interval the fold is a translation or a reflection.
The vanishing endpoint derivatives glue these formulas at the integers.
On open cells the two signs in the second derivative cancel.
-/

open OMA.S_mo_99732 Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_99732.main := by
  intro f df dx dy lap
  have cell (n : ℤ) :
      EqOn fold (fun t => t - n) (Icc (n : ℝ) (n+1)) ∨
      EqOn fold (fun t => n+1-t) (Icc (n : ℝ) (n+1)) := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
    rcases hk with rfl | rfl
    · left
      intro t ht
      obtain ⟨hl,hu⟩ := ht
      unfold fold
      push_cast at hl hu ⊢
      rcases hu.eq_or_lt with he | he
      · rw [show ⌊(t+1)/2⌋ = k+1 by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith]
        push_cast
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [show ⌊(t+1)/2⌋ = k by rw [Int.floor_eq_iff]; constructor <;> linarith,
          abs_of_nonneg (by linarith)]
    · right
      intro t ht
      obtain ⟨hl,hu⟩ := ht
      unfold fold
      push_cast at hl hu ⊢
      rw [show ⌊(t+1)/2⌋ = k+1 by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      linarith
  have inside (x : ℝ) : fold x ∈ Icc (0 : ℝ) 1 := by
    have hx : x ∈ Icc (⌊x⌋ : ℝ) (⌊x⌋+1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    rcases cell ⌊x⌋ with e | e <;> rw [e hx] <;> obtain ⟨a,b⟩ := hx <;>
      constructor <;> linarith
  have base (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : fold x = x := by
    have e := cell 0
    rcases e with h | h
    · simpa using h (show x ∈ Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ)+1) by simpa using hx)
    · have bad := h (show (0 : ℝ) ∈ Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ)+1) by simp)
      have fz : fold 0 = 0 := by
        unfold fold
        rw [show ⌊((0 : ℝ)+1)/2⌋ = 0 by rw [Int.floor_eq_iff]; norm_num]
        norm_num
      norm_num [fz] at bad
  have per (x : ℝ) : fold (x+2) = fold x := by
    unfold fold
    rw [show (x+2+1)/2 = (x+1)/2+1 by ring, Int.floor_add_one, Int.cast_add, Int.cast_one]
    congr 1
    ring
  have grid (g : ℝ → ℝ) (dg : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ g x)
      (z : deriv g 0 = 0 ∧ deriv g 1 = 0) (n : ℤ) :
      HasDerivAt (fun t => g (fold t)) 0 (n : ℝ) := by
    have ze : deriv g (fold n) = 0 := by
      have hn : (n : ℝ) ∈ Icc (n : ℝ) (n+1) := ⟨le_rfl, by linarith⟩
      rcases cell n with e | e <;> rw [e hn] <;> simp [z]
    have dh := (dg _ (inside n)).hasDerivAt
    rw [ze] at dh
    have side (m : ℤ) (hm : (n : ℝ) ∈ Icc (m : ℝ) (m+1)) :
        HasDerivWithinAt (fun t => g (fold t)) 0 (Icc (m : ℝ) (m+1)) (n : ℝ) := by
      rcases cell m with e | e
      · rw [e hm] at dh
        exact (dh.comp_sub_const _ _).hasDerivWithinAt.congr
          (fun x hx => congrArg g (e hx)) (congrArg g (e hm))
      · rw [e hm] at dh
        have hh := dh.comp_const_sub _ _
        rw [neg_zero] at hh
        exact hh.hasDerivWithinAt.congr (fun x hx => congrArg g (e hx)) (congrArg g (e hm))
    apply ((side (n-1) (by simp)).union (side n (by simp))).hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds (show (n : ℝ)-1 < n by linarith)
      (show (n : ℝ) < n+1 by linarith))
    intro t ht
    obtain ⟨hl,hr⟩ := ht
    simp only [mem_union, mem_Icc, Int.cast_sub, Int.cast_one]
    rcases le_total t (n : ℝ) with h | h
    · left; constructor <;> linarith
    · right; exact ⟨h,hr.le⟩
  have localize (n : ℤ) (x : ℝ) (hl : (n : ℝ) < x) (hu : x < n+1) :
      fold x ∈ Ioo (0 : ℝ) 1 ∧ DifferentiableAt ℝ fold x ∧
      ∀ g : ℝ → ℝ, deriv (deriv (fun t => g (fold t))) x = deriv (deriv g) (fold x) := by
    have aux (h : ℝ → ℝ) (e : EqOn fold h (Icc (n : ℝ) (n+1))) :
        fold =ᶠ[nhds x] h := by
      filter_upwards [Ioo_mem_nhds hl hu] with y hy using e ⟨hy.1.le,hy.2.le⟩
    rcases cell n with e | e
    · have a := aux _ e
      rw [a.eq_of_nhds]
      refine ⟨⟨by linarith, by linarith⟩, DifferentiableAt.congr_of_eventuallyEq
        (by fun_prop : DifferentiableAt ℝ (fun t => t - (n : ℝ)) x) a, ?_⟩
      intro g
      have h : (fun t => g (fold t)) =ᶠ[nhds x] (fun t => g (t-n)) := a.fun_comp g
      rw [h.deriv.deriv_eq, show deriv (fun t => g (t-n)) = fun t => deriv g (t-n)
        from funext fun t => deriv_comp_sub_const _ _ _, deriv_comp_sub_const]
    · have a := aux _ e
      rw [a.eq_of_nhds]
      refine ⟨⟨by linarith, by linarith⟩, DifferentiableAt.congr_of_eventuallyEq
        (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => n+1-t) x) a, ?_⟩
      intro g
      have h : (fun t => g (fold t)) =ᶠ[nhds x] (fun t => g (n+1-t)) := a.fun_comp g
      rw [h.deriv.deriv_eq, show deriv (fun t => g (n+1-t)) = -(fun t => deriv g (n+1-t))
        from funext fun t => deriv_comp_const_sub _ _ _, deriv.neg, deriv_comp_const_sub, neg_neg]
  have diff (g : ℝ → ℝ) (dg : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ g x)
      (z : deriv g 0 = 0 ∧ deriv g 1 = 0) (x : ℝ) :
      DifferentiableAt ℝ (fun t => g (fold t)) x := by
    rcases (Int.floor_le x).eq_or_lt with e | h
    · rw [← e]
      exact (grid g dg z _).differentiableAt
    · exact (dg _ (inside x)).comp x (localize _ _ h (Int.lt_floor_add_one x)).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [reflectExt2D, base x hx, base y hy]
  · intro x y
    simp only [reflectExt2D, per, and_self]
  · intro x y
    exact ⟨diff (fun t => f t (fold y)) (fun t ht => (df t ht _ (inside y)).1) (dx _ (inside y)) x,
      diff (f (fold x)) (fun t ht => (df _ (inside x) t ht).2) (dy _ (inside x)) y⟩
  · intro k y
    exact (grid (fun t => f t (fold y)) (fun t ht => (df t ht _ (inside y)).1) (dx _ (inside y)) k).deriv
  · intro x k
    exact (grid (f (fold x)) (fun t ht => (df _ (inside x) t ht).2) (dy _ (inside x)) k).deriv
  · intro m n x y h1 h2 h3 h4
    obtain ⟨hx,_,ex⟩ := localize m x h1 h2
    obtain ⟨hy,_,ey⟩ := localize n y h3 h4
    exact (congrArg₂ (· + ·) (ex (fun t => f t (fold y))) (ey (f (fold x)))).trans
      (lap _ hx _ hy)
