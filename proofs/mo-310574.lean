import OMAStatements.S_mo_310574
import Mathlib

/-!
Compare consecutive slopes by cross multiplication. Use the first ray coordinates to complete squares in the intersection form.
-/

open OMA.S_mo_310574 in
theorem OMA.solution : type_of% @OMA.S_mo_310574.main := by
  have hull (H : NewtonHull) (i : ℕ) (hi : i < H.numEdges) :
      Nat.gcd (edgeNormal H i).1 (edgeNormal H i).2 = 1 ∧
      reesVal (edgeNormal H i) (H.vx i) (H.vy i) =
        reesVal (edgeNormal H i) (H.vx (i+1)) (H.vy (i+1)) ∧
      ∀ j, j ≤ H.numEdges → j ≠ i → j ≠ i+1 →
        reesVal (edgeNormal H i) (H.vx i) (H.vy i) <
        reesVal (edgeNormal H i) (H.vx j) (H.vy j) := by
    let x := fun k => H.vx (k+1) - H.vx k
    let y := fun k => H.vy k - H.vy (k+1)
    have xp (k) (hk : k < H.numEdges) : 0 < x k := Nat.sub_pos_of_lt (H.vx_strict k hk)
    have yp (k) (hk : k < H.numEdges) : 0 < y k := Nat.sub_pos_of_lt (H.vy_strict k hk)
    have slope (a b : ℕ) (hab : a < b) (hb : b < H.numEdges) : x a*y b < x b*y a := by
      induction b, hab using Nat.le_induction with
      | base => exact H.convex a hb
      | succ b l ih =>
        have s : x b*y (b+1) < x (b+1)*y b := H.convex b hb
        have h := ih (by omega)
        apply (mul_lt_mul_iff_right₀ (xp b (by omega))).mp
        calc
          _ = x a*(x b*y (b+1)) := by ring
          _ < x a*(x (b+1)*y b) := Nat.mul_lt_mul_of_pos_left s (xp a (by omega))
          _ = x (b+1)*(x a*y b) := by ring
          _ < x (b+1)*(x b*y a) := Nat.mul_lt_mul_of_pos_left h (xp _ hb)
          _ = _ := by ring
    let g := Nat.gcd (y i) (x i)
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (yp i hi)
    let V := fun j => reesVal (edgeNormal H i) (H.vx j) (H.vy j)
    have scale (j) : g * V j = y i * H.vx j + x i * H.vy j := by
      change g * (y i / g * H.vx j + x i / g * H.vy j) = _
      rw [mul_add, ← mul_assoc, ← mul_assoc g, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    have step (k) (hk : k < H.numEdges) :
        g * V (k+1) + x i*y k = g * V k + x k*y i := by
      rw [scale,scale,show H.vx (k+1) = H.vx k + x k from
        (Nat.add_sub_of_le (H.vx_strict k hk).le).symm,
        show H.vy k = H.vy (k+1) + y k from (Nat.add_sub_of_le (H.vy_strict k hk).le).symm]
      ring
    have eq : V i = V (i+1) := by
      apply mul_left_cancel₀ gp.ne'
      have st := step i hi
      omega
    refine ⟨Nat.coprime_div_gcd_div_gcd gp,eq,?_⟩
    intro j hj ne ne'
    change V i < V j
    apply (mul_lt_mul_iff_right₀ gp).mp
    rcases lt_or_gt_of_ne ne with l|l
    · have down : StrictAntiOn (fun k => g*V k) (Set.Iic i) := by
        apply strictAntiOn_Iic_of_succ_lt
        intro k hk
        change g * V (k+1) < g * V k
        have st := step k (by omega)
        have := slope k i hk hi
        omega
      exact down l.le (Set.mem_Iic.mpr le_rfl) l
    · rw [eq]
      have h : i+1 < j := by omega
      clear ne ne' l
      induction j, h using Nat.le_induction with
      | base =>
        change g * V (i+1) < g * V (i+1+1)
        have st := step (i+1) (by omega)
        have := slope i (i+1) (by omega) (by omega)
        omega
      | succ j l ih =>
        have st := step j (by omega)
        have := slope i j (by omega) (by omega)
        exact lt_trans (ih (by omega)) (by omega)
  have xp (F : SmoothFan) (k) (hk : k ≤ F.numExc) : 0 < (F.ray k).1 := by
    cases k with
    | zero => rw [F.ray_zero]; decide
    | succ k => exact (F.ray_pos _ (by omega) hk).1
  have rel (F : SmoothFan) (k) (hk : 1 ≤ k) (hl : k ≤ F.numExc) :
      (F.ray (k-1)).1 + (F.ray (k+1)).1 = selfIntNeg F k * (F.ray k).1 ∧
      (F.ray (k-1)).2 + (F.ray (k+1)).2 = selfIntNeg F k * (F.ray k).2 := by
    have a := F.unimodular (k-1) (by omega)
    rw [Nat.sub_add_cancel hk] at a
    have b := F.unimodular k hl
    unfold selfIntNeg
    unfold det2 at a b ⊢
    constructor
    · linear_combination -(F.ray (k+1)).1*a - (F.ray (k-1)).1*b
    · linear_combination -(F.ray (k+1)).2*a - (F.ray (k-1)).2*b
  refine ⟨hull,?_,?_,?_,?_,by decide⟩
  · intro H i j l h e
    have a := (hull H i (by omega)).2.2 (j+1) h (by omega) (by omega)
    have b := (hull H j h).2.2 i (by omega) (by omega) (by omega)
    rw [e,← (hull H j h).2.1] at a
    exact (lt_asymm a b)
  · intro F k hk hl
    obtain ⟨a,b⟩ := rel F k hk hl
    have p := xp F k hl
    refine ⟨?_,a,b,fun _ e => mul_right_cancel₀ p.ne' (e.symm.trans a)⟩
    have q := xp F (k-1) (by omega)
    have r : 0 ≤ (F.ray (k+1)).1 := by
      rcases hl.eq_or_lt with h|h
      · rw [h,F.ray_last]
      exact (xp F _ h).le
    change 1 ≤ selfIntNeg F k
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show selfIntNeg F k ≤ 0 by omega) p.le
    omega
  · intro u v w z a b c
    simp only [det2] at a b c ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro F c hc
    let x := fun n => (F.ray n).1
    let P := fun n => sumFrom1 n (fun k => selfIntNeg F k * (c k*c k)) -
      2 * sumFrom1 (n-1) (fun k => c k*c (k+1))
    let E := fun n => x n * P n - x (n+1)*c n^2
    have aux (n) (hn : 1 ≤ n) (hl : n ≤ F.numExc) :
        0 < E n ∨ (E n = 0 ∧ ∀ k, 1 ≤ k → k ≤ n → c k = 0) := by
      induction n, hn using Nat.le_induction with
      | base =>
        have a := (rel F 1 le_rfl hl).1
        rw [Nat.sub_self,F.ray_zero] at a
        have e : E 1 = c 1^2 := by
          simp [E,P,x,sumFrom1]
          linear_combination -(c 1)^2*a
        rw [e]
        by_cases h : c 1 = 0
        · exact Or.inr ⟨by simp [h],fun k u v => by rwa [show k = 1 by omega]⟩
        exact Or.inl (sq_pos_of_ne_zero h)
      | succ n hn ih =>
        have p : 0 < x n := xp F n (by omega)
        have q : 0 < x (n+1) := xp F _ hl
        have recP : P (n+1) = P n + selfIntNeg F (n+1)* (c (n+1)*c (n+1)) -
            2*c n*c (n+1) := by
          cases n with
          | zero => omega
          | succ n => simp only [P,Nat.add_sub_cancel,sumFrom1]; ring
        have recE : x n * E (n+1) = x (n+1)*E n + (x n*c (n+1)-x (n+1)*c n)^2 := by
          have a : x n + x (n+1+1) = selfIntNeg F (n+1)*x (n+1) :=
            (rel F (n+1) (by omega) hl).1
          unfold E
          rw [recP]
          linear_combination -x n*c (n+1)^2*a
        rcases ih (by omega) with h | ⟨h,l⟩
        · left
          apply pos_of_mul_pos_right _ p.le
          rw [recE]
          positivity
        rw [h,l n hn le_rfl] at recE
        by_cases t : c (n+1) = 0
        · right
          simp [t,p.ne'] at recE
          refine ⟨recE,?_⟩
          intro k u v
          rcases v.eq_or_lt with rfl|s
          · exact t
          exact l k u (by omega)
        left
        apply pos_of_mul_pos_right _ p.le
        rw [recE]
        simp only [mul_zero,zero_add,sub_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero p.ne' t)
    have e : 0 < E F.numExc := by
      rcases aux F.numExc F.numExc_pos le_rfl with h|⟨_,l⟩
      · exact h
      obtain ⟨k,u,v,w⟩ := hc
      exact (w (l k u v)).elim
    unfold E at e
    have l : x (F.numExc+1) = 0 := by simp [x,F.ray_last]
    rw [l,zero_mul,sub_zero] at e
    have := pos_of_mul_pos_right e (xp F _ le_rfl).le
    unfold P at this
    unfold intForm
    omega
