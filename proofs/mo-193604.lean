import OMAStatements.S_mo_193604
import Mathlib

/-!
The parity of the total controls the second bit. Triality is the
Hadamard matrix divided by two. Even coordinates satisfy a useful
square congruence modulo eight, while odd ones each contribute at least one.
-/

open OMA.S_mo_193604 in
theorem OMA.solution : type_of% @OMA.S_mo_193604.main := by
  have sums (m : ℕ) (f : Fin m → ℤ) : sumFin m f = ∑ i, f i := by
    induction m with
    | zero => simp [sumFin]
    | succ m ih => rw [sumFin,ih,Fin.sum_univ_castSucc]
  have evenSum (n : ℕ) (hn : 1 ≤ n) (v : Fin (2*n) → ℤ) (h : InWeightLattice n v) :
      sumFin (2*n) v % 2 = 0 := by
    let j : Fin (2*n) := ⟨0,by omega⟩
    have e (i) : v i = 2*(v i/2) + v j%2 := by have := h i j; omega
    rw [sums,Finset.sum_congr rfl (fun i _ => e i),Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rw [mul_assoc]
    omega
  have vec (n : ℕ) (hn : 1 ≤ n) (a b : ℤ) :
      ∃ v, InWeightLattice n v ∧ sumFin (2*n) v = 2*b ∧
        v ⟨0,by omega⟩ % 2 = a%2 ∧ (a = 0 → normSq v = (2*b)^2) := by
    let j : Fin (2*n) := ⟨0,by omega⟩
    let v (i : Fin (2*n)) := a + if i = j then 2*(b-n*a) else 0
    refine ⟨v,?_,?_,?_,?_⟩
    · intro i k
      unfold v
      split_ifs <;> omega
    · simp [sums,v,Finset.sum_add_distrib]
      ring
    · simp only [v,j,if_true]
      omega
    · rintro rfl
      have e (i) : v i * v i = if i = j then (2*b)^2 else 0 := by
        unfold v
        split <;> simp [pow_two]
      simp [normSq,dotInt,sums,e]
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn
    refine ⟨?_,?_,?_,?_⟩
    · intro v w hv hw
      have ev := evenSum n hn v hv
      have ew := evenSum n hn w hw
      have e : sumFin (2*n) (vecAdd v w) = sumFin (2*n) v + sumFin (2*n) w := by
        simp [sums,vecAdd,Finset.sum_add_distrib]
      constructor
      · intro i j
        have := hv i j
        have := hw i j
        unfold vecAdd
        omega
      · simp only [centerMap,z2Add,phi1,phi2,e,Prod.mk.injEq]
        have xorEq (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
            (h : p ↔ ¬ (q ↔ r)) : decide p = xor (decide q) (decide r) := by
          by_cases hq : q <;> by_cases hr : r <;> simp [h,hq,hr]
        constructor
        · apply xorEq
          unfold vecAdd
          omega
        · apply xorEq
          omega
    · intro v hv
      simp only [centerMap,phi1,phi2,InRootLattice,Prod.mk.injEq,decide_eq_false_iff_not,not_not]
      exact and_congr_left (fun _ => ⟨fun h i => (hv i _).trans h,fun h => h _⟩)
    · rintro ⟨a,b⟩
      obtain ⟨v,hv,e,f,_⟩ := vec n hn (if a then 1 else 0) (if b then 1 else 0)
      refine ⟨v,hv,?_⟩
      cases a <;> cases b <;> simp [centerMap,phi1,phi2,e,f]
    · intro S h hc
      have ab := hc (false,true) (true,false)
      have ac := hc (false,true) (true,true)
      have bc := hc (true,false) (true,true)
      simp [z2Add] at ab ac bc
      simp [Prod.forall,Bool.forall_bool]
      tauto
  · intro n hn
    have inv (v : Fin (2*n) → ℤ) : outerFlip (outerFlip v) = v := by
      funext i
      unfold outerFlip
      split <;> simp
    have par (v : Fin (2*n) → ℤ) (i) : outerFlip v i % 2 = v i % 2 := by
      unfold outerFlip
      split <;> omega
    let j : Fin (2*n) := ⟨2*n-1,by omega⟩
    have flip (v : Fin (2*n) → ℤ) :
        sumFin (2*n) (outerFlip v) = sumFin (2*n) v - 2*v j := by
      have eq (i : Fin (2*n)) : outerFlip v i = v i - if i = j then 2*v j else 0 := by
        by_cases e : i = j
        · subst i
          have last : j.val+1 = 2*n := by change 2*n-1+1 = 2*n; omega
          simp only [outerFlip,last,if_true]
          ring
        · have ne : i.val+1 ≠ 2*n := by
            intro hi
            apply e
            apply Fin.ext
            change i.val = 2*n-1
            omega
          simp [outerFlip,e,ne]
      simp [sums,eq,Finset.sum_sub_distrib]
    refine ⟨inv,?_,?_,?_,?_,?_⟩
    · intro v w
      unfold dotInt
      congr 1
      funext i
      unfold outerFlip
      split <;> simp
    · simp only [InWeightLattice,par,iff_self,implies_true]
    · intro v
      simp only [InRootLattice,par,flip]
      exact and_congr_right (fun h => by have := h j; omega)
    · simp only [InSO,InWeightLattice,phi1,par,iff_self,implies_true]
    · intro v
      simp only [InSemiSpinPlus,InSemiSpinMinus,InWeightLattice,phi1,phi2,par,flip]
      apply and_congr_right
      intro h
      have := evenSum n hn v h
      have := h j ⟨0,by omega⟩
      conv => rhs; rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq,decide_eq_false_iff_not]
      omega
  · have eq (v : Fin 4 → ℤ) (h : InWeightLattice 2 v) :
        2*triality4 v 0 = v 0+v 1+v 2+v 3 ∧
        2*triality4 v 1 = v 0+v 1-v 2-v 3 ∧
        2*triality4 v 2 = v 0-v 1+v 2-v 3 ∧
        2*triality4 v 3 = v 0-v 1-v 2+v 3 := by
      have := h 0 1
      have := h 0 2
      have := h 0 3
      change 2*((v 0+v 1+v 2+v 3)/2) = _ ∧ 2*((v 0+v 1-v 2-v 3)/2) = _ ∧
        2*((v 0-v 1+v 2-v 3)/2) = _ ∧ 2*((v 0-v 1-v 2+v 3)/2) = _
      omega
    have s4 (v : Fin 4 → ℤ) : sumFin 4 v = v 0+v 1+v 2+v 3 := by
      change 0+v 0+v 1+v 2+v 3 = _
      rw [zero_add]
    have four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have wt (v : Fin 4 → ℤ) (h : InWeightLattice 2 v) : InWeightLattice 2 (triality4 v) := by
      obtain ⟨e,f,g,k⟩ := eq v h
      have := h 0 1
      have := h 0 2
      have := h 0 3
      have par (i : Fin 4) : triality4 v i % 2 = triality4 v 0 % 2 := by
        rcases four i with rfl|rfl|rfl|rfl <;> omega
      exact fun i j => (par i).trans (par j).symm
    refine ⟨?_,?_,wt,?_,?_⟩
    · intro v h
      obtain ⟨a,b,c,d⟩ := eq v h
      obtain ⟨e,f,g,k⟩ := eq _ (wt v h)
      funext i
      rcases four i with rfl|rfl|rfl|rfl <;> omega
    · intro v w hv hw
      obtain ⟨a,b,c,d⟩ := eq v hv
      obtain ⟨e,f,g,k⟩ := eq w hw
      unfold dotInt
      rw [s4,s4]
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      simp only [mul_add,show ∀ x y : ℤ, 4*(x*y) = (2*x)*(2*y) by intros; ring,
        a,b,c,d,e,f,g,k]
      ring
    · rintro v ⟨h,s⟩
      have hv : InWeightLattice 2 v := fun i j => (h i).trans (h j).symm
      obtain ⟨a,b,c,d⟩ := eq v hv
      change sumFin 4 v % 4 = 0 at s
      rw [s4] at s
      constructor
      · intro i
        exact (wt v hv i 0).trans (show triality4 v 0 % 2 = 0 by omega)
      · change sumFin 4 (triality4 v) % 4 = 0
        rw [s4]
        have : v 0 % 2 = 0 := h 0
        omega
    · intro v h
      obtain ⟨a,b,c,d⟩ := eq v h
      simp only [InSO,InSemiSpinPlus,h,wt v h,true_and,phi1,phi2,decide_eq_false_iff_not,
        not_not]
      change v 0 % 2 = 0 ↔ sumFin 4 (triality4 v) % 4 = 0
      rw [s4]
      omega
  · intro n hn
    obtain ⟨v,hv,_,p,q⟩ := vec n (by omega) 0 1
    have so : InSO n (by omega) v := ⟨hv,by simp [phi1,p]⟩
    have four : normSq v = 4 := q rfl
    let j : Fin (2*n) := ⟨0,by omega⟩
    have aux (w : Fin (2*n) → ℤ) (hw : InWeightLattice n w) (e : normSq w = 4) :
        phi1 (n := n) (by omega) w = false ∧ phi2 w = true := by
      have even : w j % 2 = 0 := by
        by_contra ne
        have lo (i) : 1 ≤ w i * w i := by
          have := hw i j
          rcases lt_or_ge (w i) 0 with l|l
          · nlinarith [show w i ≤ -1 by omega]
          · nlinarith [show 1 ≤ w i by omega]
        have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo i)
        simp only [normSq,dotInt,sums] at e
        simp [e] at le
        omega
      have mod (m : ℕ) (u : Fin m → ℤ) (hu : ∀ i, u i % 2 = 0) :
          sumFin m (fun i => u i*u i) % 8 = (2*sumFin m u)%8 := by
        induction m with
        | zero => rfl
        | succ m ih =>
          have he := ih (fun i => u i.castSucc) (fun i => hu _)
          let z := u (Fin.last m)
          have hz : z%2 = 0 := hu _
          have ez : (z*z)%8 = (2*z)%8 := by
            rw [Int.mul_emod,Int.mul_emod 2 z]
            have : z%8 = 0 ∨ z%8 = 2 ∨ z%8 = 4 ∨ z%8 = 6 := by omega
            rcases this with t|t|t|t <;> rw [t] <;> decide
          rw [sumFin,sumFin,mul_add,Int.add_emod,he,ez,← Int.add_emod]
      have r := mod _ w (fun i => (hw i j).trans even)
      unfold normSq dotInt at e
      rw [e] at r
      exact ⟨decide_eq_false_iff_not.mpr (not_not.mpr even),
        decide_eq_true (show sumFin (2*n) w % 4 ≠ 0 by omega)⟩
    have plus (w) (h : InSemiSpinPlus n w) (e : normSq w = 4) : False := by
      have := (aux w h.1 e).2
      exact Bool.false_ne_true (h.2.symm.trans this)
    have minus (w) (h : InSemiSpinMinus n (by omega) w) (e : normSq w = 4) : False := by
      obtain ⟨a,b⟩ := aux w h.1 e
      exact Bool.false_ne_true (a.symm.trans (h.2.trans b))
    exact ⟨⟨v,so,four⟩,plus,minus,
      fun ⟨f,h,k⟩ => plus _ (k v so) ((h v).trans four),
      fun ⟨f,h,k⟩ => minus _ (k v so) ((h v).trans four)⟩
