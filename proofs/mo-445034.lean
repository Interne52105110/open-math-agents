import OMAStatements.S_mo_445034
import Mathlib

/-!
Use an integer trefoil whose nonadjacent vertices are farther apart than every cycle edge.
Compare the two incident weights at each vertex, then sum to count each edge twice.
Check the projection and coloring identities by finite computation.
-/

open OMA.S_mo_445034 in
theorem OMA.solution : type_of% @OMA.S_mo_445034.main := by
  let P : Fin 15 → Pt3 := ![⟨7,-31,-21⟩,
    ⟨57,-21,-24⟩,
    ⟨73,20,0⟩,
    ⟨38,47,24⟩,
    ⟨-10,30,21⟩,
    ⟨-30,9,-21⟩,
    ⟨-46,-39,-24⟩,
    ⟨-19,-73,0⟩,
    ⟨22,-56,24⟩,
    ⟨31,-7,21⟩,
    ⟨23,21,-21⟩,
    ⟨-10,59,-24⟩,
    ⟨-54,53,0⟩,
    ⟨-60,9,24⟩,
    ⟨-21,-23,21⟩]
  refine ⟨⟨P,?_,?_⟩,by decide,by decide,by decide,?_,?_⟩
  · have near : ∀ i : Fin 15, distSq (P i) (P (cycNext i)) < 2700 ∧
        distSq (P i) (P (cycPrev i)) < 2700 := by
      unfold P
      decide
    have far : ∀ i j : Fin 15, j ≠ i → j ≠ cycNext i → j ≠ cycPrev i →
        2700 ≤ distSq (P i) (P j) := by
      unfold P
      decide
    intro W p
    let _ : Zero W.α := ⟨W.zero⟩
    let _ : Add W.α := ⟨W.add⟩
    let _ : AddCommMonoid W.α := {
      zero := W.zero
      add := W.add
      zero_add := W.zero_add
      add_zero := fun x => (W.add_comm _ _).trans (W.zero_add x)
      add_assoc := W.add_assoc
      add_comm := W.add_comm
      nsmul := nsmulRec }
    let d (i j : Fin 15) := W.w (distSq (P i) (P j))
    let f (i : Fin 15) := d i (cycNext i) + d i (cycPrev i)
    let g (q : Perm 15) (i : Fin 15) :=
      d (q.toFun i) (q.toFun (cycNext i)) + d (q.toFun i) (q.toFun (cycPrev i))
    have sum (u : Fin 15 → W.α) (m : ℕ) (h : m ≤ 15) :
        sumFinAux W m 15 h u = ∑ i : Fin m, u (i.castLE h) := by
      induction m with
      | zero => rw [sumFinAux, Fin.sum_univ_zero]; rfl
      | succ m ih => rw [sumFinAux, ih, Fin.sum_univ_castSucc]; rfl
    have twice (q : Perm 15) : (∑ i, g q i) = tourLength W P q + tourLength W P q := by
      unfold tourLength g
      rw [sum, Finset.sum_add_distrib]
      congr 1
      let e : Equiv.Perm (Fin 15) := ⟨cycPrev,cycNext,by decide,by decide⟩
      refine Fintype.sum_equiv e _ _ fun i => ?_
      change d (q.toFun i) (q.toFun (cycPrev i)) = d (q.toFun (cycPrev i)) (q.toFun (cycNext (cycPrev i)))
      rw [(show ∀ x : Fin 15, cycNext (cycPrev x) = x by decide) i]
      have flip (x y : ℤ) : (x-y).natAbs = (y-x).natAbs := by omega
      simp only [d,distSq,flip]
    have localCmp (x a b : Fin 15) (ha : a ≠ x) (hb : b ≠ x) (hab : a ≠ b) :
        W.le (f x) (d x a + d x b) ∧
        (a ≠ cycNext x → a ≠ cycPrev x → W.lt (f x) (d x a + d x b)) := by
      have plus {u v w z : W.α} (h : W.lt u w) (k : W.le v z) : W.lt (u+v) (w+z) :=
        W.lt_of_lt_of_le _ _ _ (W.add_lt_add_right _ _ v h)
          (W.add_le_add _ _ _ _ (W.le_refl w) k)
      have big (i : Fin 15) (hi : i ≠ x) (h : i ≠ cycNext x) (k : i ≠ cycPrev x) :
          W.lt (d x (cycNext x)) (d x i) ∧ W.lt (d x (cycPrev x)) (d x i) :=
        ⟨W.w_strictMono _ _ ((near x).1.trans_le (far _ _ hi h k)),
         W.w_strictMono _ _ ((near x).2.trans_le (far _ _ hi h k))⟩
      unfold f
      by_cases an : a = cycNext x
      · subst a
        refine ⟨W.add_le_add _ _ _ _ (W.le_refl _) ?_,fun h => (h rfl).elim⟩
        by_cases e : b = cycPrev x
        · subst b; exact W.le_refl _
        exact W.le_of_lt _ _ (big b hb (Ne.symm hab) e).2
      by_cases ap : a = cycPrev x
      · subst a
        rw [add_comm (d x (cycNext x))]
        refine ⟨W.add_le_add _ _ _ _ (W.le_refl _) ?_,fun _ h => (h rfl).elim⟩
        by_cases e : b = cycNext x
        · subst b; exact W.le_refl _
        exact W.le_of_lt _ _ (big b hb e (Ne.symm hab)).1
      suffices h : W.lt (d x (cycNext x) + d x (cycPrev x)) (d x a + d x b) from
        ⟨W.le_of_lt _ _ h,fun _ _ => h⟩
      by_cases bn : b = cycNext x
      · subst b
        rw [add_comm (d x (cycNext x))]
        exact plus (big a ha an ap).2 (W.le_refl _)
      apply plus (big a ha an ap).1
      by_cases bp : b = cycPrev x
      · subst b; exact W.le_refl _
      exact W.le_of_lt _ _ (big b hb bn bp).2
    let e : Equiv.Perm (Fin 15) := ⟨p.toFun,p.invFun,p.left_inv,p.right_inv⟩
    have cmp (i : Fin 15) := localCmp (p.toFun i) (p.toFun (cycNext i)) (p.toFun (cycPrev i))
      (e.injective.ne ((show ∀ j : Fin 15, cycNext j ≠ j by decide) i))
      (e.injective.ne ((show ∀ j : Fin 15, cycPrev j ≠ j by decide) i))
      (e.injective.ne ((show ∀ j : Fin 15, cycNext j ≠ cycPrev j by decide) i))
    have le (s : Finset (Fin 15)) : W.le (∑ i ∈ s, f (p.toFun i)) (∑ i ∈ s, g p i) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact W.le_refl _
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact W.add_le_add _ _ _ _ (cmp i).1 ih
    have eq : (∑ i, f (p.toFun i)) = tourLength W P (permId 15) + tourLength W P (permId 15) :=
      (Equiv.sum_comp e f).trans (twice (permId 15))
    constructor
    · apply W.le_of_double_le
      change W.le (tourLength W P (permId 15) + tourLength W P (permId 15))
        (tourLength W P p + tourLength W P p)
      rw [← eq, ← twice]
      exact le _
    · intro h
      unfold isCanonicalCycle at h
      push Not at h
      obtain ⟨i,hi,hj⟩ := h
      apply W.lt_of_double_lt
      change W.lt (tourLength W P (permId 15) + tourLength W P (permId 15))
        (tourLength W P p + tourLength W P p)
      rw [← eq, ← twice, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (g p) (Finset.mem_univ i)]
      exact W.lt_of_lt_of_le _ _ _ (W.add_lt_add_right _ _ _ ((cmp i).2 hi hj))
        (W.add_le_add _ _ _ _ (W.le_refl _) (le _))
  · let _ (a b c : Pt3) : Decidable (onSegXY a b c) := by
      unfold onSegXY
      infer_instance
    let _ (a b c d : Pt3) : Decidable (closedSegIntersectXY a b c d) := by
      unfold closedSegIntersectXY
      infer_instance
    let _ (a b c d : Pt3) : Decidable (transverseOverXY a b c d) := by
      dsimp only [transverseOverXY]
      infer_instance
    let _ (i j : Fin 15) : Decidable (nonAdjEdge i j) := by
      unfold nonAdjEdge
      infer_instance
    refine ⟨?_,13,3,8,0,5,10,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_⟩
    · unfold IsRegularPolyDiagram P
      decide
    · unfold P
      decide
    · unfold P
      decide
    · unfold P
      decide
    · unfold P
      decide
    · refine ⟨id,?_,0,1,by decide⟩
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
  · rintro o ⟨_,_,a,b,h⟩
    exact h (congrArg _ (Subsingleton.elim a b))
  · rintro o _ ⟨c,h,a,b,ne⟩
    have k : (2 * (c o).val) % 3 = ((c 0).val + (c 1).val) % 3 := h _ (List.mem_cons_self ..)
    fin_cases o <;> fin_cases a <;> fin_cases b <;> simp at k ne <;> omega