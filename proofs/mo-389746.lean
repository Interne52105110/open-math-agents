import OMAStatements.S_mo_389746
import Mathlib

/-!
Split words into prefix cases. A leaf expansion duplicates one depth and
increments both copies, so it respects parity. Comb trees with an interior
padding subtree realize arbitrary differences of endpoint depths.
-/

open OMA.S_mo_389746 in
theorem OMA.solution : type_of% @OMA.S_mo_389746.main := by
  have splitW (w : CantorWord) : ∃ b v, w = consBit b v := by
    refine ⟨w 0,tailWord w,?_⟩
    funext i
    cases i <;> rfl
  have inv (n) (w : CantorWord) : thompsonXInv n (thompsonX n w) = w ∧
      thompsonX n (thompsonXInv n w) = w := by
    induction n generalizing w with
    | zero =>
      obtain ⟨b,v,rfl⟩ := splitW w
      obtain ⟨c,u,rfl⟩ := splitW v
      cases b <;> cases c <;> exact ⟨rfl,rfl⟩
    | succ n ih =>
      obtain ⟨b,v,rfl⟩ := splitW w
      cases b
      · exact ⟨rfl,rfl⟩
      exact ⟨congrArg (consBit true) (ih v).1,congrArg (consBit true) (ih v).2⟩
  have comm (f g w) : embedLeft f (embedRight g w) = embedRight g (embedLeft f w) := by
    obtain ⟨b,v,rfl⟩ := splitW w
    cases b <;> rfl
  have count (T) : leafCount T = caretCount T + 1 := by
    induction T with
    | leaf => rfl
    | node l r a b => rw [leafCount,caretCount,a,b]; omega
  refine ⟨fun n w => (inv n w).1,fun n w => (inv n w).2,?_,?_,comm,
    fun _ _ => rfl,?_,?_,count,?_,?_,?_⟩
  · intro k
    induction k with
    | zero =>
      rintro (_|n) w h
      · omega
      obtain ⟨b,v,rfl⟩ := splitW w
      obtain ⟨c,u,rfl⟩ := splitW v
      cases b <;> cases c <;> rfl
    | succ k ih =>
      rintro (_|n) w h
      · omega
      obtain ⟨b,v,rfl⟩ := splitW w
      cases b
      · rfl
      exact congrArg (consBit true) (ih n v (by omega))
  · refine ⟨consBit true (consBit false (consBit true (fun _ => false))), fun h => ?_⟩
    exact Bool.false_ne_true (congrFun h 2)
  · intro j
    induction j with
    | zero =>
      rintro (_|k) w
      · rfl
      exact comm _ _ _
    | succ j ih =>
      rintro (_|k) w
      · exact (comm _ _ _).symm
      obtain ⟨b,v,rfl⟩ := splitW w
      cases b
      · rfl
      exact congrArg (consBit true) (ih k v)
  · intro k m hm
    have lift (f g : CantorWord → CantorWord) (b)
        (e : ∀ x, g (consBit b x) = consBit b (f x))
        (h : ∃ w, iterMap f m w ≠ w) : ∃ w, iterMap g m w ≠ w := by
      obtain ⟨w,hw⟩ := h
      have aux (n) : iterMap g n (consBit b w) = consBit b (iterMap f n w) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterMap,ih,e]; rfl
      refine ⟨consBit b w, fun he => hw ?_⟩
      rw [aux] at he
      exact congrArg tailWord he
    induction k with
    | zero =>
      apply lift thompsonX0 _ false (fun _ => rfl)
      let w := consBit false (fun _ => true)
      have a (n) : iterMap thompsonX0 n w 0 = false := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterMap,thompsonX0,if_pos ih]; rfl
      refine ⟨w,fun e => ?_⟩
      cases m with
      | zero => omega
      | succ m =>
        have t := congrFun e 1
        rw [iterMap,thompsonX0,if_pos (a m)] at t
        exact Bool.false_ne_true ((a m).symm.trans t)
    | succ k ih => exact lift (commGen k) _ true (fun _ => rfl) ih
  · intro P
    have := P.balanced
    rw [count,count] at this
    unfold signedEdgeSum
    omega
  · intro P i hi
    let dup (f : ℕ → ℕ) (n : ℕ) : List ℕ → List ℕ :=
      Nat.rec (motive := fun _ => List ℕ → List ℕ)
        (fun l => match l with
          | [] => []
          | x :: xs => f x :: f x :: xs)
        (fun _ recFn l => match l with
          | [] => []
          | x :: xs => x :: recFn xs) n
    have dl (f n) (x : ℕ) (xs : List ℕ) :
        dup f (n+1) (x::xs) = x :: dup f n xs := rfl
    have dr (f) (x : ℕ) (xs : List ℕ) :
        dup f 0 (x::xs) = f x :: f x :: xs := rfl
    have mapD (f g u : ℕ → ℕ) (eq : ∀ x, u (f x) = g (u x))
        (l : List ℕ) (n) : (dup f n l).map u = dup g n (l.map u) := by
      induction l generalizing n with
      | nil => cases n <;> rfl
      | cons x xs ih => cases n <;> simp only [dl,dr,List.map_cons,eq,ih]
    have appD (f) (l r : List ℕ) (n) : dup f n (l++r) =
        if n < l.length then dup f n l ++ r else l ++ dup f (n-l.length) r := by
      induction l generalizing n with
      | nil => simp
      | cons x xs ih =>
        cases n with
        | zero => simp [dr]
        | succ n =>
          simp only [List.cons_append,dl,ih,List.length_cons,Nat.succ_lt_succ_iff,
            Nat.succ_sub_succ_eq_sub]
          split <;> rfl
    have len (T) : (depthList T).length = leafCount T := by
      induction T <;> simp_all only [depthList,List.length_append,List.length_map,
        List.length_cons,List.length_nil,leafCount]
    have exp (T n) (h : n < leafCount T) :
        leafCount (expandLeaf T n) = leafCount T + 1 ∧
        leftDepth (expandLeaf T n) = leftDepth T + (if n = 0 then 1 else 0) ∧
        rightDepth (expandLeaf T n) = rightDepth T + (if n+1 = leafCount T then 1 else 0) ∧
        depthList (expandLeaf T n) = dup Nat.succ n (depthList T) := by
      induction T generalizing n with
      | leaf =>
        rw [leafCount] at h
        have : n = 0 := by omega
        subst n
        exact ⟨rfl,rfl,rfl,rfl⟩
      | node l r a b =>
        rw [leafCount] at h
        have L := count l
        have R := count r
        rw [expandLeaf,depthList,appD,List.length_map,len]
        split
        · obtain ⟨a1,a2,_,a4⟩ := a n (by omega)
          rw [leafCount,leafCount,leftDepth,leftDepth,rightDepth,rightDepth,depthList,
            a1,a2,a4,mapD Nat.succ Nat.succ (· + 1) (fun _ => rfl)]
          refine ⟨by omega,?_,?_,rfl⟩ <;> split_ifs <;> omega
        · obtain ⟨b1,_,b3,b4⟩ := b (n-leafCount l) (by omega)
          rw [leafCount,leafCount,leftDepth,leftDepth,rightDepth,rightDepth,depthList,
            b1,b3,b4,mapD Nat.succ Nat.succ (· + 1) (fun _ => rfl)]
          refine ⟨by omega,?_,?_,rfl⟩ <;> split_ifs <;> omega
    obtain ⟨t1,t2,t3,t4⟩ := exp _ _ hi
    obtain ⟨_,u2,u3,u4⟩ := exp P.bot i (P.balanced ▸ hi)
    refine ⟨t1,?_,?_,?_⟩
    · simp only [leftSlope,stabilize,t2,u2]; omega
    · simp only [rightSlope,stabilize,t3,u3,P.balanced]; omega
    · intro h
      have par (l r : List ℕ) (e : l.length = r.length) :
          (∀ j, l.getD j 0 % 2 = r.getD j 0 % 2) ↔ l.map (· % 2) = r.map (· % 2) := by
        constructor
        · intro he
          apply List.ext_getElem (by simp [e])
          intro j a b
          simp only [List.length_map] at a b
          simpa [List.getD,a,b] using he j
        · intro he j
          by_cases hj : j < l.length
          · have hj' : j < r.length := e ▸ hj
            have t := congrArg (fun s : List ℕ => s[j]?) he
            simpa [List.getD,hj,hj'] using t
          · have hj' : ¬ j < r.length := e ▸ hj
            simp [List.getD,List.getElem?_eq_none (not_lt.mp hj),
              List.getElem?_eq_none (not_lt.mp hj')]
      have e := (par (depthList P.top) (depthList P.bot) (by rw [len,len,P.balanced])).mp h
      apply (par (depthList (stabilize P i hi).top) (depthList (stabilize P i hi).bot) (by rw [len,len,(stabilize P i hi).balanced])).mpr
      have d := mapD Nat.succ (fun x => (x+1)%2) (· % 2) (fun x => by omega)
      simp only [stabilize,t4,u4,d,e]
  · intro a b
    have tree (n : ℕ) : ∃ l r, leafCount l = n+1 ∧ leafCount r = n+1 ∧
        leftDepth l = n ∧ rightDepth r = n := by
      induction n with
      | zero => exact ⟨.leaf,.leaf,rfl,rfl,rfl,rfl⟩
      | succ n ih =>
        obtain ⟨l,r,h,g,u,v⟩ := ih
        exact ⟨.node l .leaf,.node .leaf r,by simp [leafCount,h],
          by simp [leafCount,g];omega,by simp [leftDepth,u];omega,by simp [rightDepth,v];omega⟩
    have make (n x y : ℕ) (h : x+y ≤ n) : ∃ T, leafCount T = n+3 ∧
        leftDepth T = x+2 ∧ rightDepth T = y+1 := by
      obtain ⟨l,_,hl,_,dl,_⟩ := tree x
      obtain ⟨_,r,_,hr,_,dr⟩ := tree y
      obtain ⟨s,_,hs,_⟩ := tree (n-(x+y))
      refine ⟨.node (.node l s) r,?_⟩
      simp only [leafCount,leftDepth,rightDepth,hl,hr,dl,dr]
      omega
    let n := a.natAbs + b.natAbs
    obtain ⟨l,hl,x,y⟩ := make n a.toNat b.toNat (by unfold n;omega)
    obtain ⟨r,hr,u,v⟩ := make n (-a).toNat (-b).toNat (by unfold n;omega)
    refine ⟨⟨l,r,hl.trans hr.symm⟩,?_⟩
    simp only [leftSlope,rightSlope,x,y,u,v]
    omega
