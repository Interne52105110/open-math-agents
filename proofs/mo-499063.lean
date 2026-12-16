import OMAStatements.S_mo_499063
import Mathlib

/-!
Integrate compatible arrays by filling rows and columns. The kernel is determined by low order entries, so rank-nullity at three orders rules out a short resolution.
-/

set_option maxHeartbeats 5500000 in
open OMA.S_mo_499063 in
theorem OMA.solution : type_of% @OMA.S_mo_499063.main := by
  have pair (s : ℕ) (u : A) : Pair s u 0 0 ↔ Box (s+2) u := by
    constructor
    · rintro ⟨a,b⟩ i j h (hi|hj)
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [add_comm]
        exact a k j (by omega)
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [add_comm]
        exact b i k (by omega)
    · exact fun h => ⟨fun i j e => h _ _ (by omega) (by omega),
        fun i j e => h _ _ (by omega) (by omega)⟩
  have full (s : ℕ) (u : A) : Full s u 0 0 0 0 ↔ Quadratic (s+3) u := by
    constructor
    · rintro ⟨a,b,c,d⟩ i j h e
      match i,j with
      | i+3,j => exact a i j (by omega)
      | 2,j+1 => exact b 0 j (by omega)
      | 1,j+2 => exact c 0 j (by omega)
      | 0,j+3 => exact d 0 j (by omega)
      | 0,0 | 0,1 | 0,2 | 1,0 | 1,1 | 2,0 => omega
    · intro h
      unfold Full EqJ X Y
      refine ⟨?_,?_,?_,?_⟩ <;> intro i j e <;> apply h <;> omega
  have six (s : ℕ) (u : A) : Six s u 0 0 0 0 0 0 ↔ Box (s+3) u := by
    rw [Six,pair,full]
    constructor
    · rintro ⟨h,g⟩ i j e l
      by_cases a : 3 ≤ i+j
      · exact g i j e a
      · exact h i j (by omega) l
    · exact fun h => ⟨fun i j e => h i j (by omega),fun i j e _ => h i j e (by omega)⟩
  have extn (n : ℕ) (u : A) (P : ℕ → ℕ → Prop)
      (h : ∀ i j, i+j ≤ n → P i j → u i j = 0) :
      ∃ v, EqJ n v u ∧ ∀ i j, P i j → v i j = 0 := by
    refine ⟨fun i j => if i+j ≤ n then u i j else 0,fun i j e => if_pos e,?_⟩
    intro i j p
    dsimp only
    split
    · exact h i j (by assumption) p
    · rfl
  have grad (s : ℕ) (c d : A) (z : ℝ) (h : EqJ s (curl c d) 0) :
      ∃ a : A, a 0 0 = z ∧ EqJ (s+1) (X a) c ∧ EqJ (s+1) (Y a) d := by
    refine ⟨fun i j => if i = 0 then if j = 0 then z else d 0 (j-1) else c (i-1) j,
      rfl,fun i j _ => by simp [X],?_⟩
    rintro (_|i) j e
    · simp [Y]
    · simpa [Y] using sub_eq_zero.mp (show c i (j+1) - d (i+1) j = 0 from h i j (by omega))
  have glue (s : ℕ) (a b : A) (h : EqJ s (cross a b) 0) : ∃ u, Pair (s+2) u a b := by
    refine ⟨fun i j => if 2 ≤ i then a (i-2) j else b i (j-2),
      fun i j _ => by simp [X],?_⟩
    intro i j e
    simp only [Y,show j+1+1-2 = j by omega]
    split
    · have r : a (i-2) (j+2) - b (i-2+2) j = 0 := h (i-2) j (by omega)
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ i),sub_eq_zero] at r
    · rfl
  have integrate (s : ℕ) (c d e f : A) (x y : ℝ)
      (h : EqJ s (curl c d) 0) (k : EqJ s (curl d e) 0) (l : EqJ s (curl e f) 0) :
      ∃ u a b, Pair (s+2) u a b ∧ Full (s+1) u c d e f ∧ a 0 0 = x ∧ b 0 0 = y := by
    obtain ⟨a,ax,ac,ad⟩ := grad s c d x h
    obtain ⟨b,byy,be,bf⟩ := grad s e f y l
    obtain ⟨u,ua,ub⟩ := glue s a b (by
      intro i j hij
      change a i (j+2) - b (i+2) j = 0
      have hi := hij
      have r : d i (j+1) - e (i+1) j = 0 := k i j hi
      exact (congrArg₂ (· - ·) (ad i (j+1) (by omega)) (be (i+1) j (by omega))).trans r
      )
    exact ⟨u,a,b,⟨ua,ub⟩,⟨fun i j h => (ua (i+1) j (by omega)).trans (ac i j h),
      fun i j h => (ua i (j+1) (by omega)).trans (ad i j h),
      fun i j h => (ub (i+1) j (by omega)).trans (be i j h),
      fun i j h => (ub i (j+1) (by omega)).trans (bf i j h)⟩,ax,byy⟩
  have compat (s : ℕ) (u c d e f : A) (h : Full (s+1) u c d e f) :
      EqJ s (curl c d) 0 ∧ EqJ s (curl d e) 0 ∧ EqJ s (curl e f) 0 := by
    obtain ⟨C,D,E,F⟩ := h
    exact ⟨fun i j r => sub_eq_zero.mpr ((C i (j+1) (by omega)).symm.trans (D (i+1) j (by omega))),
      fun i j r => sub_eq_zero.mpr ((D i (j+1) (by omega)).symm.trans (E (i+1) j (by omega))),
      fun i j r => sub_eq_zero.mpr ((E i (j+1) (by omega)).symm.trans (F (i+1) j (by omega)))⟩
  have onto (w : A) : ∃ a b, cross a b = w := by
    refine ⟨fun i j => w i (j-2),0,?_⟩
    funext i j
    simp [cross,X,Y]
  have proj (s : ℕ) (u : Jet (s+3)) (a b c d e f : A) :
      prolong s u = ![cutJ s a,cutJ s b,cutJ s c,cutJ s d,cutJ s e,cutJ s f] ↔
      Six s (readJ u) a b c d e f := by
    have cut (w z : A) : cutJ s w = cutJ s z ↔ EqJ s w z := by
      constructor
      · intro h i j r
        have := congrFun h ⟨⟨i+j,by omega⟩,⟨i,by change i < i+j+1; omega⟩⟩
        simpa [cutJ] using this
      · intro h
        funext p
        exact h _ _ (by have := p.2.isLt; have := p.1.isLt; omega)
    constructor
    · intro h
      exact ⟨⟨(cut _ _).mp (congrFun h 0),(cut _ _).mp (congrFun h 1)⟩,
        (cut _ _).mp (congrFun h 2),(cut _ _).mp (congrFun h 3),
        (cut _ _).mp (congrFun h 4),(cut _ _).mp (congrFun h 5)⟩
    · rintro ⟨⟨ha,hb⟩,hc,hd,he,hf⟩
      funext i
      fin_cases i
      · exact (cut _ _).mpr ha
      · exact (cut _ _).mpr hb
      · exact (cut _ _).mpr hc
      · exact (cut _ _).mpr hd
      · exact (cut _ _).mpr he
      · exact (cut _ _).mpr hf
  refine ⟨⟨pair,six,full,?_,?_,?_,?_⟩,⟨?_,onto,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,proj,?_⟩
  · refine ⟨fun i j => if i = 1 ∧ j = 1 then 1 else 0,(pair _ _).mpr ?_,rfl⟩
    intro i j _ h
    exact if_neg (by omega)
  · intro s u h
    obtain ⟨v,e,g⟩ := extn _ _ _ ((pair s u).mp h)
    exact ⟨v,e,fun t => (pair _ _).mpr fun i j _ => g i j⟩
  · intro s u h
    obtain ⟨v,e,g⟩ := extn _ _ _ ((six s u).mp h)
    exact ⟨v,e,fun t => (six _ _).mpr fun i j _ => g i j⟩
  · intro s u h
    obtain ⟨v,e,g⟩ := extn _ _ _ ((full s u).mp h)
    exact ⟨v,e,fun t => (full _ _).mpr fun i j _ => g i j⟩
  · intro s a b
    refine ⟨?_,glue s a b⟩
    rintro ⟨u,h,k⟩ i j e
    exact sub_eq_zero.mpr ((h i (j+2) (by omega)).symm.trans (k (i+2) j (by omega)))
  · refine ⟨fun _ _ => 1,0,?_⟩
    rintro ⟨u,h,k⟩
    exact one_ne_zero ((h 0 2 le_rfl).symm.trans (k 2 0 le_rfl))
  · intro s c d e f
    constructor
    · rintro ⟨u,h⟩
      exact compat s u c d e f h
    · rintro ⟨h,k,l⟩
      obtain ⟨u,_,_,_,g,_⟩ := integrate s c d e f 0 0 h k l
      exact ⟨u,g⟩
  · intro l m v
    have step (a b : A) : ∃ c, curl c b = a := by
      refine ⟨fun i j => a i (j-1) + b (i+1) (j-1),?_⟩
      funext i j
      simp [curl,X,Y]
    obtain ⟨e,he⟩ := step v 0
    obtain ⟨d,hd⟩ := step m e
    obtain ⟨c,hc⟩ := step l d
    exact ⟨c,d,e,0,hc,hd,he⟩
  · refine ⟨fun _ _ => 1,0,0,0,?_⟩
    rintro ⟨u,h,k,_⟩
    exact one_ne_zero ((h 0 1 le_rfl).symm.trans (k 1 0 le_rfl))
  · intro s a b c d e f
    constructor
    · rintro ⟨u,⟨ha,hb⟩,g⟩
      have l := compat s u c d e f g
      obtain ⟨hc,hd,he,hf⟩ := g
      exact ⟨fun i j h => sub_eq_zero.mpr ((hc i j (by omega)).symm.trans (ha (i+1) j (by omega))),
        fun i j h => sub_eq_zero.mpr ((hd i j (by omega)).symm.trans (ha i (j+1) (by omega))),
        fun i j h => sub_eq_zero.mpr ((he i j (by omega)).symm.trans (hb (i+1) j (by omega))),
        fun i j h => sub_eq_zero.mpr ((hf i j (by omega)).symm.trans (hb i (j+1) (by omega))),l⟩
    · rintro ⟨p,q,r,t,h,k,l⟩
      obtain ⟨u,w,z,⟨hw,hz⟩,g,h0,k0⟩ := integrate s c d e f (a 0 0) (b 0 0) h k l
      refine ⟨u,⟨?_,?_⟩,g⟩
      · rintro (_|i) (_|j) e'
        · exact (hw 0 0 (by omega)).trans h0
        · exact (g.2.1 0 j (by omega)).trans (sub_eq_zero.mp (q 0 j (by omega)))
        · exact (g.1 i 0 (by omega)).trans (sub_eq_zero.mp (p i 0 (by omega)))
        · exact (g.1 i (j+1) (by omega)).trans (sub_eq_zero.mp (p i (j+1) (by omega)))
      · rintro (_|i) (_|j) e'
        · exact (hz 0 0 (by omega)).trans k0
        · exact (g.2.2.2 0 j (by omega)).trans (sub_eq_zero.mp (t 0 j (by omega)))
        · exact (g.2.2.1 i 0 (by omega)).trans (sub_eq_zero.mp (r i 0 (by omega)))
        · exact (g.2.2.1 i (j+1) (by omega)).trans (sub_eq_zero.mp (r i (j+1) (by omega)))
  · intro s p q r t l m v
    constructor
    · rintro ⟨a,b,c,d,e,f,P,Q,R,T,L,_,V⟩
      constructor
      · intro i j h
        simp only [EqJ,curl,X,Y,Pi.sub_apply,Pi.zero_apply] at P Q L ⊢
        rw [← P i (j+1) (by omega),← Q (i+1) j (by omega),← L i j (by omega)]
        ring
      · intro i j h
        simp only [EqJ,curl,X,Y,Pi.sub_apply,Pi.zero_apply] at R T V ⊢
        rw [← R i (j+1) (by omega),← T (i+1) j (by omega),← V i j (by omega)]
        ring
    · rintro ⟨h,k⟩
      obtain ⟨a,b,g⟩ := onto (m - curl q r)
      let c := p+X a
      let d := q+Y a
      let e := r+X b
      let f := t+Y b
      let C : A := fun i j => if i+j ≤ s+1 then c i j else l i (j-1)+d (i+1) (j-1)
      let F : A := fun i j => if i+j ≤ s+1 then f i j else e (i-1) (j+1)-v (i-1) j
      refine ⟨a,b,C,d,e,F,?_,?_,?_,?_,?_,?_,?_⟩
      · intro i j hij; simp [C,c,hij]
      · intro i j _; simp [d]
      · intro i j _; simp [e]
      · intro i j hij; simp [F,f,hij]
      · intro i j hij
        change C i (j+1) - d (i+1) j = l i j
        by_cases hi : i+j ≤ s
        · have H := h i j hi
          rw [show C i (j+1) = c i (j+1) from if_pos (by omega)]
          simp only [c,d,curl,X,Y,Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at H ⊢
          linarith
        · simp [C,show ¬i+(j+1) ≤ s+1 by omega]
      · intro i j _
        have G := congrFun (congrFun g i) j
        simp only [d,e,curl,cross,X,Y,Pi.add_apply,Pi.sub_apply] at G ⊢
        linarith
      · intro i j hij
        change e i (j+1) - F (i+1) j = v i j
        by_cases hi : i+j ≤ s
        · have H := k i j hi
          rw [show F (i+1) j = f (i+1) j from if_pos (by omega)]
          simp only [e,f,curl,X,Y,Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at H ⊢
          linarith
        · simp [F,show ¬i+1+j ≤ s+1 by omega]
  · intro w z
    exact ⟨0,0,0,0,-w,-z,by funext i j; simp [curl,X,Y],by funext i j; simp [curl,X,Y]⟩
  · clear pair full extn grad glue integrate compat onto
    intro q e h
    have card (n : ℕ) : 2 * Fintype.card (Ix n) = (n+1)*(n+2) := by
      simp only [Ix,Fintype.card_sigma,Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Finset.sum_range_succ]
        nlinarith
    have bound (s : ℕ) :
        6*((s+q+1)*(s+q+2)) ≤ e*((s+1)*(s+2)) + (s+q+4)*(s+q+5) ∧
        e*((s+1)*(s+2)) + (s+q+4)*(s+q+5) ≤ 6*((s+q+1)*(s+q+2)) + 42 := by
      obtain ⟨L,hl,hs⟩ := h s
      let n := s+q
      let K := LinearMap.ker (prolong n)
      let R : K →ₗ[ℝ] Jet 5 :=
        { toFun := fun u => cutJ 5 (readJ u.val)
          map_add' := by
            intro u v
            funext p
            simp only [cutJ,readJ,Submodule.coe_add,Pi.add_apply]
            split <;> simp
          map_smul' := by
            intro c u
            funext p
            simp only [cutJ,readJ,Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply]
            split <;> simp }
      have inj : Function.Injective R := by
        apply (injective_iff_map_eq_zero R).2
        intro u hu
        have hp : prolong n u.val = 0 := u.property
        have B := (six n _).mp ((proj n u.val 0 0 0 0 0 0).mp (by
          rw [hp]
          funext i p
          fin_cases i <;> rfl))
        apply Subtype.ext
        funext p
        let i := p.2.val
        let j := p.1.val-i
        have hi : i ≤ p.1.val := Nat.le_of_lt_succ p.2.isLt
        have ij : i+j = p.1.val := Nat.add_sub_of_le hi
        have hn : i+j ≤ n+3 := by rw [ij]; exact Nat.le_of_lt_succ p.1.isLt
        have hz : readJ u.val i j = 0 := by
          by_cases b : 2 ≤ i ∨ 2 ≤ j
          · exact B i j hn b
          · have hh := congrFun hu ⟨⟨i+j,by omega⟩,⟨i,by change i < i+j+1; omega⟩⟩
            simpa [R,cutJ] using hh
        rw [readJ,dif_pos hn] at hz
        have eq : (⟨⟨i+j,by omega⟩,⟨i,by change i < i+j+1; omega⟩⟩ : Ix (n+3)) = p := by
          apply Sigma.ext (Fin.ext ij)
          have aux (a b : ℕ) (x : Fin a) (y : Fin b) (h : a = b) (e : x.val = y.val) :
              HEq x y := by
            subst b
            exact heq_of_eq (Fin.ext e)
          exact aux _ _ _ _ (congrArg Nat.succ ij) rfl
        rw [eq] at hz
        exact hz
      have hk := LinearMap.finrank_le_finrank_of_injective inj
      have l := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hs,finrank_top,← hl] at l
      have p := (prolong (s+q)).finrank_range_add_finrank_ker
      unfold K n at hk
      simp only [Jet,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at l p hk
      have C := card (s+q+3)
      have D := card (s+q)
      have E := congrArg (e * ·) (card s)
      have F := card 5
      constructor <;> linarith
    obtain ⟨a,b⟩ := bound 0
    obtain ⟨c,d⟩ := bound 100
    obtain ⟨f,g⟩ := bound 200
    have he : e = 5 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hn|hn
      · have : e ≤ 4 := by omega
        nlinarith
      · have : 6 ≤ e := by omega
        nlinarith
    subst e
    by_cases hq : q = 0
    · subst q; norm_num at *
    · have : 1 ≤ q := by omega
      nlinarith
