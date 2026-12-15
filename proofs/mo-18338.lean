import OMAStatements.S_mo_18338
import Mathlib

/-!
Reindex the double sum by left translation and use the cosets of
the multiples of the modulus for the integer partition. For the
tropical order, lift monotonicity of both operations through the list.
-/

open OMA.S_mo_18338 in
theorem OMA.solution : type_of% @OMA.S_mo_18338.main := by
  classical
  let grp (G : Grp) : Group G.Carrier :=
    { one := G.one, mul := G.mul, inv := G.inv, mul_assoc := G.mul_assoc,
      one_mul := G.one_mul, mul_one := G.mul_one, inv_mul_cancel := G.inv_mul }
  have partition (G : Grp) (S : OMA.S_mo_18338.Semiring) (μ : LeftInvMeasure G S)
      (n : ℕ) (ht : ∀ s, OMA.S_mo_18338.nsmul S n s = S.str.zero)
      (A B : G.Carrier → Prop) (g : Fin n → G.Carrier)
      (hd : ∀ i j, i ≠ j → ∀ x, ¬ (B (G.mul (G.inv (g i)) x) ∧ B (G.mul (G.inv (g j)) x)))
      (ha : ∀ x, A x ↔ ∃ i, B (G.mul (G.inv (g i)) x)) : μ.meas A = S.str.zero := by
    let P (i : Fin n) (x : G.Carrier) := B (G.mul (G.inv (g i)) x)
    have aux (s : Finset (Fin n)) :
        μ.meas (fun x => ∃ i ∈ s, P i x) = OMA.S_mo_18338.nsmul S s.card (μ.meas B) := by
      induction s using Finset.induction_on with
      | empty => simp [μ.meas_empty, OMA.S_mo_18338.nsmul]
      | @insert i s hi ih =>
        have e : (fun x => ∃ j ∈ insert i s, P j x) =
            (fun x => (∃ j ∈ s, P j x) ∨ P i x) := by
          funext x
          simp [or_comm]
        rw [e,μ.meas_union_disj,ih,Finset.card_insert_of_notMem hi,OMA.S_mo_18338.nsmul]
        · unfold P
          rw [μ.meas_left_inv]
        · rintro x ⟨⟨j,hj,h⟩,h'⟩
          exact hd j i (by rintro rfl; contradiction) x ⟨h,h'⟩
    have eq : A = fun x => ∃ i ∈ (Finset.univ : Finset (Fin n)), P i x := by
      funext x
      simp [ha,P]
    rw [eq,aux,Finset.card_univ,Fintype.card_fin,ht]
  refine ⟨?_,⟨partition,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro G S
    let _ : Group G.Carrier := grp G.toGrp
    let _ : Fintype G.Carrier := ⟨⟨G.elems,G.nodup_elems⟩,G.mem_elems⟩
    let _ : _root_.Semiring S.Carrier :=
      { zero := S.str.zero, one := S.str.one, add := S.str.add, mul := S.str.mul,
        add_assoc := S.str.add_assoc, add_comm := S.str.add_comm,
        zero_add := S.str.zero_add, add_zero := fun a =>
          (S.str.add_comm a _).trans (S.str.zero_add a),
        mul_assoc := S.str.mul_assoc, one_mul := S.str.one_mul, mul_one := S.str.mul_one,
        zero_mul := S.str.zero_mul, mul_zero := S.str.mul_zero,
        left_distrib := S.str.left_distrib, right_distrib := S.str.right_distrib,
        nsmul := OMA.S_mo_18338.nsmul S,
        nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl }
    have sums (l : List S.Carrier) : listSum S l = l.sum := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [listSum,ih,List.sum_cons]; rfl
    have conv (f h : G.Carrier → S.Carrier) (x : G.Carrier) :
        finConv G S f h x = ∑ y : G.Carrier, f y * h (y⁻¹*x) := by
      unfold finConv
      rw [sums]
      rfl
    have delta (x : G.Carrier) : finDelta G S x = if x = 1 then 1 else 0 := by
      unfold finDelta
      cases h : G.decEq x G.one with
      | isTrue e => exact (if_pos (show x = 1 from e)).symm
      | isFalse e => exact (if_neg (show x ≠ 1 from e)).symm
    refine ⟨{ zero := 0, add := (· + ·), one := finDelta G S, mul := finConv G S,
              add_assoc := add_assoc, add_comm := add_comm, zero_add := zero_add,
              mul_assoc := ?_, one_mul := ?_, mul_one := ?_, zero_mul := ?_,
              mul_zero := ?_, left_distrib := ?_, right_distrib := ?_ },
            rfl,rfl,rfl,rfl⟩
    · intro a b c
      funext x
      simp only [conv, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      symm
      apply Fintype.sum_equiv (Equiv.mulLeft y)
      intro z
      simp [← mul_assoc]
    · intro f
      funext x
      simp [conv,delta]
    · intro f
      funext x
      simp [conv,delta,inv_mul_eq_one]
    · intro f
      funext x
      simp [conv]
    · intro f
      funext x
      simp [conv]
    · intro a b c
      funext x
      simp [conv,mul_add,Finset.sum_add_distrib]
    · intro a b c
      funext x
      simp [conv,add_mul,Finset.sum_add_distrib]
  · intro n μ
    let B : ℤ → Prop := fun x => x % ((n : ℤ)+1) = 0
    refine partition _ _ μ (n+1) ?_ _ B (fun i => (i.val : ℤ)) ?_ ?_
    · intro s
      have aux (m : ℕ) :
          (OMA.S_mo_18338.nsmul (zmodSemiring n) m s : Fin (n+1)).val =
            (m * (s : Fin (n+1)).val) % (n+1) := by
        induction m with
        | zero => simp [OMA.S_mo_18338.nsmul,zmodSemiring,zmodSemiringOn]
        | succ m ih =>
          rw [OMA.S_mo_18338.nsmul]
          change ((OMA.S_mo_18338.nsmul (zmodSemiring n) m s : Fin (n+1)).val +
            (s : Fin (n+1)).val) % (n+1) = _
          rw [ih,Nat.mod_add_mod,Nat.succ_mul]
      apply Fin.ext
      exact (aux (n+1)).trans (Nat.mul_mod_right _ _)
    · intro i j ne x
      change ℤ at x
      change ¬ ((-(i.val : ℤ) + (x : ℤ)) % ((n : ℤ)+1) = 0 ∧
        (-(j.val : ℤ) + (x : ℤ)) % ((n : ℤ)+1) = 0)
      rintro ⟨hi,hj⟩
      have aux (i : Fin (n+1)) (h : (-(i.val : ℤ) + (x : ℤ)) % ((n : ℤ)+1) = 0) :
          (x : ℤ) % ((n : ℤ)+1) = i.val := by
        have e := Int.add_emod (-(i.val : ℤ)+(x : ℤ)) i.val ((n : ℤ)+1)
        rw [h,zero_add,Int.emod_emod,show -(i.val : ℤ)+(x : ℤ)+i.val = (x : ℤ) by ring] at e
        exact e.trans (Int.emod_eq_of_lt (by omega) (by omega))
      exact ne (Fin.ext (by have := aux i hi; have := aux j hj; omega))
    · intro x
      change ℤ at x
      refine ⟨fun _ => ?_,fun _ => trivial⟩
      let r := (x : ℤ) % ((n : ℤ)+1)
      have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have lt : r < (n : ℤ)+1 := Int.emod_lt_of_pos _ (by omega)
      refine ⟨⟨r.toNat,by omega⟩,?_⟩
      change (-(r.toNat : ℤ)+(x : ℤ)) % ((n : ℤ)+1) = 0
      rw [Int.toNat_of_nonneg hr,neg_add_eq_sub,Int.sub_emod,Int.emod_eq_of_lt hr lt]
      simp [r]
  · rintro G S a b ne ⟨μ,h⟩
    have e := μ.meas_union_disj (· = a) (· = b) (by grind)
    rw [h (fun x => x = a ∨ x = b) ⟨a,Or.inl rfl⟩,
        h (· = a) ⟨a,rfl⟩, h (· = b) ⟨b,rfl⟩] at e
    refine ⟨e.symm,fun s => ?_⟩
    have d := S.str.left_distrib s S.str.one S.str.one
    rw [← e,S.str.mul_one] at d
    exact d.symm
  · intro G S h
    let μ (l : List G.Carrier) := if l = [] then S.str.zero else S.str.one
    have az (s) := (S.str.add_comm s _).trans (S.str.zero_add s)
    refine ⟨μ,by simp [μ],fun x l => by simp [μ],?_,?_⟩
    · intro A B
      cases A <;> cases B <;> simp [μ,S.str.zero_add,az,h]
    · intro g A
      simp [μ]
  · intro G X Y Z
    let _ : Group G.Carrier := grp G
    have eq (A B : G.Carrier → Prop) : boolConv G A B = minkowskiProd G A B := by
      funext z
      apply propext
      constructor
      · rintro ⟨a,ha,hb⟩
        exact ⟨a,a⁻¹*z,ha,hb,mul_inv_cancel_left a z⟩
      · rintro ⟨a,b,ha,hb,rfl⟩
        refine ⟨a,ha,?_⟩
        change B (a⁻¹*(a*b))
        rw [inv_mul_cancel_left]; exact hb
    refine ⟨fun z => by rw [eq],?_,?_,?_,?_,?_⟩
    · intro z
      simp only [eq,minkowskiProd]
      constructor
      · rintro ⟨_,c,⟨a,b,ha,hb,rfl⟩,hc,rfl⟩
        exact ⟨a,b*c,ha,⟨b,c,hb,hc,rfl⟩, (mul_assoc a b c).symm⟩
      · rintro ⟨a,_,ha,⟨b,c,hb,hc,rfl⟩,rfl⟩
        exact ⟨a*b,c,⟨a,b,ha,hb,rfl⟩,hc,mul_assoc a b c⟩
    · intro z
      simp [eq,minkowskiProd,G.one_mul]
    · intro z
      simp [eq,minkowskiProd,G.mul_one]
    · simp [boolConv]
    · intro I F z
      unfold boolConv
      exact ⟨fun ⟨a,h,i,e⟩ => ⟨i,a,h,e⟩,fun ⟨i,a,h,e⟩ => ⟨a,h,i,e⟩⟩
  · let T : SemiringOn (Option ℤ) :=
      { zero := none, one := some 0, add := tropAdd, mul := tropMul,
        add_assoc := by intros a b c; cases a <;> cases b <;> cases c <;> simp [tropAdd,max_assoc]
        add_comm := by intros a b; cases a <;> cases b <;> simp [tropAdd,max_comm]
        zero_add := by intro a; rfl
        mul_assoc := by intros a b c; cases a <;> cases b <;> cases c <;> simp [tropMul,add_assoc]
        one_mul := by intro a; cases a <;> simp [tropMul]
        mul_one := by intro a; cases a <;> simp [tropMul]
        zero_mul := by intro a; rfl
        mul_zero := by intro a; cases a <;> rfl
        left_distrib := by
          intro a b c
          cases a <;> cases b <;> cases c <;> simp [tropAdd,tropMul]
        right_distrib := by
          intro a b c
          cases a <;> cases b <;> cases c <;> simp [tropAdd,tropMul] }
    refine ⟨T,rfl,rfl,rfl,rfl,rfl,?_⟩
    have mono (op : Option ℤ → Option ℤ → Option ℤ) (hop : op = tropAdd ∨ op = tropMul)
        (a b c d : Option ℤ) (h : tropLe a b) (k : tropLe c d) :
        tropLe (op a c) (op b d) := by
      rcases hop with rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases d <;>
        simp [tropLe,tropAdd,tropMul] at h k ⊢ <;> omega
    intro G a b c d h k x
    unfold finConv
    induction G.elems with
    | nil => trivial
    | cons y l ih =>
      rw [List.map_cons,List.map_cons,listSum,listSum]
      exact mono tropAdd (Or.inl rfl) _ _ _ _ (mono tropMul (Or.inr rfl) _ _ _ _ (h y) (k _)) ih
