import OMAStatements.S_mo_288054
import Mathlib

/-!
For the differential graded operations only arities up to three contribute.
Bound the sum of input degrees by induction after excluding zero arguments.
In the last example every nested product vanishes in its first coordinate
factor, while constant lists of the first generator give unbounded arities.
-/

open OMA.S_mo_288054 in
theorem OMA.solution : type_of% @OMA.S_mo_288054.main := by
  have outer (A : AbGroup) (m : List A.carrier → A.carrier) (xs : List A.carrier)
      (h : ∀ r s : Nat, r+s+1 ≤ xs.length →
        m (xs.take r ++ [m ((xs.drop r).take (s+1))] ++ xs.drop (r+(s+1))) = A.zero) :
      stasheffSum A m xs = A.zero := by
    have neg : A.neg A.zero = A.zero := by
      simpa only [A.add_zero] using A.neg_add_cancel A.zero
    have inner (r k : Nat) (hk : k ≤ xs.length-r) :
        stasheffInner A m xs r k = A.zero := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [stasheffInner, ih (by omega), h r k (by omega), A.zero_add]
        simp [signMul, neg]
    unfold stasheffSum
    generalize xs.length = n
    induction n with
    | zero => rfl
    | succ n ih => rw [stasheffOuter, ih, inner _ _ le_rfl, A.add_zero]
  have bounds (G : GradedAb) (a b : Int) (hb : IsBoundedIn G a b)
      (ds : List Int) (xs : List G.A.carrier) (hd : HasDegrees G ds xs)
      (hz : G.A.zero ∉ xs) :
      (xs.length : Int)*a ≤ listSum ds ∧ listSum ds ≤ (xs.length : Int)*b := by
    induction ds generalizing xs with
    | nil => cases xs <;> simp_all [HasDegrees, listSum]
    | cons d ds ih =>
      cases xs with
      | nil => exact False.elim hd
      | cons x xs =>
        rw [HasDegrees] at hd
        simp only [List.mem_cons, not_or] at hz
        have h := ih xs hd.2 hz.2
        have ht : ¬ (d < a ∨ b < d) := fun e => hz.1 (hb d x e hd.1).symm
        rw [listSum, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
        omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    have big (xs : List D.G.A.carrier) (h : 2 < xs.length) : dgOp D xs = D.G.A.zero := by
      match xs with
      | [] | [_] | [_,_] => simp at h
      | _::_::_::_ => rfl
    have zero (xs : List D.G.A.carrier) (h : D.G.A.zero ∈ xs) : dgOp D xs = D.G.A.zero := by
      match xs with
      | [] => simp at h
      | [x] => simp at h; subst x; exact D.d_zero
      | [x,y] =>
        simp at h
        rcases h with rfl | rfl
        · exact D.mul_zero_left _
        · exact D.mul_zero_right _
      | _::_::_::_ => rfl
    have deg (ds : List Int) (xs : List D.G.A.carrier) (hd : HasDegrees D.G ds xs) :
        D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs) := by
      match xs with
      | [] => exact D.G.zero_inDeg _
      | [x] =>
        match ds with
        | [] => exact False.elim hd
        | k::ks =>
          cases ks with
          | nil =>
            rw [HasDegrees] at hd
            convert D.d_deg k x hd.1 using 1
            simp [listSum]
            omega
            rfl
          | cons => simp [HasDegrees] at hd
      | [x,y] =>
        match ds with
        | k::l::[] =>
          simp only [HasDegrees] at hd
          simp [listSum, dgOp]
          exact D.mul_deg k l x y hd.1 hd.2.1
        | [] | [_] | _::_::_::_ => simp [HasDegrees] at hd
      | _::_::_::_ => exact D.G.zero_inDeg _
    have st (xs : List D.G.A.carrier) (_ : 1 ≤ xs.length) :
        stasheffSum D.G.A (dgOp D) xs = D.G.A.zero := by
      by_cases hl : 3 < xs.length
      · apply outer
        intro r s hs
        by_cases h : 2 < s+1
        · apply zero
          rw [big ((xs.drop r).take (s+1)) (by simp; omega)]
          simp
        · apply big
          simp
          omega
      match xs with
      | [] => rfl
      | [x] => exact (D.G.A.zero_add _).trans ((D.G.A.zero_add _).trans (D.d_sq x))
      | [x,y] =>
        simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.leibniz,
          D.G.A.zero_add, ← D.G.A.add_assoc, D.G.A.neg_add_cancel, D.G.A.add_comm (D.mul x (D.d y))]
      | [x,y,z] =>
        simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.mul_assoc, D.d_zero,
          D.G.A.zero_add, D.G.A.add_zero, D.G.A.neg_add_cancel]
      | _::_::_::_::_ => simp at hl
    refine ⟨deg, st, ?_⟩
    intro a b hb
    let B : AInfAlg D.G := ⟨dgOp D, zero, deg, st⟩
    have cut : IsAFinCutoff B 2 := fun _ xs _ h => big xs h
    exact ⟨B, rfl, cut, ⟨a,b,hb⟩, 2, cut⟩
  · intro G B a b ha hb
    have cut (ds : List Int) (xs : List G.A.carrier) (hd : HasDegrees G ds xs)
        (h : b < (xs.length : Int)*(a-1)+2) : B.m xs = G.A.zero := by
      by_cases hz : G.A.zero ∈ xs
      · exact B.m_zero_arg xs hz
      have ht := bounds G a b hb ds xs hd hz
      rw [mul_sub, mul_one] at h
      exact hb _ _ (by omega) (B.m_deg ds xs hd)
    refine ⟨cut, ⟨a,b,hb⟩, b.toNat, ?_⟩
    intro ds xs hd h
    apply cut ds xs hd
    have e := mul_le_mul_of_nonneg_left (show (1:Int) ≤ a-1 by omega)
      (show (0:Int) ≤ xs.length by positivity)
    rw [mul_one] at e
    omega
  · intro G B a b hb hbd
    have cut (ds : List Int) (xs : List G.A.carrier) (hd : HasDegrees G ds xs)
        (h : 2 - (xs.length : Int)*(1-b) < a) : B.m xs = G.A.zero := by
      by_cases hz : G.A.zero ∈ xs
      · exact B.m_zero_arg xs hz
      have ht := bounds G a b hbd ds xs hd hz
      rw [mul_sub, mul_one] at h
      exact hbd _ _ (by omega) (B.m_deg ds xs hd)
    refine ⟨cut, ⟨a,b,hbd⟩, (2-a).toNat, ?_⟩
    intro ds xs hd h
    apply cut ds xs hd
    have e := mul_le_mul_of_nonneg_left (show (1:Int) ≤ 1-b by omega)
      (show (0:Int) ≤ xs.length by positivity)
    rw [mul_one] at e
    omega
  · have kill (xs : List (Int × Int)) (x : Int × Int) (hx : x ∈ xs) (hz : x.1 = 0) :
        infMasseyOp xs = (0,0) := by
      have h : prodFst xs = 0 := by
        induction xs with
        | nil => simp at hx
        | cons y ys ih =>
          rcases List.mem_cons.mp hx with rfl | hm
          · rw [prodFst, hz, zero_mul]
          · rw [prodFst, ih hm, mul_zero]
      simp [infMasseyOp, h]
    have deg (ds : List Int) (xs : List (Int × Int)) (hd : HasDegrees deg12Graded ds xs) :
        deg12Graded.inDeg (listSum ds + 2 - (xs.length : Int)) (infMasseyOp xs) := by
      by_cases hz : ∃ x ∈ xs, x.1 = 0
      · obtain ⟨x,hx,h⟩ := hz
        rw [kill xs x hx h]
        exact deg12Graded.zero_inDeg _
      have h : listSum ds = (xs.length : Int) := by
        induction ds generalizing xs with
        | nil => cases xs <;> simp_all [HasDegrees, listSum]
        | cons d ds ih =>
          cases xs with
          | nil => exact False.elim hd
          | cons x xs =>
            change deg12Graded.inDeg d x ∧ HasDegrees deg12Graded ds xs at hd
            have he := ih xs hd.2 (fun ⟨y,hy,hy'⟩ => hz ⟨y,List.mem_cons_of_mem _ hy,hy'⟩)
            have hn : x.1 ≠ 0 := fun h => hz ⟨x,by simp,h⟩
            have hh := hd.1
            simp [deg12Graded, hn] at hh
            rw [listSum, List.length_cons, Nat.cast_add, Nat.cast_one]
            omega
      exact Or.inr (Or.inl ⟨by omega, by unfold infMasseyOp; split <;> rfl⟩)
    let B : AInfAlg deg12Graded := {
      m := infMasseyOp
      m_zero_arg := fun xs hx => kill xs (0,0) hx rfl
      m_deg := deg
      stasheff := by
        intro xs _
        apply outer
        intro r s _
        apply kill _ (infMasseyOp ((xs.drop r).take (s+1)))
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
        unfold infMasseyOp; split <;> rfl }
    refine ⟨B, rfl, fun _ => rfl, ?_, ?_⟩
    · intro d x h hx
      rcases hx with ⟨hd,_⟩ | ⟨hd,_⟩ | ⟨h₁,h₂⟩
      · omega
      · omega
      · exact Prod.ext h₁ h₂
    · rintro ⟨_,N,hN⟩
      have rep (n : Nat) : HasDegrees deg12Graded (List.replicate n 1)
          (List.replicate n (1,0)) ∧ prodFst (List.replicate n (1,0)) = 1 := by
        induction n with
        | zero => exact ⟨trivial,rfl⟩
        | succ n ih =>
          rw [List.replicate_succ, List.replicate_succ, prodFst, ih.2]
          exact ⟨⟨Or.inl ⟨rfl,rfl⟩, ih.1⟩, rfl⟩
      have hl : N < (List.replicate (N+2) ((1,0) : Int × Int)).length := by simp
      have he := hN _ _ (rep (N+2)).1 hl
      change infMasseyOp (List.replicate (N+2) (1,0)) = (0,0) at he
      rw [infMasseyOp, if_neg (by simp), (rep (N+2)).2] at he
      contradiction
