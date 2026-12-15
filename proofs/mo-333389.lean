import OMAStatements.S_mo_333389
import Mathlib

/-!
The leading term of a product is isolated in the convolution. Thus units are constant.
-/

open OMA.S_mo_333389 in
theorem OMA.solution : type_of% @OMA.S_mo_333389.main := by
  have singleTerm (D : IntDomain) (f : Nat → D.carrier) (n i : Nat)
      (hi : i < n) (h : ∀ j, j < n → j ≠ i → f j = D.zero) :
      finSum D f n = f i := by
    have emptySum (k : Nat) (hk : ∀ j, j < k → f j = D.zero) :
        finSum D f k = D.zero := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [finSum, ih (fun j hj => hk j (by omega)), hk k (by omega), D.zero_add]
    induction n with
    | zero => omega
    | succ n ih =>
      rw [finSum]
      by_cases e : n = i
      · subst i
        rw [emptySum n (fun j hj => h j (by omega) (by omega)), D.zero_add]
      · rw [ih (by omega) (fun j hj => h j (by omega)), h n (by omega) e, D.add_zero]
  have constant (D : IntDomain) (u : Poly D) (hu : IsPolyUnit D u) :
      u.coeff 0 ≠ D.zero ∧ ∀ i, 0 < i → u.coeff i = D.zero := by
    classical
    obtain ⟨v,h⟩ := hu
    have e : D.mul (u.coeff 0) (v.coeff 0) = D.one := by
      have a := h 0
      change D.add D.zero (D.mul (u.coeff 0) (v.coeff 0)) = D.one at a
      rwa [D.zero_add] at a
    have nz : u.coeff 0 ≠ D.zero := fun a => D.one_ne_zero (e.symm.trans
      ((congrArg (fun x => D.mul x (v.coeff 0)) a).trans (D.zero_mul _)))
    have last (p : Poly D) (hp : p.coeff 0 ≠ D.zero) :
        ∃ k, p.coeff k ≠ D.zero ∧ ∀ j, k < j → p.coeff j = D.zero := by
      let s := (Finset.range (p.bound + 1)).filter (fun i => p.coeff i ≠ D.zero)
      have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩⟩
      refine ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2, ?_⟩
      intro j hj
      by_contra hn
      have hb : j ≤ p.bound := le_of_not_gt (fun a => hn (p.coeff_gt j a))
      exact (not_le.mpr hj) (s.le_max' j (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hn⟩))
    obtain ⟨i,hi,ai⟩ := last u nz
    obtain ⟨j,hj,aj⟩ := last v (by
      intro a
      rw [a,D.mul_zero] at e
      exact D.one_ne_zero e.symm)
    refine ⟨nz, ?_⟩
    intro k hk
    by_cases b : i < k
    · exact ai k b
    have a := h (i+j)
    rw [(polyConst D D.one).coeff_gt _ (show 0 < i+j by omega)] at a
    change finSum D (fun l => D.mul (u.coeff l) (v.coeff (i+j-l))) (i+j+1) = D.zero at a
    rw [singleTerm D _ _ i (by omega) (by
      intro l _ hl
      rcases lt_or_gt_of_ne hl with hlt | hgt
      · rw [aj _ (by omega), D.mul_zero]
      · rw [ai _ hgt, D.zero_mul]), Nat.add_sub_cancel_left] at a
    exact False.elim ((D.mul_eq_zero _ _ a).elim hi hj)
  have cm (D : IntDomain) (x : D.carrier) (v : Poly D) (k : Nat) :
      (polyMul D (polyConst D x) v).coeff k = D.mul x (v.coeff k) := by
    refine singleTerm D (fun i => D.mul ((polyConst D x).coeff i) (v.coeff (k-i))) (k+1) 0 (by omega) ?_
    intro l _ hl
    rw [(polyConst D x).coeff_gt l (show 0 < l by omega), D.zero_mul]
  refine ⟨?_,?_,constant,?_,?_⟩
  · intro G H Q X P f
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨g,h⟩
      exact ⟨fun x => ⟨g x,h x⟩⟩
    · rintro ⟨g⟩
      exact ⟨fun x => (g x).1,fun x => (g x).2⟩
    · intro a b ha hb x
      obtain ⟨t,e⟩ := (P.pi_eq_iff _ _).mp ((ha x).trans (hb x).symm)
      refine ⟨t,e,?_⟩
      intro s d
      apply P.incl_inj
      have z := congrArg (G.mul (G.inv (a x))) (d.trans e.symm)
      rwa [← G.mul_assoc,← G.mul_assoc,G.inv_mul_cancel,G.one_mul,G.one_mul] at z
  · intro A B C E a c b
    obtain ⟨x,rfl⟩ := E.exact b (c _)
    rw [a x,E.iota_pt]
  · intro D n inv root u hu
    obtain ⟨h0,h⟩ := constant D u hu
    have get : ∃ r, r ≠ D.zero ∧ domPow D r n = u.coeff 0 := by
      obtain ⟨r,e⟩ := root _ h0
      cases n with
      | zero => exact ⟨D.one,D.one_ne_zero,e⟩
      | succ n =>
        refine ⟨r,?_,e⟩
        intro z
        rw [domPow,z,D.zero_mul] at e
        exact h0 e.symm
    obtain ⟨r,nz,e⟩ := get
    have pow (m k : Nat) : (polyPow D (polyConst D r) m).coeff k =
        (polyConst D (domPow D r m)).coeff k := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [polyPow,cm,ih]
        cases k with
        | zero => rfl
        | succ k => exact D.mul_zero _
    refine ⟨polyConst D r,?_,?_⟩
    · obtain ⟨s,hs⟩ := inv r nz
      refine ⟨polyConst D s,?_⟩
      intro k
      rw [cm]
      cases k with
      | zero => exact hs
      | succ k => exact D.mul_zero _
    · intro k
      rw [pow,e]
      cases k with
      | zero => rfl
      | succ k => exact (h _ (by omega)).symm
  · rintro L d t ht n hn ⟨v,h⟩
    have a (k : Nat) : d.deg (grpPow L v k) = (k : ℤ) * d.deg v := by
      induction k with
      | zero => simp [grpPow,d.deg_one]
      | succ k ih => rw [grpPow,d.deg_mul,ih,Nat.cast_succ]; ring
    have b := a n
    rw [h,ht] at b
    rcases le_or_gt (d.deg v) 0 with c | c
    · nlinarith
    · have h1 : 1 ≤ d.deg v := by omega
      nlinarith