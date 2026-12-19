import OMAStatements.S_mo_99687
import Mathlib

/-!
For a fixed g-DGA we build the Mathlib `Ring` structure from its fields, turn `d`, `iota` and
the Lie derivative into additive maps, and prove that `lie` is a derivation. Everything else is
computation: `d_G ∘ d_G = -lie` on coefficients, `Phi` is a cochain map, and with a connection
`θ` (whose curvature `F = dθ` is even, hence central) the retraction and the homotopy identities
reduce, after rewriting `sumNat` as `Finset.sum`, to telescoping sums. The witness for (4) is `ℤ`
with `d = iota = 0`.
-/

open OMA.S_mo_99687 in
theorem OMA.solution : type_of% @OMA.S_mo_99687.main := by
  have H : ∀ A : GDGA,
      ((∀ w : A.Carrier, IsInv A w → IsInv A (A.d w)) ∧
        (∀ w : A.Carrier, IsBasic A w → IsBasic A (A.d w)) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → IsInvPoly A (cartanDiff A p)) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p →
          ∀ k : Nat, (cartanDiff A (cartanDiff A p)).coeff k = A.zero)) ∧
      (∀ w : A.Carrier, IsBasic A w →
        IsInvPoly A (cartanIncl A w) ∧
        ∀ k : Nat, (cartanDiff A (cartanIncl A w)).coeff k = (cartanIncl A (A.d w)).coeff k) ∧
      (∀ θ : A.Carrier, IsConnection A θ →
        IsBasic A (A.d θ) ∧
        A.d (A.d θ) = A.zero ∧
        (∀ w : A.Carrier, IsInv A w → IsBasic A (horiz A θ w)) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → IsBasic A (cartanRetract A θ p)) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p →
          A.d (cartanRetract A θ p) = cartanRetract A θ (cartanDiff A p)) ∧
        (∀ w : A.Carrier, IsBasic A w → cartanRetract A θ (cartanIncl A w) = w) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → IsInvPoly A (cartanHomotopy A θ p)) ∧
        (∀ p : OMA.S_mo_99687.Poly A, IsInvPoly A p → ∀ m : Nat,
          A.add ((cartanDiff A (cartanHomotopy A θ p)).coeff m)
                ((cartanHomotopy A θ (cartanDiff A p)).coeff m) =
          gsub A ((cartanIncl A (cartanRetract A θ p)).coeff m) (p.coeff m))) ∧
      ((∀ a : A.Carrier, A.iota a = A.zero) →
        (∀ a : A.Carrier, A.d a ≠ A.one) →
        (¬ ∃ θ : A.Carrier, IsConnection A θ) ∧
        IsInvPoly A (uPoly A) ∧
        IsCartanCocycle A (uPoly A) ∧
        ∀ (w : A.Carrier) (q : OMA.S_mo_99687.Poly A),
          IsBasic A w → IsInvPoly A q →
          ¬ (∀ m : Nat, (uPoly A).coeff m =
              A.add ((cartanIncl A w).coeff m) ((cartanDiff A q).coeff m))) := by
    intro A
    -- the ring structure
    have hadd0 : ∀ a, A.add a A.zero = a := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
    have hnegadd : ∀ a, A.add (A.neg a) a = A.zero :=
      fun a => (A.add_comm (A.neg a) a).trans (A.add_neg a)
    have hcancel : ∀ a b c, A.add a b = A.add a c → b = c := by
      intro a b c h
      have h2 := congrArg (A.add (A.neg a)) h
      rwa [← A.add_assoc, ← A.add_assoc, hnegadd, A.zero_add, A.zero_add] at h2
    have hmul0 : ∀ a, A.mul a A.zero = A.zero := by
      intro a
      apply hcancel (A.mul a A.zero)
      rw [← A.left_distrib, A.zero_add, hadd0]
    have hmul0' : ∀ a, A.mul A.zero a = A.zero := by
      intro a
      apply hcancel (A.mul A.zero a)
      rw [← A.right_distrib, A.zero_add, hadd0]
    let _ : Ring A.Carrier :=
      { add := A.add, zero := A.zero, neg := A.neg, mul := A.mul, one := A.one,
        add_assoc := A.add_assoc, zero_add := A.zero_add, add_zero := hadd0,
        add_comm := A.add_comm, neg_add_cancel := hnegadd, mul_assoc := A.mul_assoc,
        one_mul := A.one_mul, mul_one := A.mul_one, left_distrib := A.left_distrib,
        right_distrib := A.right_distrib, zero_mul := hmul0', mul_zero := hmul0,
        nsmul := fun n a => Nat.rec A.zero (fun _ r => A.add r a) n,
        zsmul := fun z a => Int.rec (fun n => Nat.rec A.zero (fun _ r => A.add r a) n)
          (fun n => A.neg (Nat.rec A.zero (fun _ r => A.add r a) (n + 1))) z,
        npow := fun n a => Nat.rec A.one (fun _ r => A.mul r a) n }
    -- basic facts in Mathlib notation
    have dadd : ∀ a b, A.d (a + b) = A.d a + A.d b := A.d_add
    have iadd : ∀ a b, A.iota (a + b) = A.iota a + A.iota b := A.iota_add
    let dH : A.Carrier →+ A.Carrier := AddMonoidHom.mk' A.d dadd
    let iH : A.Carrier →+ A.Carrier := AddMonoidHom.mk' A.iota iadd
    have d0 : A.d 0 = 0 := map_zero dH
    have i0 : A.iota 0 = 0 := map_zero iH
    have dneg : ∀ a, A.d (-a) = -A.d a := fun a => map_neg dH a
    have ineg : ∀ a, A.iota (-a) = -A.iota a := fun a => map_neg iH a
    have dsub : ∀ a b, A.d (a - b) = A.d a - A.d b := fun a b => map_sub dH a b
    have isub : ∀ a b, A.iota (a - b) = A.iota a - A.iota b := fun a b => map_sub iH a b
    have dsum : ∀ (n : ℕ) (f : ℕ → A.Carrier),
        A.d (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, A.d (f k) :=
      fun n f => map_sum dH f _
    have isum : ∀ (n : ℕ) (f : ℕ → A.Carrier),
        A.iota (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, A.iota (f k) :=
      fun n f => map_sum iH f _
    have dl : ∀ a b, A.d (a * b) = A.d a * b + A.eps a * A.d b := A.d_leibniz
    have il : ∀ a b, A.iota (a * b) = A.iota a * b + A.eps a * A.iota b := A.iota_leibniz
    have ed : ∀ a, A.eps (A.d a) = -A.d (A.eps a) := A.eps_d
    have ei : ∀ a, A.eps (A.iota a) = -A.iota (A.eps a) := A.eps_iota
    have ee : ∀ a, A.eps (A.eps a) = a := A.eps_eps
    have dd : ∀ a, A.d (A.d a) = 0 := A.d_d
    have ii : ∀ a, A.iota (A.iota a) = 0 := A.iota_iota
    have e1 : A.eps 1 = 1 := A.eps_one
    have hlie : ∀ a, lie A a = A.d (A.iota a) + A.iota (A.d a) := fun _ => rfl
    have hps : ∀ x k, powA A x (k + 1) = powA A x k * x := fun _ _ => rfl
    have hsum : ∀ (n : ℕ) (f : ℕ → A.Carrier), sumNat A n f = ∑ k ∈ Finset.range n, f k := by
      intro n f
      induction n with
      | zero => rw [Finset.sum_range_zero]; rfl
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
    have hc0 : ∀ p : OMA.S_mo_99687.Poly A, (cartanDiff A p).coeff 0 = A.d (p.coeff 0) :=
      fun _ => rfl
    have hcs : ∀ (p : OMA.S_mo_99687.Poly A) (k : ℕ),
        (cartanDiff A p).coeff (k + 1) = A.d (p.coeff (k + 1)) - A.iota (p.coeff k) :=
      fun _ _ => rfl
    have hcd : ∀ p : OMA.S_mo_99687.Poly A, (cartanDiff A p).deg = p.deg + 1 := fun _ => rfl
    have hv : ∀ (q : OMA.S_mo_99687.Poly A) (k : ℕ), q.deg ≤ k → q.coeff k = 0 :=
      fun q k hk => q.vanish k hk
    have d1 : A.d 1 = 0 := by
      have h := dl 1 1
      simp only [mul_one, one_mul, e1] at h
      have h2 : A.d 1 + A.d 1 = A.d 1 + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel h2
    have i1 : A.iota 1 = 0 := by
      have h := il 1 1
      simp only [mul_one, one_mul, e1] at h
      have h2 : A.iota 1 + A.iota 1 = A.iota 1 + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel h2
    have ladd : ∀ a b, lie A (a + b) = lie A a + lie A b := by
      intro a b
      rw [hlie, hlie, hlie, iadd, dadd, dadd, iadd]
      abel
    let lH : A.Carrier →+ A.Carrier := AddMonoidHom.mk' (lie A) ladd
    have lie0 : lie A 0 = 0 := map_zero lH
    have lsub : ∀ a b, lie A (a - b) = lie A a - lie A b := fun a b => map_sub lH a b
    have lsum : ∀ (n : ℕ) (f : ℕ → A.Carrier),
        lie A (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, lie A (f k) :=
      fun n f => map_sum lH f _
    have lie1 : lie A 1 = 0 := by rw [hlie, i1, d1, d0, i0, add_zero]
    have lie_mul : ∀ a b, lie A (a * b) = lie A a * b + a * lie A b := by
      intro a b
      simp only [hlie, il, dl, dadd, iadd, ei, ed, ee]
      noncomm_ring
    have lie_d : ∀ a, IsInv A a → lie A (A.d a) = 0 := by
      intro a ha
      have h : A.iota (A.d a) = -A.d (A.iota a) := by
        rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
        exact ha
      rw [hlie, dd, i0, h, dneg, dd, neg_zero, add_zero]
    have lie_i : ∀ a, IsInv A a → lie A (A.iota a) = 0 := by
      intro a ha
      have h : A.d (A.iota a) = -A.iota (A.d a) := by
        rw [← sub_eq_zero, sub_neg_eq_add]
        exact ha
      rw [hlie, ii, d0, h, ineg, ii, neg_zero, add_zero]
    refine ⟨⟨fun w hw => lie_d w hw, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · -- (1b)
      intro w hw
      refine ⟨?_, lie_d w hw.2⟩
      have h3 : A.d (A.iota w) + A.iota (A.d w) = 0 := hw.2
      rw [show A.iota w = 0 from hw.1, d0, zero_add] at h3
      exact h3
    · -- (1c)
      intro p hp k
      rcases k with _ | k
      · exact lie_d _ (hp 0)
      · show lie A ((cartanDiff A p).coeff (k + 1)) = 0
        rw [hcs, lsub, lie_d _ (hp _), lie_i _ (hp _), sub_zero]
    · -- (1d)
      intro p hp k
      rcases k with _ | _ | j
      · exact dd _
      · show A.d (A.d (p.coeff 1) - A.iota (p.coeff 0)) - A.iota (A.d (p.coeff 0)) = 0
        have h : A.d (A.iota (p.coeff 0)) + A.iota (A.d (p.coeff 0)) = 0 := hp 0
        rw [dsub, dd, zero_sub, show -A.d (A.iota (p.coeff 0)) - A.iota (A.d (p.coeff 0)) =
          -(A.d (A.iota (p.coeff 0)) + A.iota (A.d (p.coeff 0))) by abel, h, neg_zero]
      · show A.d (A.d (p.coeff (j + 1 + 1)) - A.iota (p.coeff (j + 1))) -
          A.iota (A.d (p.coeff (j + 1)) - A.iota (p.coeff j)) = 0
        have h : A.d (A.iota (p.coeff (j + 1))) + A.iota (A.d (p.coeff (j + 1))) = 0 := hp _
        rw [dsub, dd, isub, ii, sub_zero, zero_sub,
          show -A.d (A.iota (p.coeff (j + 1))) - A.iota (A.d (p.coeff (j + 1))) =
            -(A.d (A.iota (p.coeff (j + 1))) + A.iota (A.d (p.coeff (j + 1)))) by abel,
          h, neg_zero]
    · -- (2)
      intro w hw
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rcases k with _ | k
        · exact hw.2
        · exact lie0
      · rcases k with _ | k
        · rfl
        · show A.d 0 - A.iota ((cartanIncl A w).coeff k) = 0
          rw [d0, zero_sub, neg_eq_zero]
          rcases k with _ | k
          · exact hw.1
          · exact i0
    · -- (3)
      intro θ hθ
      have hθe : A.eps θ = -θ := hθ.1
      have hθi : A.iota θ = 1 := hθ.2.1
      have hθl : lie A θ = 0 := hθ.2.2
      have iF : A.iota (A.d θ) = 0 := by
        have h : A.d (A.iota θ) + A.iota (A.d θ) = 0 := hθ.2.2
        rw [hθi, d1, zero_add] at h
        exact h
      have lF : lie A (A.d θ) = 0 := lie_d θ hθ.2.2
      have eF : A.eps (A.d θ) = A.d θ := by rw [ed, hθe, dneg, neg_neg]
      have cF : ∀ x, A.d θ * x = x * A.d θ := fun x => A.even_comm _ x eF
      have dP : ∀ k, A.d (powA A (A.d θ) k) = 0 := by
        intro k
        induction k with
        | zero => exact d1
        | succ k ih => rw [hps, dl, ih, dd, zero_mul, mul_zero, add_zero]
      have iP : ∀ k, A.iota (powA A (A.d θ) k) = 0 := by
        intro k
        induction k with
        | zero => exact i1
        | succ k ih => rw [hps, il, ih, iF, zero_mul, mul_zero, add_zero]
      have lP : ∀ k, lie A (powA A (A.d θ) k) = 0 := fun k => by
        rw [hlie, iP, dP, d0, i0, add_zero]
      have cP : ∀ k, A.d θ * powA A (A.d θ) k = powA A (A.d θ) k * A.d θ := fun k => cF _
      have hh : ∀ w, horiz A θ w = w - θ * A.iota w := fun _ => rfl
      have ih_h : ∀ w, A.iota (horiz A θ w) = 0 := by
        intro w
        rw [hh, isub, il, hθi, ii, mul_zero, add_zero, one_mul, sub_self]
      have lie_h : ∀ w, IsInv A w → lie A (horiz A θ w) = 0 := by
        intro w hw
        rw [hh, lsub, lie_mul, hθl, lie_i w hw, zero_mul, mul_zero, add_zero, sub_zero]
        exact hw
      have hR : ∀ p : OMA.S_mo_99687.Poly A, cartanRetract A θ p =
          ∑ k ∈ Finset.range p.deg, (p.coeff k - θ * A.iota (p.coeff k)) * powA A (A.d θ) k :=
        fun p => hsum _ _
      have KC : ∀ (q : OMA.S_mo_99687.Poly A) (m : ℕ), (cartanHomotopy A θ q).coeff m =
          θ * ∑ j ∈ Finset.range q.deg, q.coeff (m + 1 + j) * powA A (A.d θ) j := by
        intro q m
        show (if m < q.deg then
            sumNat A q.deg (fun j => θ * q.coeff (m + 1 + j) * powA A (A.d θ) j)
          else A.zero) = _
        rw [hsum, Finset.mul_sum]
        split_ifs with h
        · exact Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _)
        · symm
          apply Finset.sum_eq_zero
          intro j _
          rw [hv q _ (by omega), zero_mul, mul_zero]
      refine ⟨⟨iF, lF⟩, dd θ, fun w hw => ⟨ih_h w, lie_h w hw⟩, ?_, ?_, ?_, ?_, ?_⟩
      · -- retraction is basic
        intro p hp
        rw [hR]
        refine ⟨?_, ?_⟩
        · show A.iota (∑ k ∈ Finset.range p.deg,
            (p.coeff k - θ * A.iota (p.coeff k)) * powA A (A.d θ) k) = 0
          rw [isum]
          apply Finset.sum_eq_zero
          intro k _
          rw [il, ← hh, ih_h, iP, zero_mul, mul_zero, add_zero]
        · show lie A (∑ k ∈ Finset.range p.deg,
            (p.coeff k - θ * A.iota (p.coeff k)) * powA A (A.d θ) k) = 0
          rw [lsum]
          apply Finset.sum_eq_zero
          intro k _
          rw [lie_mul, ← hh, lie_h _ (hp k), lP, zero_mul, mul_zero, add_zero]
      · -- cochain map
        intro p hp
        have hp' : ∀ k, A.d (A.iota (p.coeff k)) = -A.iota (A.d (p.coeff k)) := by
          intro k
          rw [← sub_eq_zero, sub_neg_eq_add]
          exact hp k
        obtain ⟨a, ha⟩ : ∃ a : ℕ → A.Carrier, ∀ k, a k =
            (A.d (p.coeff k) - θ * A.iota (A.d (p.coeff k))) * powA A (A.d θ) k :=
          ⟨_, fun _ => rfl⟩
        obtain ⟨b, hb⟩ : ∃ b : ℕ → A.Carrier, ∀ k, b k =
            A.iota (p.coeff k) * powA A (A.d θ) (k + 1) := ⟨_, fun _ => rfl⟩
        have key1 : ∀ k, A.d ((p.coeff k - θ * A.iota (p.coeff k)) * powA A (A.d θ) k) =
            a k - b k := by
          intro k
          rw [ha, hb, dl, dP, mul_zero, add_zero, dsub, dl, hθe, hp' k,
            cF (A.iota (p.coeff k)), hps, ← cP k]
          noncomm_ring
        have key2 : ∀ k, ((cartanDiff A p).coeff (k + 1) -
            θ * A.iota ((cartanDiff A p).coeff (k + 1))) * powA A (A.d θ) (k + 1) =
            a (k + 1) - b k := by
          intro k
          rw [ha, hb, hcs, isub, ii, sub_zero]
          noncomm_ring
        have key3 : ((cartanDiff A p).coeff 0 - θ * A.iota ((cartanDiff A p).coeff 0)) *
            powA A (A.d θ) 0 = a 0 := by
          rw [ha, hc0]
        have an : a p.deg = 0 := by
          rw [ha, hv p p.deg le_rfl, d0, i0, mul_zero, sub_zero, zero_mul]
        have L : A.d (cartanRetract A θ p) = ∑ k ∈ Finset.range p.deg, (a k - b k) := by
          rw [hR, dsum]
          exact Finset.sum_congr rfl (fun k _ => key1 k)
        have R : cartanRetract A θ (cartanDiff A p) =
            ∑ k ∈ Finset.range p.deg, (a (k + 1) - b k) + a 0 := by
          rw [hR, hcd, Finset.sum_range_succ', key3]
          congr 1
          exact Finset.sum_congr rfl (fun k _ => key2 k)
        have h1 : ∑ k ∈ Finset.range (p.deg + 1), a k =
            ∑ k ∈ Finset.range p.deg, a (k + 1) + a 0 := Finset.sum_range_succ' _ _
        have h2 : ∑ k ∈ Finset.range (p.deg + 1), a k =
            ∑ k ∈ Finset.range p.deg, a k + a p.deg := Finset.sum_range_succ _ _
        rw [an, add_zero] at h2
        rw [L, R, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← h2, h1]
        abel
      · -- retraction of the inclusion
        intro w hw
        rw [hR]
        show ∑ k ∈ Finset.range 1, ((cartanIncl A w).coeff k -
          θ * A.iota ((cartanIncl A w).coeff k)) * powA A (A.d θ) k = w
        rw [Finset.sum_range_one]
        show (w - θ * A.iota w) * 1 = w
        rw [show A.iota w = 0 from hw.1, mul_zero, sub_zero, mul_one]
      · -- homotopy preserves invariance
        intro p hp m
        have hp' : ∀ k, lie A (p.coeff k) = 0 := hp
        show lie A (if m < p.deg then
            sumNat A p.deg (fun j => θ * p.coeff (m + 1 + j) * powA A (A.d θ) j)
          else A.zero) = 0
        split_ifs
        · rw [hsum, lsum]
          apply Finset.sum_eq_zero
          intro j _
          simp only [lie_mul, hθl, hp', lP, zero_mul, mul_zero, add_zero]
        · exact lie0
      · -- the homotopy identity
        intro p _ m
        obtain ⟨Y, hY⟩ : ∃ Y : ℕ → A.Carrier, ∀ m, Y m =
            ∑ j ∈ Finset.range p.deg, p.coeff (m + 1 + j) * powA A (A.d θ) j :=
          ⟨_, fun _ => rfl⟩
        obtain ⟨dY, hdY⟩ : ∃ dY : ℕ → A.Carrier, ∀ m, dY m =
            ∑ j ∈ Finset.range p.deg, A.d (p.coeff (m + 1 + j)) * powA A (A.d θ) j :=
          ⟨_, fun _ => rfl⟩
        obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → A.Carrier, ∀ m, Z m =
            ∑ j ∈ Finset.range p.deg, A.iota (p.coeff (m + j)) * powA A (A.d θ) j :=
          ⟨_, fun _ => rfl⟩
        have hcs' : ∀ m i, (cartanDiff A p).coeff (m + 1 + i) =
            A.d (p.coeff (m + 1 + i)) - A.iota (p.coeff (m + i)) := by
          intro m i
          rw [show m + 1 + i = m + i + 1 by omega]
          exact hcs p (m + i)
        have Ycd : ∀ m, ∑ j ∈ Finset.range (p.deg + 1),
            (cartanDiff A p).coeff (m + 1 + j) * powA A (A.d θ) j = dY m - Z m := by
          intro m
          rw [Finset.sum_range_succ, hcs' m p.deg, hv p (m + 1 + p.deg) (by omega),
            hv p (m + p.deg) (by omega), d0, i0, sub_zero, zero_mul, add_zero, hdY, hZ,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => by rw [hcs' m j, sub_mul])
        have KP : ∀ m, (cartanHomotopy A θ p).coeff m = θ * Y m := fun m => by rw [KC, hY]
        have KQ : ∀ m, (cartanHomotopy A θ (cartanDiff A p)).coeff m = θ * (dY m - Z m) :=
          fun m => by rw [KC, hcd, Ycd]
        have dYm : ∀ m, A.d (Y m) = dY m := by
          intro m
          rw [hY, hdY, dsum]
          exact Finset.sum_congr rfl (fun j _ => by rw [dl, dP, mul_zero, add_zero])
        have iYm : ∀ m, A.iota (Y m) = Z (m + 1) := by
          intro m
          rw [hY, hZ, isum]
          exact Finset.sum_congr rfl (fun j _ => by rw [il, iP, mul_zero, add_zero])
        have dθY : ∀ y, A.d (θ * y) = A.d θ * y - θ * A.d y := by
          intro y
          rw [dl, hθe, neg_mul, ← sub_eq_add_neg]
        have iθY : ∀ y, A.iota (θ * y) = y - θ * A.iota y := by
          intro y
          rw [il, hθi, one_mul, hθe, neg_mul, ← sub_eq_add_neg]
        have FY : ∀ m, A.d θ * Y m =
            ∑ j ∈ Finset.range p.deg, p.coeff (m + 1 + j) * powA A (A.d θ) (j + 1) := by
          intro m
          rw [hY, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by
            rw [← mul_assoc, cF, mul_assoc, cP j, ← hps])
        have hYs : ∀ m, ∑ j ∈ Finset.range (p.deg + 1),
            p.coeff (m + 1 + j) * powA A (A.d θ) j = Y m := by
          intro m
          rw [Finset.sum_range_succ, hv p (m + 1 + p.deg) (by omega), zero_mul, add_zero, hY]
        rcases m with _ | k
        · show A.d ((cartanHomotopy A θ p).coeff 0) +
            (cartanHomotopy A θ (cartanDiff A p)).coeff 0 = cartanRetract A θ p - p.coeff 0
          have hSn : ∑ k ∈ Finset.range (p.deg + 1), p.coeff k * powA A (A.d θ) k =
              ∑ k ∈ Finset.range p.deg, p.coeff k * powA A (A.d θ) k := by
            rw [Finset.sum_range_succ, hv p p.deg le_rfl, zero_mul, add_zero]
          have e1 : ∑ k ∈ Finset.range (p.deg + 1), p.coeff k * powA A (A.d θ) k =
              ∑ j ∈ Finset.range p.deg, p.coeff (j + 1) * powA A (A.d θ) (j + 1) +
                p.coeff 0 * powA A (A.d θ) 0 := Finset.sum_range_succ' _ _
          rw [hSn] at e1
          have hF0 : A.d θ * Y 0 =
              ∑ k ∈ Finset.range p.deg, p.coeff k * powA A (A.d θ) k - p.coeff 0 := by
            rw [FY, e1, show powA A (A.d θ) 0 = 1 from rfl, mul_one, add_sub_cancel_right]
            exact Finset.sum_congr rfl (fun j _ => by rw [show 0 + 1 + j = j + 1 by omega])
          have hZ0 : Z 0 = ∑ k ∈ Finset.range p.deg, A.iota (p.coeff k) * powA A (A.d θ) k := by
            rw [hZ]
            exact Finset.sum_congr rfl (fun j _ => by rw [zero_add])
          have hΨ : ∑ k ∈ Finset.range p.deg,
              (p.coeff k - θ * A.iota (p.coeff k)) * powA A (A.d θ) k =
              ∑ k ∈ Finset.range p.deg, p.coeff k * powA A (A.d θ) k -
                θ * ∑ k ∈ Finset.range p.deg, A.iota (p.coeff k) * powA A (A.d θ) k := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun k _ => by rw [sub_mul, mul_assoc])
          rw [KP, KQ, dθY, dYm, hR, hF0, hZ0, hΨ, mul_sub]
          abel
        · show A.d ((cartanHomotopy A θ p).coeff (k + 1)) -
            A.iota ((cartanHomotopy A θ p).coeff k) +
            (cartanHomotopy A θ (cartanDiff A p)).coeff (k + 1) = 0 - p.coeff (k + 1)
          have e2 : ∑ j ∈ Finset.range (p.deg + 1), p.coeff (k + 1 + j) * powA A (A.d θ) j =
              ∑ j ∈ Finset.range p.deg, p.coeff (k + 1 + (j + 1)) * powA A (A.d θ) (j + 1) +
                p.coeff (k + 1 + 0) * powA A (A.d θ) 0 := Finset.sum_range_succ' _ _
          rw [hYs] at e2
          have hFk : A.d θ * Y (k + 1) = Y k - p.coeff (k + 1) := by
            rw [FY, e2, show powA A (A.d θ) 0 = 1 from rfl, mul_one,
              show k + 1 + 0 = k + 1 from rfl, add_sub_cancel_right]
            exact Finset.sum_congr rfl (fun j _ => by
              rw [show k + 1 + 1 + j = k + 1 + (j + 1) by omega])
          rw [KP, KP, KQ, dθY, iθY, dYm, iYm, mul_sub, hFk]
          abel
    · -- (4)
      intro hι hd
      have hι' : ∀ a, A.iota a = 0 := hι
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨θ, -, h1, -⟩
        exact hd 0 ((d0.trans (hι θ).symm).trans h1)
      · intro k
        show lie A (if k = 1 then A.one else A.zero) = 0
        split_ifs
        · exact lie1
        · exact lie0
      · intro k
        rcases k with _ | k
        · exact d0
        · show A.d (if k + 1 = 1 then A.one else A.zero) - A.iota ((uPoly A).coeff k) = 0
          rw [hι', sub_zero]
          split_ifs
          · exact d1
          · exact d0
      · intro _ q _ _ h
        have h2 : (1 : A.Carrier) = 0 + (A.d (q.coeff 1) - A.iota (q.coeff 0)) := h 1
        rw [hι', sub_zero, zero_add] at h2
        exact hd _ h2.symm
  refine ⟨fun A => (H A).1, fun A => (H A).2.1, fun A => (H A).2.2.1,
    fun A => (H A).2.2.2, ?_⟩
  exact ⟨
    { Carrier := ℤ, zero := 0, one := 1, add := fun a b => a + b, neg := fun a => -a,
      mul := fun a b => a * b, eps := fun a => a, d := fun _ => 0, iota := fun _ => 0,
      add_assoc := Int.add_assoc, zero_add := Int.zero_add,
      add_neg := fun _ => by simp,
      add_comm := Int.add_comm, mul_assoc := Int.mul_assoc, one_mul := Int.one_mul,
      mul_one := Int.mul_one, left_distrib := Int.mul_add, right_distrib := Int.add_mul,
      eps_add := fun _ _ => rfl, eps_one := rfl, eps_mul := fun _ _ => rfl,
      eps_eps := fun _ => rfl, even_comm := fun a b _ => Int.mul_comm a b,
      d_add := fun _ _ => by simp, d_d := fun _ => rfl, d_leibniz := fun _ _ => by simp,
      eps_d := fun _ => by simp, iota_add := fun _ _ => by simp, iota_iota := fun _ => rfl,
      iota_leibniz := fun _ _ => by simp, eps_iota := fun _ => by simp },
    fun _ => rfl, fun _ h => by simp at h⟩
