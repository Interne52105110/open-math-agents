import OMAStatements.S_mo_290977
import Mathlib

/-!
Split off the first face to prove the complex law inductively and average
the insertion of a group element for the contraction. In degree one use
differences of orbit values and, in cyclic characteristic, of representatives.
-/

set_option maxHeartbeats 1000000 in
open OMA.S_mo_290977 in
theorem OMA.solution : type_of% @OMA.S_mo_290977.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R _ G act
    have fs {m : ℕ} (f : Fin m → R) : finSum f = ∑ i, f i := by
      induction m with
      | zero => simp [finSum]
      | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]
    have perm (g : Fin n) : Function.Bijective (G.mul g) := by
      apply Finite.injective_iff_bijective.mp
      intro a b h
      have e := congrArg (G.mul (G.inv g)) h
      rwa [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at e
    let A (g : Fin n) : R →+ R :=
      { toFun := act.smul g, map_zero' := act.smul_zero g, map_add' := act.smul_add g }
    have sm (g : Fin n) {m : ℕ} (f : Fin m → R) :
        act.smul g (∑ i, f i) = ∑ i, act.smul g (f i) := map_sum (A g) f _
    have front {k : ℕ} (f : HomogCochain n (k+1) R) (a : Fin n) (x : Fin (k+2) → Fin n) :
        diff f (Fin.cons a x) = f x - diff (fun y => f (Fin.cons a y)) x := by
      have zero : face 0 (Fin.cons a x) = x := by funext i; simp [face]
      have step (i : Fin (k+2)) :
          face i.succ (Fin.cons a x) = Fin.cons a (face i x) := by
        funext j
        refine Fin.cases ?_ (fun l => ?_) j
        · simp [face]
        · by_cases h : l.val < i.val <;> simp [face, h]
      unfold diff altFinSum
      rw [fs, fs, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      apply congrArg₂ (· + ·)
      · simp [zero]
      · apply Finset.sum_congr rfl
        intro i _
        simp only [step, Fin.val_succ]
        by_cases he : i.val % 2 = 0
        · rw [if_neg (by omega), if_pos he]
        · rw [if_pos (by omega), if_neg he, neg_neg]
    have low (f : HomogCochain n 0 R) (x : Fin 2 → Fin n) :
        diff f x = f (fun _ => x 1) - f (fun _ => x 0) := by
      have e (y : Fin 1 → Fin n) : y = fun _ => y 0 := by
        funext i
        rw [Subsingleton.elim i 0]
      change 0 + f (face 0 x) + -f (face 1 x) = _
      rw [zero_add, sub_eq_add_neg, e (face 0 x), e (face 1 x)]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro k f
      constructor
      · intro hf g x
        unfold diff altFinSum
        rw [fs, fs, sm]
        apply Finset.sum_congr rfl
        intro j _
        have eq := hf g (face j x)
        unfold face at *
        split <;> simp only [eq, act.smul_neg]
      · induction k with
        | zero =>
          funext x
          change 0 + diff f (face 0 x) + -diff f (face 1 x) + diff f (face 2 x) = 0
          rw [low, low, low, zero_add]
          change (f (fun _ => x 2) - f (fun _ => x 1)) +
            -(f (fun _ => x 2) - f (fun _ => x 0)) +
            (f (fun _ => x 1) - f (fun _ => x 0)) = 0
          abel
        | succ k ih =>
          funext x
          rw [← Fin.cons_self_tail x, front]
          let v : HomogCochain n k R := fun y => f (Fin.cons (x 0) y)
          have e : (fun y => diff f (Fin.cons (x 0) y)) = fun y => f y - diff v y :=
            funext (front f (x 0))
          rw [e]
          have sub (y) : diff (fun z => f z - diff v z) y = diff f y - diff (diff v) y := by
            unfold diff altFinSum
            rw [fs, fs, fs, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            split
            · rfl
            · rw [neg_sub, neg_sub_neg]
          rw [sub, ih v, sub_zero, sub_self]
    · intro f
      constructor
      · rintro ⟨he,hd⟩
        have eq : f = fun _ => f (fun _ => G.one) := by
          funext y
          have h := congrFun hd ![G.one, y 0]
          rw [low] at h
          have ey : y = fun _ => y 0 := by funext i; rw [show i = 0 by omega]
          exact (congrArg f ey).trans (sub_eq_zero.mp h)
        refine ⟨_, ?_, eq⟩
        intro g
        rw [← he]
        exact congrFun eq _
      · rintro ⟨r,h,rfl⟩
        exact ⟨fun g _ => (h g).symm, by funext x; rw [low, sub_self]⟩
    · intro u hu hi r
      unfold reynolds
      rw [fs]
      constructor
      · intro g
        rw [act.smul_ring_mul, hi, sm]
        congr 1
        simp only [← act.smul_mul]
        exact Equiv.sum_comp (Equiv.ofBijective _ (perm g)) (fun t => act.smul t r)
      · intro hr
        simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, hu, one_mul]
  · intro n R _ G act u hu hi k f he hd
    have fs {m : ℕ} (f : Fin m → R) : finSum f = ∑ i, f i := by
      induction m with
      | zero => simp [finSum]
      | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]
    have perm (g : Fin n) : Function.Bijective (G.mul g) := by
      apply Finite.injective_iff_bijective.mp
      intro a b h
      have e := congrArg (G.mul (G.inv g)) h
      rwa [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at e
    let A (g : Fin n) : R →+ R :=
      { toFun := act.smul g, map_zero' := act.smul_zero g, map_add' := act.smul_add g }
    have sm (g : Fin n) {m : ℕ} (f : Fin m → R) :
        act.smul g (∑ i, f i) = ∑ i, act.smul g (f i) := map_sum (A g) f _
    have front {k : ℕ} (f : HomogCochain n (k+1) R) (a : Fin n) (x : Fin (k+2) → Fin n) :
        diff f (Fin.cons a x) = f x - diff (fun y => f (Fin.cons a y)) x := by
      have zero : face 0 (Fin.cons a x) = x := by funext i; simp [face]
      have step (i : Fin (k+2)) :
          face i.succ (Fin.cons a x) = Fin.cons a (face i x) := by
        funext j
        refine Fin.cases ?_ (fun l => ?_) j
        · simp [face]
        · by_cases h : l.val < i.val <;> simp [face, h]
      unfold diff altFinSum
      rw [fs, fs, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      apply congrArg₂ (· + ·)
      · simp [zero]
      · apply Finset.sum_congr rfl
        intro i _
        simp only [step, Fin.val_succ]
        by_cases he : i.val % 2 = 0
        · rw [if_neg (by omega), if_pos he]
        · rw [if_pos (by omega), if_neg he, neg_neg]
    let h : HomogCochain n k R := fun y => u * ∑ a, f (Fin.cons a y)
    refine ⟨h, ?_, ?_⟩
    · intro g y
      unfold h
      rw [act.smul_ring_mul, hi, sm]
      congr 1
      rw [← Equiv.sum_comp (Equiv.ofBijective _ (perm g))
        (fun a => f (Fin.cons a (fun i => G.mul g (y i))))]
      apply Finset.sum_congr rfl
      intro a _
      rw [← he]
      apply congrArg f
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp
    · funext x
      have eq (a : Fin n) : diff (fun y => f (Fin.cons a y)) x = f x := by
        have e := front f a x
        rw [hd] at e
        exact (sub_eq_zero.mp e.symm).symm
      calc
        _ = u * ∑ a, diff (fun y => f (Fin.cons a y)) x := by
          unfold diff altFinSum h
          simp only [fs]
          conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j.val % 2 = 0
          · simp only [if_pos hj]
          · simp only [if_neg hj, Finset.sum_neg_distrib, mul_neg]
        _ = _ := by
          simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, hu, one_mul]
  · intro n R _ G act I _ add neg stable r hr
    have low (f : HomogCochain n 0 R) (x : Fin 2 → Fin n) :
        diff f x = f (fun _ => x 1) - f (fun _ => x 0) := by
      have e (y : Fin 1 → Fin n) : y = fun _ => y 0 := by
        funext i
        rw [Subsingleton.elim i 0]
      change 0 + f (face 0 x) + -f (face 1 x) = _
      rw [zero_add, sub_eq_add_neg, e (face 0 x), e (face 1 x)]
      rfl
    have sub (a b) (ha : I a) (hb : I b) : I (a-b) := by
      rw [sub_eq_add_neg]
      exact add _ _ ha (neg _ hb)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g x
      simp [connectingCocycle, act.smul_mul, sub_eq_add_neg, act.smul_add, act.smul_neg]
    · funext x
      change 0 + (act.smul (x 2) r - act.smul (x 1) r) +
        -(act.smul (x 2) r - act.smul (x 0) r) + (act.smul (x 1) r - act.smul (x 0) r) = 0
      abel
    · intro x
      simpa [connectingCocycle] using sub _ _ (hr (x 1)) (hr (x 0))
    · constructor
      · rintro ⟨s,hs,h⟩
        refine ⟨fun x => act.smul (x 0) (r-s), fun g x => act.smul_mul _ _ _, ?_, ?_⟩
        · intro x
          apply stable
          simpa using neg _ hs
        · funext x
          rw [low]
          simp [connectingCocycle, sub_eq_add_neg, act.smul_add, act.smul_neg, h]
      · rintro ⟨b,hb,hI,hd⟩
        let y : Fin 1 → Fin n := fun _ => G.one
        refine ⟨r-b y, by simpa using neg _ (hI y), ?_⟩
        intro g
        have e := congrFun hd ![G.one,g]
        rw [low] at e
        change b (fun _ => g) - b y = act.smul g r - act.smul G.one r at e
        rw [act.smul_one] at e
        have eg := hb g y
        have perm (a : Fin n) : Function.Injective (G.mul a) := by
          intro b d eq
          have h := congrArg (G.mul (G.inv a)) eq
          rwa [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h
        simp only [y, show G.mul g G.one = g from (perm (G.inv g)) (by
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])] at eg
        rw [sub_eq_add_neg, act.smul_add, act.smul_neg, ← eg]
        rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]
        rw [sub_eq_sub_iff_add_eq_add] at e
        grind
  · intro p hp R _ hzero hn
    dsimp only
    let G := cyclicGroup p hp
    let c : HomogCochain p 1 R := fun x => (x 1).val - ((x 0).val : R)
    have red (a : ℕ) : ((a % p : ℕ) : R) = (a : R) := by
      have e := congrArg (fun t : ℕ => (t : R)) (Nat.mod_add_div a p)
      simpa [hzero] using e
    refine ⟨c, ?_, ?_, ?_⟩
    · intro g x
      change (((g.val + (x 1).val) % p : ℕ) : R) - (((g.val + (x 0).val) % p : ℕ) : R) = c x
      rw [red, red, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
    · funext x
      change 0 + (((x 2).val : R) - (x 1).val) + -(((x 2).val : R) - (x 0).val) +
        (((x 1).val : R) - (x 0).val) = 0
      abel
    · intro b hb h
      let z : Fin p := ⟨0, by omega⟩
      let a : Fin p := ⟨1, by omega⟩
      have e := hb a (fun _ => z)
      change b (fun _ => G.mul a z) = b (fun _ => z) at e
      have ea : G.mul a z = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      rw [ea] at e
      have bad := congrFun h ![z,a]
      have face0 : face 0 ![z,a] = fun _ => a := by
        funext i
        rw [show i = 0 by omega]
        rfl
      have face1 : face 1 ![z,a] = fun _ => z := by
        funext i
        rw [show i = 0 by omega]
        rfl
      change 0 + b (face 0 ![z,a]) + -b (face 1 ![z,a]) = c ![z,a] at bad
      rw [face0, face1] at bad
      change 0 + b (fun _ => a) + -b (fun _ => z) = ((1 : ℕ) : R) - ((0 : ℕ) : R) at bad
      exact hn (by simpa [e] using bad.symm)
