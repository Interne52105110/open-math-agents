import OMAStatements.S_mo_288509
import Mathlib

/-!
Concatenate words by induction, then reverse them and bound the cost of substitution.
For the matrix group use reduction modulo an entry difference plus one in absolute
value. The two positive shears send positive row sums into disjoint regions.
The integer ball is an interval by induction on its radius.
-/

open OMA.S_mo_288509 in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_288509.main := by
  classical
  have cancel (G : Grp) (a b c : G.carrier) (h : G.mul a b = G.mul a c) : b = c := by
    have e := congrArg (G.mul (G.inv a)) h
    rwa [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at e
  have right (G : Grp) (a : G.carrier) : G.mul a G.one = a := by
    apply cancel G (G.inv a)
    rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  have rev (G : Grp) (a : G.carrier) : G.mul a (G.inv a) = G.one := by
    apply cancel G (G.inv a)
    rw [← G.mul_assoc, G.inv_mul, G.one_mul, right]
  have unique (G : Grp) (a b : G.carrier) (h : G.mul a b = G.one) : G.inv a = b :=
    cancel G a _ _ ((rev G a).trans h.symm)
  have mono {G : Grp} {S : List G.carrier} {n m : ℕ} {a : G.carrier}
      (h : Ball G S n a) (le : n ≤ m) : Ball G S m a := by
    induction h generalizing m with
    | one => exact .one _
    | step_pos hs _ ih =>
      cases m with
      | zero => omega
      | succ => exact .step_pos hs (ih (by omega))
    | step_neg hs _ ih =>
      cases m with
      | zero => omega
      | succ => exact .step_neg hs (ih (by omega))
  have cat (G : Grp) (S : List G.carrier) (m n : ℕ) (a b : G.carrier)
      (ha : Ball G S m a) (hb : Ball G S n b) : Ball G S (m+n) (G.mul a b) := by
    induction ha with
    | one => rw [G.one_mul]; exact mono hb (by omega)
    | step_pos hs _ ih =>
      rw [G.mul_assoc, Nat.succ_add]
      exact .step_pos hs ih
    | step_neg hs _ ih =>
      rw [G.mul_assoc, Nat.succ_add]
      exact .step_neg hs ih
  have inverse (G : Grp) (S : List G.carrier) (m : ℕ) (a : G.carrier)
      (h : Ball G S m a) : Ball G S m (G.inv a) := by
    induction h with
    | one => rw [unique G _ _ (G.one_mul G.one)]; exact .one _
    | @step_pos n s g hs _ ih =>
      have e : G.inv (G.mul s g) = G.mul (G.inv g) (G.inv s) := by
        apply unique
        rw [G.mul_assoc, ← G.mul_assoc g, rev, G.one_mul, rev]
      rw [e]
      apply cat G S n 1 _ _ ih
      rw [← right G (G.inv s)]
      exact .step_neg hs (.one 0)
    | @step_neg n s g hs _ ih =>
      have e : G.inv (G.mul (G.inv s) g) = G.mul (G.inv g) s := by
        apply unique
        rw [G.mul_assoc, ← G.mul_assoc g, rev, G.one_mul, G.inv_mul]
      rw [e]
      apply cat G S n 1 _ _ ih
      rw [← right G s]
      exact .step_pos hs (.one 0)
  refine ⟨?_, ?_, cat, ?_, ?_, ?_⟩
  · intro G S T h k
    have bound (U V : List G.carrier) (hu : ∀ s ∈ U, ∃ n, Ball G V n s) :
        ∃ c : ℕ, ∀ s ∈ U, Ball G V c s := by
      induction U with
      | nil => exact ⟨0, by simp⟩
      | cons a l ih =>
        obtain ⟨n, hn⟩ := hu a (by simp)
        obtain ⟨c, hc⟩ := ih (fun s hs => hu s (List.mem_cons_of_mem _ hs))
        refine ⟨n+c, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hl
        · exact mono hn (by omega)
        · exact mono (hc s hl) (by omega)
    obtain ⟨a, ha⟩ := bound S T h
    obtain ⟨b, hb⟩ := bound T S k
    let C := a+b+1
    have sub (U V : List G.carrier) (hu : ∀ s ∈ U, Ball G V C s)
        (n : ℕ) (g : G.carrier) (hg : Ball G U n g) : Ball G V (C*n) g := by
      induction hg with
      | one => exact .one _
      | step_pos hs _ ih =>
        rw [Nat.mul_succ, Nat.add_comm]
        exact cat G V _ _ _ _ (hu _ hs) ih
      | step_neg hs _ ih =>
        rw [Nat.mul_succ, Nat.add_comm]
        exact cat G V _ _ _ _ (inverse G V _ _ (hu _ hs)) ih
    exact ⟨C, by unfold C; omega, fun n g =>
      ⟨sub S T (fun s hs => mono (ha s hs) (by unfold C; omega)) n g,
       sub T S (fun s hs => mono (hb s hs) (by unfold C; omega)) n g⟩⟩
  · intro G Q f S n g h
    have e : f.toFun G.one = Q.one := by
      apply cancel Q (f.toFun G.one)
      rw [← f.map_mul, G.one_mul, right]
    induction h with
    | one => rw [e]; exact .one _
    | step_pos hs _ ih =>
      rw [f.map_mul]
      exact .step_pos (List.mem_map_of_mem hs) ih
    | @step_neg n s g hs _ ih =>
      rw [f.map_mul, ← unique Q (f.toFun s) (f.toFun (G.inv s))
        (by rw [← f.map_mul, rev, e])]
      exact .step_neg (List.mem_map_of_mem hs) ih
  · intro G S C x _ hx hinj m _
    have inside (r : ℕ) (f : Fin r → Bool) : Ball G S (C*(r*r)) (subsetProd G x r f) := by
      induction r with
      | zero => exact .one _
      | succ r ih =>
        rw [subsetProd]
        let t := fun i : Fin r => f ⟨i.val, by omega⟩
        split
        · exact mono (cat G S _ _ _ _ (hx r) (ih t))
            (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by nlinarith))
        · exact mono (ih t) (Nat.mul_le_mul_left _ (by nlinarith))
    let l := (Finset.univ : Finset (Fin m → Bool)).toList
    refine ⟨l.map (subsetProd G x m), List.Nodup.map (hinj m) (Finset.nodup_toList _),
      by simp [l], ?_⟩
    intro g hg
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg
    exact inside _ _
  · let pack (H : Type) [Group H] : Grp :=
      ⟨H, 1, (· * ·), Inv.inv, mul_assoc, one_mul, inv_mul_cancel⟩
    let H := SpecialLinearGroup (Fin 2) ℤ
    let A : H := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩
    let B : H := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩
    let e (x : H) : SL2ZMat :=
      ⟨x 0 0, x 0 1, x 1 0, x 1 1, by simpa only [det_fin_two] using x.2⟩
    refine ⟨pack H, e, [A,B], ?_, ?_, rfl, ?_, ?_⟩
    · intro x y he
      change e x = e y at he
      simp only [e, SL2ZMat.mk.injEq] at he
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j
      · exact he.1
      · exact he.2.1
      · exact he.2.2.1
      · exact he.2.2.2
    · rintro ⟨a,b,c,d,h⟩
      exact ⟨(⟨!![a,b;c,d], by rwa [det_fin_two_of]⟩ : H), rfl⟩
    · intro g hg
      change g ≠ (1 : H) at hg
      have diff : ∃ i j, (g : H) i j ≠ (1 : H) i j := by
        by_contra! h
        exact hg (Matrix.SpecialLinearGroup.ext _ _ h)
      obtain ⟨i,j,hij⟩ := diff
      let z := (1 : H) i j - (g : H) i j
      let d := z.natAbs + 1
      let _ : NeZero d := ⟨Nat.succ_ne_zero _⟩
      let K := SpecialLinearGroup (Fin 2) (ZMod d)
      let φ : H →* K := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod d))
      refine ⟨pack K, ⟨φ, φ.map_mul⟩, (Finset.univ : Finset K).toList, ?_, ?_⟩
      · intro y
        exact Finset.mem_toList.mpr (Finset.mem_univ _)
      · change φ g ≠ (1 : K)
        rw [← φ.map_one]
        intro he
        have hcast : ((g : H) i j : ZMod d) = ((1 : H) i j : ZMod d) :=
          congrArg (fun x : K => x i j) he
        have hd : (d : ℤ) ∣ z := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
        have hz : z ≠ 0 := sub_ne_zero.mpr hij.symm
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr hd)
        rw [Int.natAbs_natCast] at hle
        exact Nat.not_succ_le_self _ hle
    · intro n
      let u (x : H) := x 0 0 + x 0 1
      let v (x : H) := x 1 0 + x 1 1
      have mult (a x : H) (i j : Fin 2) : (a*x) i j =
          a i 0 * x 0 j + a i 1 * x 1 j := by
        change (a.val * x.val) i j = _
        exact Fin.sum_univ_two (fun k => a i k * x k j)
      have ha (x : H) : u (A*x) = u x + v x ∧ v (A*x) = v x := by
        simp only [u, v, mult]
        simp [A, add_assoc, add_left_comm]
      have hb (x : H) : u (B*x) = u x ∧ v (B*x) = u x + v x := by
        simp only [u, v, mult]
        simp [B, add_assoc, add_comm, add_left_comm]
      suffices ∃ l : List H, l.Nodup ∧ l.length = 2^n ∧
          ∀ x ∈ l, Ball (pack H) [A,B] n x ∧ 0 < u x ∧ 0 < v x by
        obtain ⟨l,hl,len,mem⟩ := this
        exact ⟨l,hl,len,fun x hx => (mem x hx).1⟩
      induction n with
      | zero =>
        refine ⟨[1], by simp, rfl, ?_⟩
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨.one 0, by simp [u, v, Matrix.SpecialLinearGroup.coe_one]⟩
      | succ n ih =>
        obtain ⟨l,hl,len,mem⟩ := ih
        refine ⟨l.map (A * ·) ++ l.map (B * ·), List.nodup_append'.mpr
          ⟨hl.map (mul_right_injective A), hl.map (mul_right_injective B), ?_⟩,
          by simp [len, pow_succ, mul_two], ?_⟩
        · intro z hz hz'
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
          obtain ⟨y,hy,he⟩ := List.mem_map.mp hz'
          have h := hb y
          rw [he] at h
          have p := (mem x hx).2
          have q := (mem y hy).2
          have r := ha x
          omega
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
            obtain ⟨b,p,q⟩ := mem x hx
            exact ⟨Ball.step_pos (s := A) (by simp) b, by have := ha x; omega⟩
          · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
            obtain ⟨b,p,q⟩ := mem x hx
            exact ⟨Ball.step_pos (s := B) (by simp) b, by have := hb x; omega⟩
  · let Z : Grp := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, neg_add_cancel⟩
    have advance (n : ℕ) (g s : ℤ) (h : -(n : ℤ) ≤ g ∧ g ≤ n)
        (hs : s ∈ [(1 : ℤ), -1]) :
        (-(↑(n+1 : ℕ) : ℤ) ≤ s + g ∧ s + g ≤ ↑(n+1 : ℕ)) ∧
        (-(↑(n+1 : ℕ) : ℤ) ≤ -s + g ∧ -s + g ≤ ↑(n+1 : ℕ)) := by
      have h' : s = 1 ∨ s = -1 := by simpa using hs
      omega
    have interval (n : ℕ) (x : ℤ) : Ball Z [(1 : ℤ),(-1 : ℤ)] n x ↔ -(n : ℤ) ≤ x ∧ x ≤ n := by
      constructor
      · suffices ∀ (r : ℕ) (y : Z.carrier), Ball Z [(1 : ℤ),(-1 : ℤ)] r y →
            -(r : ℤ) ≤ (y : ℤ) ∧ (y : ℤ) ≤ r from this n x
        intro r y h
        induction h with
        | @one n => change -(n : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ n; omega
        | @step_pos n s g hs _ ih => exact (advance n g s ih hs).1
        | @step_neg n s g hs _ ih => exact (advance n g s ih hs).2
      · induction n generalizing x with
        | zero =>
          intro h
          have : x = 0 := by omega
          subst x
          exact .one _
        | succ n ih =>
          intro h
          rcases lt_trichotomy x 0 with hx | hx | hx
          · rw [show x = -1 + (x+1) by omega]
            exact Ball.step_pos (s := (-1 : ℤ)) (by simp) (ih (x+1) (by omega))
          · subst x; exact .one _
          · rw [show x = 1 + (x-1) by omega]
            exact Ball.step_pos (s := (1 : ℤ)) (by simp) (ih (x-1) (by omega))
    refine ⟨Z, fun x => x, [(1 : ℤ),(-1 : ℤ)], fun _ _ h => h, fun z => ⟨z,rfl⟩,
      rfl, interval, ?_, ?_⟩
    · intro n
      refine ⟨(Finset.Icc (-(n : ℤ)) n).toList, Finset.nodup_toList _, ?_, ?_⟩
      · rw [Finset.length_toList, Int.card_Icc]; omega
      · intro x
        exact Finset.mem_toList.trans (Finset.mem_Icc.trans (interval n x).symm)
    · intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [pow_succ]
        nlinarith
