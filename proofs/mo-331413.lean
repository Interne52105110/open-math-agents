import OMAStatements.S_mo_331413
import Mathlib

/-!
Use cancellation to transport negatives through additive maps and check
the signs. A cone cycle gives a boundary in A by injectivity. Adjusting
its lift by a cycle from surjectivity gives a cone preimage. Conversely,
apply acyclicity to pairs with a zero component or a chosen boundary.
-/

open OMA.S_mo_331413 in
theorem OMA.solution : type_of% @OMA.S_mo_331413.main := by
  have az {A : Type} {p : A → A → A} {m : A → A} {z : A}
      (h : IsAbGroup A p m z) (x : A) : p x z = x :=
    (h.2.1 _ _).trans (h.2.2.1 _)
  have am {A : Type} {p : A → A → A} {m : A → A} {z : A}
      (h : IsAbGroup A p m z) (x : A) : p x (m x) = z :=
    (h.2.1 _ _).trans (h.2.2.2 _)
  have cancel {A : Type} {p : A → A → A} {m : A → A} {z : A}
      (h : IsAbGroup A p m z) (x y : A) : p x (p (m x) y) = y := by
    rw [← h.1, am h, h.2.2.1]
  have mn {A : Type} {p : A → A → A} {m : A → A} {z : A}
      (h : IsAbGroup A p m z) {x y : A} (e : p x y = z) : m x = y := by
    calc
      _ = p (m x) (p x y) := by rw [e, az h]
      _ = y := by rw [← h.1, h.2.2.2, h.2.2.1]
  have mm {A : Type} {p : A → A → A} {m : A → A} {z : A}
      (h : IsAbGroup A p m z) (x : A) : m (m x) = x := mn h (h.2.2.2 x)
  have mz {A : Type} {p : A → A → A} {m : A → A} {z : A}
      (h : IsAbGroup A p m z) : m z = z := mn h (az h z)
  have fz {A B : Type} {p : A → A → A} {m : A → A} {z : A}
      {q : B → B → B} {l : B → B} {w : B} {f : A → B}
      (h : IsAbGroup A p m z) (k : IsAbGroup B q l w) (g : IsAbHom p q f) :
      f z = w := by
    have e := g z z
    rw [az h] at e
    calc
      _ = q (l (f z)) (q (f z) (f z)) := by rw [← k.1, k.2.2.2, k.2.2.1]
      _ = w := by rw [← e, k.2.2.2]
  have fm {A B : Type} {p : A → A → A} {m : A → A} {z : A}
      {q : B → B → B} {l : B → B} {w : B} {f : A → B}
      (h : IsAbGroup A p m z) (k : IsAbGroup B q l w) (g : IsAbHom p q f) (x : A) :
      f (m x) = l (f x) := by
    symm
    apply mn k
    rw [← g, am h, fz h k g]
  have ac (G : Type) (z : G) : IsAcyclic (twoTermZero z) (twoTermDiff z id) := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    intro n x hx
    cases n with
    | zero => exact ⟨(), hx.symm⟩
    | succ n => exact ⟨(), rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨ac ℤ 0, ⟨(1 : ℤ), show (1 : ℤ) ≠ 0 by decide⟩, ⟨(1 : ℤ), show (1 : ℤ) ≠ 0 by decide⟩⟩,
    ⟨ac (Fin 2) 0, ?_, ⟨(1 : Fin 2), fun _ => show (0 : Fin 2) ≠ 1 by decide⟩,
      ⟨(1 : Fin 2), rfl, fun _ => show (0 : Fin 2) ≠ 1 by decide⟩⟩, ?_, ?_⟩
  · intro A p m z u v h hu hv uu vv uv
    constructor
    · intro x
      change p (u (p (u x) (v x))) (v (p (u x) (v x))) = z
      rw [hu, hv, uu, vv, h.2.2.1, az h, uv]
    · intro e x
      exact (congrArg (p (u x)) (e x)).trans (az h _)
  · intro C p m z u v h hu comm i j x
    unfold signAct
    by_cases e : i % 2 = 0
    · rw [if_neg (by omega : ¬ (i + 1) % 2 = 0), if_pos e,
        fm (h _ _) (h _ _) (hu i j), comm, (h i j).2.2.2]
    · rw [if_pos (by omega : (i + 1) % 2 = 0), if_neg e, comm, am (h i j)]
  · intro R N M T p m z a b dr dn dm n r t h bal right left deg x y w
    have ma (u v : T) : m (p u v) = p (m u) (m v) := by
      apply mn h
      rw [h.1, ← h.1 v, h.2.1 v (m u), h.1 (m u), am h, az h, am h]
    rw [right, left, deg, bal, bal, bal, h.1]
    unfold signAct
    split_ifs <;> try omega
    all_goals simp only [ma, mm h]
  · intro n x
    rcases n with _ | _ | n <;> rfl
  · intro A B p m z u q l w v f g s h k hom hs
    refine ⟨fun x => ⟨s 0 x, hom.1 x⟩, ?_⟩
    intro n x hx
    refine ⟨s (n+1) x, ?_⟩
    rw [hom.2, hx, fz (h n) (k _) (hs n), az (k _)]
  · intro A B p m z u q l w v f H K F
    obtain ⟨h, hu, uu⟩ := H
    obtain ⟨k, hv, vv⟩ := K
    obtain ⟨hf, comm⟩ := F
    have sq (n : ℕ) (a : A (n+1)) (b : B (n+2)) :
        q n (f n (m n (u n a))) (v n (q (n+1) (f (n+1) a) (v (n+1) b))) = w n := by
      rw [fm (h n) (k n) (hf n), comm, hv n, vv, az (k n), (k n).2.2.2]
    constructor
    · intro n x
      cases n with
      | zero => exact sq 0 x.1 x.2
      | succ n =>
        apply Prod.ext
        · change m n (u n (m (n+1) (u (n+1) x.1))) = z n
          rw [fm (h _) (h _) (hu n), uu, mm (h n)]
        · exact sq (n+1) x.1 x.2
    constructor
    · rintro ⟨i0, inj, s0, sur⟩
      constructor
      · intro b
        change B 0 at b
        obtain ⟨a, y, e⟩ := s0 b
        refine ⟨(a, y), ?_⟩
        change q 0 (f 0 a) (v 0 y) = b
        rw [← e, (k 0).2.1 b]
        exact cancel (k 0) _ _
      · intro n x hx
        change A n × B (n+1) at x
        have pair : ∃ t : A (n+1), x.1 = u n t ∧
            v n (q (n+1) (f (n+1) t) x.2) = w n := by
          have e : q n (f n x.1) (v n x.2) = w n := by
            cases n with
            | zero => exact hx
            | succ n => exact congrArg Prod.snd hx
          have bd : ∃ b : B (n+1), f n x.1 = v n b := by
            refine ⟨l _ x.2, ?_⟩
            rw [fm (k _) (k _) (hv n), ← mn (k n) e, mm (k n)]
          have pre : ∃ t : A (n+1), x.1 = u n t := by
            cases n with
            | zero => exact i0 _ bd
            | succ n =>
              have en : m n (u n x.1) = z n := congrArg Prod.fst hx
              refine inj n _ ?_ bd
              rw [← mm (h n) (u n x.1), en, mz (h n)]
          obtain ⟨t, ht⟩ := pre
          refine ⟨t, ht, ?_⟩
          rw [hv n, ← comm, ← ht, e]
        obtain ⟨t, ht, cycle⟩ := pair
        obtain ⟨a, b, ha, hb⟩ := sur n _ cycle
        refine ⟨(p _ a (m _ t), b), ?_⟩
        apply Prod.ext
        · change m n (u n (p _ a (m _ t))) = x.1
          rw [hu n, ha, (h n).2.2.1, fm (h _) (h _) (hu n), mm (h n), ht]
        · change q (n+1) (f (n+1) (p _ a (m _ t))) (v (n+1) b) = x.2
          have L := k (n+1)
          rw [← hb, hf _, fm (h _) L (hf _), L.2.1 _ (l _ (f _ a)),
            L.2.1 (f _ a), L.1, cancel L, ← L.1, L.2.2.2, L.2.2.1]
    · rintro ⟨base, lift⟩
      have pre (n : ℕ) (a : A n) (b : B (n+1))
          (e : coneDiff q m u v f n (a, b) = coneZero z w n) :
          ∃ t : A (n+1), a = u n t := by
        obtain ⟨y, hy⟩ := lift n (a, b) e
        change A (n+1) × B (n+2) at y
        have eq : m n (u n y.1) = a := congrArg Prod.fst hy
        refine ⟨m _ y.1, ?_⟩
        rw [fm (h _) (h _) (hu n), eq]
      have sub (n : ℕ) (b : B n) (y : A n × B (n+1))
          (e : q n (f n y.1) (v n y.2) = b) :
          q n b (l n (f n y.1)) = v n y.2 := by
        rw [← e, (k n).2.1 (f _ _), (k n).1, am (k n), az (k n)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro a ⟨b, hb⟩
        apply pre 0 a (l _ b)
        change q 0 (f 0 a) (v 0 (l 1 b)) = w 0
        rw [hb, fm (k _) (k _) (hv 0), am (k 0)]
      · rintro n a ha ⟨b, hb⟩
        apply pre (n+1) a (l _ b)
        apply Prod.ext
        · change m n (u n a) = z n
          rw [ha, mz (h n)]
        · change q (n+1) (f (n+1) a) (v (n+1) (l (n+2) b)) = w (n+1)
          rw [hb, fm (k _) (k _) (hv (n+1)), am (k _)]
      · intro b
        obtain ⟨y, hy⟩ := base b
        exact ⟨y.1, y.2, sub 0 b y hy⟩
      · intro n b hb
        have e : coneDiff q m u v f n (z n, b) = coneZero z w n := by
          have eq : q n (f n (z n)) (v n b) = w n := by
            rw [fz (h _) (k _) (hf n), (k n).2.2.1, hb]
          cases n with
          | zero => exact eq
          | succ n =>
            apply Prod.ext
            · change m n (u n (z (n+1))) = z n
              rw [fz (h _) (h _) (hu n), mz (h n)]
            · exact eq
        obtain ⟨y, hy⟩ := lift n (z n, b) e
        change A (n+1) × B (n+2) at y
        have eq : m n (u n y.1) = z n := congrArg Prod.fst hy
        refine ⟨y.1, y.2, ?_, sub (n+1) b y (congrArg Prod.snd hy)⟩
        rw [← mm (h n) (u n y.1), eq, mz (h n)]
