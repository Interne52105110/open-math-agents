import OMAStatements.S_mo_230621
import Mathlib

/-!
Key lemma: if a combination `L` is constant equal to `c` on a constructible set `A`, then
`∑ aᵢ χ(Wᵢ ∩ A) = c χ(A)`.  This is proved by induction on `L`, splitting `A` into
`A ∩ W` and `A \ W` and using finite additivity of `χ`.  A two-list version gives
well-definedness of Euler integration and of the pushforward.  Constructibility along a
stratification uses that exactly one stratum contains a given point.  Functoriality for
the composite is obtained by building, by induction on `L`, a combination on `Y` that
represents `f_* L` on the fibre of `g` and whose restricted integral is `h_* L`.
-/

open OMA.S_mo_230621 in
theorem OMA.solution : type_of% @OMA.S_mo_230621.main := by
  have evCons : ∀ (X : ConstructibleSpace) (a : Int) (W : X.CSet)
      (rest : List (Int × X.CSet)) (x : X.Pt),
      evalComb X ((a, W) :: rest) x = (if X.mem W x then a else 0) + evalComb X rest x :=
    fun _ _ _ _ _ => rfl
  have eiCons : ∀ (X : ConstructibleSpace) (a : Int) (W : X.CSet)
      (rest : List (Int × X.CSet)),
      eulerIntegral X ((a, W) :: rest) = a * X.chi W + eulerIntegral X rest :=
    fun _ _ _ _ => rfl
  have Rcons : ∀ (X : ConstructibleSpace) (a : Int) (W : X.CSet)
      (rest : List (Int × X.CSet)) (A : X.CSet),
      eulerIntegral X (((a, W) :: rest).map (fun q : Int × X.CSet => (q.1, X.inter q.2 A)))
        = a * X.chi (X.inter W A) +
          eulerIntegral X (rest.map (fun q : Int × X.CSet => (q.1, X.inter q.2 A))) :=
    fun _ _ _ _ _ => rfl
  have pfCons : ∀ (X Y : ConstructibleSpace) (f : Morphism X Y) (a : Int) (W : X.CSet)
      (rest : List (Int × X.CSet)) (p : Y.Pt),
      pushforwardComb f ((a, W) :: rest) p =
        a * X.chi (X.inter W (f.fiber p)) + pushforwardComb f rest p :=
    fun _ _ _ _ _ _ _ => rfl
  have sing : ∀ (X Y : ConstructibleSpace) (f : Morphism X Y) (W : X.CSet) (p : Y.Pt),
      pushforwardComb f [(1, W)] p = X.chi (X.inter W (f.fiber p)) := by
    intro X Y f W p
    show 1 * X.chi (X.inter W (f.fiber p)) + 0 = _
    ring
  have pfR : ∀ (X Y : ConstructibleSpace) (f : Morphism X Y) (L : List (Int × X.CSet))
      (p : Y.Pt), pushforwardComb f L p =
        eulerIntegral X (L.map (fun q : Int × X.CSet => (q.1, X.inter q.2 (f.fiber p)))) := by
    intro X Y f L p
    induction L with
    | nil => rfl
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      rw [pfCons, Rcons, ih]
  have Rsplit : ∀ (X : ConstructibleSpace) (L : List (Int × X.CSet)) (A B : X.CSet),
      eulerIntegral X (L.map (fun q : Int × X.CSet => (q.1, X.inter q.2 A))) =
        eulerIntegral X (L.map (fun q : Int × X.CSet => (q.1, X.inter q.2 (X.inter A B)))) +
        eulerIntegral X (L.map (fun q : Int × X.CSet => (q.1, X.inter q.2 (X.diff A B)))) := by
    intro X L
    induction L with
    | nil =>
      intro A B
      rfl
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      intro A B
      have e := X.chi_split (X.inter W A) B
      have e1 : X.chi (X.inter (X.inter W A) B) = X.chi (X.inter W (X.inter A B)) :=
        X.chi_ext _ _ (fun x => by simp only [X.mem_inter, Bool.and_assoc])
      have e2 : X.chi (X.diff (X.inter W A) B) = X.chi (X.inter W (X.diff A B)) :=
        X.chi_ext _ _ (fun x => by simp only [X.mem_inter, X.mem_diff, Bool.and_assoc])
      rw [Rcons, Rcons, Rcons, ih A B]
      linear_combination a * e + a * e1 + a * e2
  have K : ∀ (X : ConstructibleSpace) (L : List (Int × X.CSet)) (A : X.CSet) (c : Int),
      (∀ x, X.mem A x = true → evalComb X L x = c) →
      eulerIntegral X (L.map (fun q : Int × X.CSet => (q.1, X.inter q.2 A))) = c * X.chi A := by
    intro X L
    induction L with
    | nil =>
      intro A c h
      show (0 : ℤ) = c * X.chi A
      by_cases hc : c = 0
      · rw [hc, zero_mul]
      · have hA : ∀ x, X.mem A x = false := by
          intro x
          cases hm : X.mem A x with
          | false => rfl
          | true => exact absurd (h x hm).symm hc
        rw [X.chi_empty_of_forall_false A hA, mul_zero]
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      intro A c h
      have h1 : ∀ x, X.mem (X.inter A W) x = true → evalComb X rest x = c - a := by
        intro x hx
        rw [X.mem_inter, Bool.and_eq_true] at hx
        have e := h x hx.1
        rw [evCons, if_pos hx.2] at e
        linarith
      have h2 : ∀ x, X.mem (X.diff A W) x = true → evalComb X rest x = c := by
        intro x hx
        rw [X.mem_diff, Bool.and_eq_true] at hx
        have hW : ¬ X.mem W x = true := by
          intro hW
          rw [hW] at hx
          exact absurd hx.2 (by decide)
        have e := h x hx.1
        rw [evCons, if_neg hW, zero_add] at e
        exact e
      have i1 := ih (X.inter A W) (c - a) h1
      have i2 := ih (X.diff A W) c h2
      have sp := Rsplit X rest A W
      have e0 : X.chi (X.inter W A) = X.chi (X.inter A W) :=
        X.chi_ext _ _ (fun x =>
          (X.mem_inter W A x).trans ((Bool.and_comm _ _).trans (X.mem_inter A W x).symm))
      have e1 := X.chi_split A W
      rw [Rcons]
      linear_combination sp + i1 + i2 + a * e0 - c * e1
  have K2 : ∀ (X : ConstructibleSpace) (L₁ L₂ : List (Int × X.CSet)) (A : X.CSet) (c : Int),
      (∀ x, X.mem A x = true → evalComb X L₁ x = evalComb X L₂ x + c) →
      eulerIntegral X (L₁.map (fun q : Int × X.CSet => (q.1, X.inter q.2 A))) =
        eulerIntegral X (L₂.map (fun q : Int × X.CSet => (q.1, X.inter q.2 A))) +
          c * X.chi A := by
    intro X L₁
    induction L₁ with
    | nil =>
      intro L₂ A c h
      have k := K X L₂ A (-c) (fun x hx => by
        have e : (0 : ℤ) = evalComb X L₂ x + c := h x hx
        linarith)
      rw [k]
      show (0 : ℤ) = -c * X.chi A + c * X.chi A
      ring
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      intro L₂ A c h
      have h1 : ∀ x, X.mem (X.inter A W) x = true →
          evalComb X rest x = evalComb X L₂ x + (c - a) := by
        intro x hx
        rw [X.mem_inter, Bool.and_eq_true] at hx
        have e := h x hx.1
        rw [evCons, if_pos hx.2] at e
        linarith
      have h2 : ∀ x, X.mem (X.diff A W) x = true →
          evalComb X rest x = evalComb X L₂ x + c := by
        intro x hx
        rw [X.mem_diff, Bool.and_eq_true] at hx
        have hW : ¬ X.mem W x = true := by
          intro hW
          rw [hW] at hx
          exact absurd hx.2 (by decide)
        have e := h x hx.1
        rw [evCons, if_neg hW, zero_add] at e
        exact e
      have i1 := ih L₂ (X.inter A W) (c - a) h1
      have i2 := ih L₂ (X.diff A W) c h2
      have sp := Rsplit X rest A W
      have sp2 := Rsplit X L₂ A W
      have e0 : X.chi (X.inter W A) = X.chi (X.inter A W) :=
        X.chi_ext _ _ (fun x =>
          (X.mem_inter W A x).trans ((Bool.and_comm _ _).trans (X.mem_inter A W x).symm))
      have e1 := X.chi_split A W
      rw [Rcons]
      linear_combination sp + i1 + i2 - sp2 + a * e0 - c * e1
  have Runiv : ∀ (X : ConstructibleSpace) (L : List (Int × X.CSet)),
      eulerIntegral X (L.map (fun q : Int × X.CSet => (q.1, X.inter q.2 X.univ))) =
        eulerIntegral X L := by
    intro X L
    induction L with
    | nil => rfl
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      rw [Rcons, eiCons, ih, X.chi_ext (X.inter W X.univ) W
        (fun x => by rw [X.mem_inter, X.mem_univ, Bool.and_true])]
  have Rapp : ∀ (X : ConstructibleSpace) (L M : List (Int × X.CSet)) (A : X.CSet),
      eulerIntegral X ((L ++ M).map (fun q : Int × X.CSet => (q.1, X.inter q.2 A))) =
        eulerIntegral X (L.map (fun q : Int × X.CSet => (q.1, X.inter q.2 A))) +
        eulerIntegral X (M.map (fun q : Int × X.CSet => (q.1, X.inter q.2 A))) := by
    intro X L M A
    induction L with
    | nil => exact (zero_add _).symm
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      rw [List.cons_append, Rcons, Rcons, ih]
      ring
  have evApp : ∀ (X : ConstructibleSpace) (L M : List (Int × X.CSet)) (x : X.Pt),
      evalComb X (L ++ M) x = evalComb X L x + evalComb X M x := by
    intro X L M x
    induction L with
    | nil => exact (zero_add _).symm
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      rw [List.cons_append, evCons, evCons, ih]
      ring
  have evScale : ∀ (X : ConstructibleSpace) (b : Int) (L : List (Int × X.CSet)) (x : X.Pt),
      evalComb X (L.map (fun q : Int × X.CSet => (b * q.1, q.2))) x = b * evalComb X L x := by
    intro X b L x
    induction L with
    | nil =>
      show (0 : ℤ) = b * 0
      rw [mul_zero]
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      show (if X.mem W x then b * a else 0) +
          evalComb X (rest.map (fun q : Int × X.CSet => (b * q.1, q.2))) x =
        b * ((if X.mem W x then a else 0) + evalComb X rest x)
      rw [ih]
      by_cases hW : X.mem W x = true
      · rw [if_pos hW, if_pos hW]
        ring
      · rw [if_neg hW, if_neg hW]
        ring
  have Zl : ∀ (Y : ConstructibleSpace) (c : Y.CSet → Int) (p : Y.Pt) (t : List Y.CSet),
      (∀ S ∈ t, Y.mem S p = false) →
      evalComb Y (t.map (fun S => (c S, S))) p = 0 := by
    intro Y c p t
    induction t with
    | nil =>
      intro _
      rfl
    | cons S t ih =>
      intro h
      have hf := h S (List.mem_cons.mpr (Or.inl rfl))
      rw [List.map_cons, evCons, if_neg (fun h' => Bool.false_ne_true (hf.symm.trans h')),
        zero_add]
      exact ih (fun S' hS' => h S' (List.mem_cons_of_mem _ hS'))
  have D : ∀ (Y : ConstructibleSpace) (c : Y.CSet → Int) (p : Y.Pt) (v : Int)
      (l : List Y.CSet),
      (∀ S ∈ l, Y.mem S p = true → c S = v) →
      (∃ S ∈ l, Y.mem S p = true) →
      (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j →
        Y.mem (l[i]'hi) p = true → Y.mem (l[j]'hj) p = false) →
      evalComb Y (l.map (fun S => (c S, S))) p = v := by
    intro Y c p v l
    induction l with
    | nil =>
      intro _ hex _
      obtain ⟨S, hS, -⟩ := hex
      cases hS
    | cons S t ih =>
      intro hc hex hd
      rw [List.map_cons, evCons]
      by_cases hS : Y.mem S p = true
      · have hz : ∀ S' ∈ t, Y.mem S' p = false := by
          intro S' hS'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS'
          exact hd 0 (i + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hi) (by omega) hS
        rw [if_pos hS, Zl Y c p t hz, add_zero]
        exact hc S (List.mem_cons.mpr (Or.inl rfl)) hS
      · rw [if_neg hS, zero_add]
        refine ih (fun S' hS' => hc S' (List.mem_cons_of_mem _ hS')) ?_ ?_
        · obtain ⟨S', hS', hp⟩ := hex
          rcases List.mem_cons.mp hS' with rfl | h
          · exact absurd hp hS
          · exact ⟨S', h, hp⟩
        · intro i j hi hj hij
          exact hd (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
  have T : ∀ (Y : ConstructibleSpace) (c : Y.CSet → Int) (b : Int) (A : Y.CSet)
      (l : List Y.CSet),
      (∀ S ∈ l, ∀ y, Y.mem S y = true → Y.mem A y = true) →
      eulerIntegral Y ((l.map (fun S => (b * c S, S))).map
          (fun q : Int × Y.CSet => (q.1, Y.inter q.2 A))) =
        b * eulerIntegral Y (l.map (fun S => (c S, S))) := by
    intro Y c b A l
    induction l with
    | nil =>
      intro _
      show (0 : ℤ) = b * 0
      rw [mul_zero]
    | cons S t ih =>
      intro hsub
      show b * c S * Y.chi (Y.inter S A) +
          eulerIntegral Y ((t.map (fun S => (b * c S, S))).map
            (fun q : Int × Y.CSet => (q.1, Y.inter q.2 A))) =
        b * (c S * Y.chi S + eulerIntegral Y (t.map (fun S => (c S, S))))
      rw [ih (fun S' hS' => hsub S' (List.mem_cons_of_mem _ hS')),
        Y.chi_ext (Y.inter S A) S (fun y => by
          rw [Y.mem_inter]
          cases hS : Y.mem S y with
          | false => rfl
          | true => exact hsub S (List.mem_cons.mpr (Or.inl rfl)) y hS)]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X L₁ L₂ h
    have k := K2 X L₁ L₂ X.univ 0 (fun x _ => (h x).trans (add_zero _).symm)
    rw [Runiv, Runiv] at k
    linarith
  · intro X Y f
    refine ⟨fun L₁ L₂ h p => ?_, fun L₁ L₂ p => ?_, fun W p => sing X Y f W p⟩
    · have k := K2 X L₁ L₂ (f.fiber p) 0 (fun x _ => (h x).trans (add_zero _).symm)
      rw [pfR, pfR]
      linarith
    · rw [pfR, pfR, pfR]
      exact Rapp X L₁ L₂ (f.fiber p)
  · intro X Y f W st c hyp
    refine ⟨st.strata.map (fun S => (c S, S)), fun p => ?_⟩
    rw [sing]
    exact D Y c p _ st.strata (fun S hS hp => (hyp S hS p hp).symm)
      (st.cover p (Y.mem_univ p)) (fun i j hi hj hij => st.disjoint i j hi hj hij p)
  · intro X Y f hW L
    induction L with
    | nil => exact ⟨[], fun p => rfl⟩
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      obtain ⟨L1, h1⟩ := hW W
      obtain ⟨L2, h2⟩ := ih
      refine ⟨L1.map (fun q : Int × Y.CSet => (a * q.1, q.2)) ++ L2, fun p => ?_⟩
      rw [evApp, evScale, h1, h2, sing, pfCons]
  · intro X Y f Φ h0 hc hs L
    induction L with
    | nil =>
      intro p
      exact h0 p
    | cons q rest ih =>
      obtain ⟨a, W⟩ := q
      intro p
      rw [hc, hs, ih, pfCons]
  · intro X idM hid hchi L x
    rw [pfR]
    have k := K X L (idM.fiber x) (evalComb X L x) (fun y hy => by
      have e : y = x := (hid y).symm.trans ((idM.mem_fiber x y).mp hy)
      rw [e])
    rw [k, hchi, mul_one]
  · intro X Y Z f g hm L z Lf hLf hW
    have J : ∀ L' : List (Int × X.CSet), ∃ N : List (Int × Y.CSet),
        (∀ y, Y.mem (g.fiber z) y = true → evalComb Y N y = pushforwardComb f L' y) ∧
        pushforwardComb hm L' z =
          eulerIntegral Y (N.map (fun q : Int × Y.CSet => (q.1, Y.inter q.2 (g.fiber z)))) := by
      intro L'
      induction L' with
      | nil => exact ⟨[], fun y _ => rfl, rfl⟩
      | cons q rest ih =>
        obtain ⟨a, W⟩ := q
        obtain ⟨N', hN1, hN2⟩ := ih
        obtain ⟨st, c, hc, hE⟩ := hW W
        refine ⟨st.strata.map (fun S => (a * c S, S)) ++ N', fun y hy => ?_, ?_⟩
        · have d := D Y (fun S => a * c S) y (a * X.chi (X.inter W (f.fiber y))) st.strata
            (fun S hS hp => congrArg (fun t => a * t) (hc S hS y hp).symm)
            (st.cover y hy) (fun i j hi hj hij => st.disjoint i j hi hj hij y)
          rw [evApp, d, hN1 y hy, pfCons]
        · rw [pfCons, hN2, Rapp, T Y c a (g.fiber z) st.strata st.subset, hE]
    obtain ⟨N, hN1, hN2⟩ := J L
    have k := K2 Y N Lf (g.fiber z) 0
      (fun y hy => ((hN1 y hy).trans (hLf y).symm).trans (add_zero _).symm)
    rw [hN2, pfR]
    linarith
