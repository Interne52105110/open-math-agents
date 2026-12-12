import OMAStatements.S_mo_103761
import Mathlib

/-!
Part 1: `k ↦ iterFn f k x` is strictly increasing when `f x > x` for `x ≥ 1`, which gives growth
and successor domination without any monotonicity of `fgh α`. Part 2: each step changes at most
one cell, so the number of ones grows by at most one per step; `composePrefix M m` writes
`unaryTape m` in `m` steps and then simulates `M` step by step. Part 3: explicit runs of the
machines; for `tmF1` an induction on the remaining input with the loop invariant
`⟨0^c, 1, 1^a ++ S⟩`, `S = []` or `S = 0 :: 1^(2b)`.
-/

open OMA.S_mo_103761 in
theorem OMA.solution : type_of% @OMA.S_mo_103761.main := by
  -- Part 1 helpers
  have hit0 : ∀ k x, iterFn (fgh TreeOrd.zero) k x = x + k := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      show fgh TreeOrd.zero (iterFn (fgh TreeOrd.zero) k x) = x + (k + 1)
      rw [ih]
      rfl
  have h2 : ∀ n, fgh (ordNat 1) n = 2 * n := by
    intro n
    show iterFn (fgh TreeOrd.zero) n n = 2 * n
    rw [hit0]
    omega
  have hit1 : ∀ k x, iterFn (fgh (ordNat 1)) k x = 2 ^ k * x := by
    intro k x
    induction k with
    | zero =>
      show x = 2 ^ 0 * x
      rw [pow_zero, one_mul]
    | succ k ih =>
      show fgh (ordNat 1) (iterFn (fgh (ordNat 1)) k x) = 2 ^ (k + 1) * x
      rw [ih, h2]
      ring
  have h3 : ∀ n, fgh (ordNat 2) n = 2 ^ n * n := by
    intro n
    show iterFn (fgh (ordNat 1)) n n = 2 ^ n * n
    exact hit1 n n
  have hiterGe : ∀ f : ℕ → ℕ, (∀ x, 1 ≤ x → x < f x) → ∀ k x, 1 ≤ x → x + k ≤ iterFn f k x := by
    intro f hf k x hx
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      have := hf (iterFn f k x) (by omega)
      show x + (k + 1) ≤ f (iterFn f k x)
      omega
  have hiterStep : ∀ f : ℕ → ℕ, (∀ x, 1 ≤ x → x < f x) → ∀ k x, 1 ≤ x →
      iterFn f k x < iterFn f (k + 1) x :=
    fun f hf k x hx => hf _ (by have := hiterGe f hf k x hx; omega)
  have hiterMono : ∀ f : ℕ → ℕ, (∀ x, 1 ≤ x → x < f x) → ∀ x, 1 ≤ x → ∀ j d,
      iterFn f j x ≤ iterFn f (j + d) x := by
    intro f hf x hx j d
    induction d with
    | zero => exact le_refl _
    | succ d ih => exact le_trans ih (le_of_lt (hiterStep f hf (j + d) x hx))
  have hgrow : ∀ α n, 1 ≤ n → n < fgh α n := by
    intro α
    induction α with
    | zero =>
      intro n _
      show n < n + 1
      omega
    | succ a ih =>
      intro n hn
      show n < iterFn (fgh a) n n
      have := hiterGe (fgh a) ih n n hn
      omega
    | lim g ih =>
      intro n hn
      exact ih n n hn
  have hdom : ∀ α n, 1 ≤ n → fgh α n ≤ fgh (.succ α) n := by
    intro α n hn
    show fgh α n ≤ iterFn (fgh α) n n
    have := hiterMono (fgh α) (hgrow α) n hn 1 (n - 1)
    rw [show 1 + (n - 1) = n by omega] at this
    exact this
  have hdom' : ∀ α n, 2 ≤ n → fgh α n < fgh (.succ α) n := by
    intro α n hn
    show fgh α n < iterFn (fgh α) n n
    have h1 := hiterStep (fgh α) (hgrow α) 1 n (by omega)
    have h2' := hiterMono (fgh α) (hgrow α) n (by omega) 2 (n - 2)
    rw [show 2 + (n - 2) = n by omega] at h2'
    exact lt_of_lt_of_le h1 h2'
  have hP1 : part1_fgh_growth :=
    ⟨fun _ => rfl, h2, h3, fun _ => rfl, hgrow, hdom, hdom',
      fun n hn => ⟨hgrow _ n hn, hgrow _ n hn⟩⟩
  -- counting ones
  obtain ⟨v, hv0, hv1, hLc, hT⟩ : ∃ v : Bool → ℕ, v false = 0 ∧ v true = 1 ∧
      (∀ b xs, listOnes (b :: xs) = listOnes xs + v b) ∧
      (∀ l c r, tapeOnes ⟨l, c, r⟩ = listOnes l + v c + listOnes r) :=
    ⟨fun b => if b then 1 else 0, rfl, rfl, fun b xs => by cases b <;> rfl, fun _ _ _ => rfl⟩
  have hvle : ∀ b, v b ≤ 1 := by
    intro b
    cases b <;> omega
  have hrept : ∀ k, listOnes (List.replicate k true) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, hLc]
      omega
  have hrepf : ∀ k, listOnes (List.replicate k false) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, hLc]
      omega
  have honesL : ∀ l c r, tapeOnes (moveLeft ⟨l, c, r⟩) = tapeOnes ⟨l, c, r⟩ := by
    intro l c r
    cases l with
    | nil =>
      show tapeOnes ⟨[], false, c :: r⟩ = tapeOnes ⟨[], c, r⟩
      rw [hT, hT, hLc, hv0]
      omega
    | cons b bs =>
      show tapeOnes ⟨bs, b, c :: r⟩ = tapeOnes ⟨b :: bs, c, r⟩
      rw [hT, hT, hLc, hLc]
      omega
  have honesR : ∀ l c r, tapeOnes (moveRight ⟨l, c, r⟩) = tapeOnes ⟨l, c, r⟩ := by
    intro l c r
    cases r with
    | nil =>
      show tapeOnes ⟨c :: l, false, []⟩ = tapeOnes ⟨l, c, []⟩
      rw [hT, hT, hLc, hv0]
      omega
    | cons b bs =>
      show tapeOnes ⟨c :: l, b, bs⟩ = tapeOnes ⟨l, c, b :: bs⟩
      rw [hT, hT, hLc, hLc]
      omega
  have honesW : ∀ l c r b, tapeOnes ⟨l, b, r⟩ ≤ tapeOnes ⟨l, c, r⟩ + 1 := by
    intro l c r b
    rw [hT, hT]
    have := hvle b
    omega
  have hstepOnes : ∀ (tape : Tape) (w : Bool) (d : Dir),
      tapeOnes (writeAndMove tape w d) ≤ tapeOnes tape + 1 := by
    intro tape w d
    obtain ⟨l, c, r⟩ := tape
    cases d
    · show tapeOnes (moveLeft ⟨l, w, r⟩) ≤ _
      rw [honesL]
      exact honesW l c r w
    · show tapeOnes (moveRight ⟨l, w, r⟩) ≤ _
      rw [honesR]
      exact honesW l c r w
  -- generic step lemmas
  have hstep : ∀ (M : TM) (t : ℕ) (c c' : Config M) (out : Tape),
      step M c = some c' → haltsAt M t c' out → haltsAt M (t + 1) c out := by
    intro M t c c' out h1 h2'
    simp only [haltsAt, h1]
    exact h2'
  have hstepT : ∀ (M : TM) (q q' : Fin M.states) (tape : Tape) (w : Bool) (d : Dir),
      M.trans q tape.cur = some (q', w, d) → step M ⟨q, tape⟩ = some ⟨q', writeAndMove tape w d⟩ := by
    intro M q q' tape w d h
    simp only [step, h]
  have haltsOnes : ∀ (M : TM) (t : ℕ) (q : Fin M.states) (tape out : Tape),
      haltsAt M t ⟨q, tape⟩ out → tapeOnes out ≤ tapeOnes tape + t := by
    intro M t
    induction t with
    | zero =>
      intro q tape out h
      obtain ⟨_, h2'⟩ := h
      rw [h2']
      exact Nat.le_add_right _ _
    | succ t ih =>
      intro q tape out h
      rcases htr : M.trans q tape.cur with _ | ⟨q', w, d⟩
      · have hs : step M ⟨q, tape⟩ = none := by simp only [step, htr]
        simp only [haltsAt, hs] at h
      · have hs : step M ⟨q, tape⟩ = some ⟨q', writeAndMove tape w d⟩ := by simp only [step, htr]
        simp only [haltsAt, hs] at h
        have h1 := ih q' _ out h
        have h2' := hstepOnes tape w d
        omega
  -- Part 2
  have hstepC : ∀ (M : TM) (m qv : ℕ) (hq : qv < M.states) (tape : Tape) (q' : Fin M.states)
      (w : Bool) (d : Dir), M.trans ⟨qv, hq⟩ tape.cur = some (q', w, d) →
      step (composePrefix M m) ⟨⟨qv, Nat.lt_of_lt_of_le hq (Nat.le_add_right M.states m)⟩, tape⟩ =
        some ⟨⟨q'.val, Nat.lt_of_lt_of_le q'.isLt (Nat.le_add_right M.states m)⟩,
          writeAndMove tape w d⟩ := by
    intro M m qv hq tape q' w d h
    simp only [step, composePrefix, dif_pos hq, h]
  have hsim : ∀ (M : TM) (m t qv : ℕ) (hq : qv < M.states) (tape out : Tape),
      haltsAt M t ⟨⟨qv, hq⟩, tape⟩ out →
      haltsAt (composePrefix M m) t
        ⟨⟨qv, Nat.lt_of_lt_of_le hq (Nat.le_add_right M.states m)⟩, tape⟩ out := by
    intro M m t
    induction t with
    | zero =>
      intro qv hq tape out h
      obtain ⟨h1, h2'⟩ := h
      change M.trans ⟨qv, hq⟩ tape.cur = none at h1
      refine ⟨?_, h2'⟩
      simp only [composePrefix, dif_pos hq, h1]
    | succ t ih =>
      intro qv hq tape out h
      rcases htr : M.trans ⟨qv, hq⟩ tape.cur with _ | ⟨q', w, d⟩
      · have hs : step M ⟨⟨qv, hq⟩, tape⟩ = none := by simp only [step, htr]
        simp only [haltsAt, hs] at h
      · have hs : step M ⟨⟨qv, hq⟩, tape⟩ = some ⟨q', writeAndMove tape w d⟩ := by
          simp only [step, htr]
        simp only [haltsAt, hs] at h
        exact hstep _ _ _ _ _ (hstepC M m qv hq tape q' w d htr) (ih q'.val q'.isLt _ out h)
  have hloop : ∀ (M : TM) (m t : ℕ) (out : Tape), haltsAt M t ⟨M.start, unaryTape m⟩ out →
      ∀ j i (hi : M.states + i < M.states + m), i + j + 1 = m →
      haltsAt (composePrefix M m) (t + (j + 1)) ⟨⟨M.states + i, hi⟩, unaryTape i⟩ out := by
    intro M m t out h j
    induction j with
    | zero =>
      intro i hi hij
      have h1 : ¬ (M.states + i < M.states) := by omega
      have h2' : ¬ (M.states + i + 1 < M.states + m) := by omega
      have hs : step (composePrefix M m) ⟨⟨M.states + i, hi⟩, unaryTape i⟩ =
          some ⟨⟨M.start.val, Nat.lt_of_lt_of_le M.start.isLt (Nat.le_add_right M.states m)⟩,
            unaryTape m⟩ := by
        have hm : m = i + 1 := by omega
        subst hm
        simp only [step, composePrefix, dif_neg h1, dif_neg h2']
        rfl
      exact hstep _ _ _ _ _ hs (hsim M m t M.start.val M.start.isLt (unaryTape m) out h)
    | succ j ih =>
      intro i hi hij
      have h1 : ¬ (M.states + i < M.states) := by omega
      have hn : M.states + i + 1 < M.states + m := by omega
      have hs : step (composePrefix M m) ⟨⟨M.states + i, hi⟩, unaryTape i⟩ =
          some ⟨⟨M.states + i + 1, hn⟩, unaryTape (i + 1)⟩ := by
        simp only [step, composePrefix, dif_neg h1, dif_pos hn]
        rfl
      exact hstep _ _ _ _ _ hs (ih (i + 1) hn (by omega))
  have hpre : ∀ (M : TM) (m t : ℕ) (out : Tape), haltsAt M t ⟨M.start, unaryTape m⟩ out →
      haltsAt (composePrefix M m) (t + m) ⟨(composePrefix M m).start, blankTape⟩ out := by
    intro M m t out h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hsim M 0 t M.start.val M.start.isLt _ out h
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact hloop M (j + 1) t out h j 0 (by omega) (by omega)
  have hP2 : part2_tm_bb_bridge := by
    refine ⟨fun M t out h => ?_, fun α M hM m => ?_⟩
    · have := haltsOnes M t M.start blankTape out h
      have h0 : tapeOnes blankTape = 0 := rfl
      omega
    · obtain ⟨t, out, h, hones⟩ := hM m
      have hc := hpre M m t out h
      have hle := haltsOnes M t M.start (unaryTape m) out h
      have hu : tapeOnes (unaryTape m) = m := by
        show tapeOnes ⟨[], false, List.replicate m true⟩ = m
        rw [hT, hrept, hv0]
        have hl : listOnes [] = 0 := rfl
        omega
      refine ⟨rfl, ⟨t + m, out, hc, hones, by omega⟩, fun B hB => ?_, fun B hB => ?_⟩
      · have := hB (composePrefix M m) rfl (t + m) out hc
        omega
      · have := hB (composePrefix M m) rfl (t + m) out hc
        omega
  -- Part 3
  have hF0 : tmComputes tmF0 (fgh (ordNat 0)) := by
    intro n
    refine ⟨1, moveRight ⟨[], true, List.replicate n true⟩,
      hstep _ _ _ _ _ (hstepT _ _ _ _ true Dir.R rfl) ⟨rfl, rfl⟩, ?_⟩
    rw [honesR, hT, hrept, hv1]
    have hl : listOnes [] = 0 := rfl
    have hf : fgh (ordNat 0) n = n + 1 := rfl
    omega
  have hcons : ∀ (l : List Bool) (y : Bool) (l2 : List Bool), ∃ x L, x :: L = l ++ y :: l2 := by
    intro l y l2
    cases l with
    | nil => exact ⟨y, l2, rfl⟩
    | cons z zs => exact ⟨z, zs ++ y :: l2, rfl⟩
  have hrc : ∀ (k : ℕ) (X : List Bool),
      true :: (List.replicate k true ++ X) = List.replicate k true ++ true :: X := by
    intro k X
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (List.cons true) ih
  have hskipR : ∀ (M : TM) (s : Fin M.states), M.trans s true = some (s, true, Dir.R) →
      ∀ (k : ℕ) (x : Bool) (L R : List Bool) (x' : Bool) (L' : List Bool) (t : ℕ) (out : Tape),
      x' :: L' = List.replicate k true ++ x :: L →
      haltsAt M t ⟨s, moveRight ⟨L', x', R⟩⟩ out →
      haltsAt M (t + k) ⟨s, moveRight ⟨L, x, List.replicate k true ++ R⟩⟩ out := by
    intro M s hs k
    induction k with
    | zero =>
      intro x L R x' L' t out heq h
      rw [List.replicate_zero, List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact h
    | succ k ih =>
      intro x L R x' L' t out heq h
      have h1 := ih true (x :: L) R x' L' t out (heq.trans (hrc k (x :: L))) h
      exact hstep M (t + k) _ _ out
        (hstepT M s s ⟨x :: L, true, List.replicate k true ++ R⟩ true Dir.R hs) h1
  have hskipL : ∀ (M : TM) (s : Fin M.states), M.trans s true = some (s, true, Dir.L) →
      ∀ (k : ℕ) (x : Bool) (R L : List Bool) (x' : Bool) (R' : List Bool) (t : ℕ) (out : Tape),
      x' :: R' = List.replicate k true ++ x :: R →
      haltsAt M t ⟨s, moveLeft ⟨L, x', R'⟩⟩ out →
      haltsAt M (t + k) ⟨s, moveLeft ⟨List.replicate k true ++ L, x, R⟩⟩ out := by
    intro M s hs k
    induction k with
    | zero =>
      intro x R L x' R' t out heq h
      rw [List.replicate_zero, List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact h
    | succ k ih =>
      intro x R L x' R' t out heq h
      have h1 := ih true (x :: R) L x' R' t out (heq.trans (hrc k (x :: R))) h
      exact hstep M (t + k) _ _ out
        (hstepT M s s ⟨List.replicate k true ++ L, true, x :: R⟩ true Dir.L hs) h1
  have hphase : ∀ (a c b : ℕ) (S : List Bool),
      (S = [] ∧ b = 0 ∨ S = false :: List.replicate (2 * b) true) →
      ∀ (t : ℕ) (out : Tape),
      haltsAt tmF1 t ⟨⟨6, by decide⟩, moveLeft ⟨List.replicate a true ++ false :: List.replicate c false,
        false, List.replicate (2 * b + 2) true⟩⟩ out →
      ∃ t', haltsAt tmF1 t' ⟨⟨1, by decide⟩, ⟨List.replicate c false, true,
        List.replicate a true ++ S⟩⟩ out := by
    intro a c b S hS t out h
    obtain ⟨x', L', hxL⟩ := hcons (List.replicate a true) false (List.replicate c false)
    rw [← hxL] at h
    have e5 : true :: List.replicate (2 * b + 1) true = List.replicate (2 * b + 1) true ++ [true] := by
      have := hrc (2 * b + 1) []
      rwa [List.append_nil] at this
    have h0 : haltsAt tmF1 (t + 1) ⟨⟨5, by decide⟩, moveLeft ⟨false :: x' :: L', true,
        List.replicate (2 * b + 1) true⟩⟩ out :=
      hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.L rfl) h
    have h1 := hskipL tmF1 ⟨5, by decide⟩ rfl (2 * b + 1) true [] (false :: x' :: L') true
      (List.replicate (2 * b + 1) true) (t + 1) out e5 h0
    obtain ⟨_, h2'⟩ : ∃ T, haltsAt tmF1 T ⟨⟨4, by decide⟩,
        ⟨true :: (List.replicate (2 * b) true ++ false :: x' :: L'), false, []⟩⟩ out :=
      ⟨_, hstep _ _ _ _ _ (hstepT _ _ _ _ true Dir.L rfl) h1⟩
    obtain ⟨_, h3'⟩ : ∃ T, haltsAt tmF1 T ⟨⟨3, by decide⟩,
        ⟨List.replicate (2 * b) true ++ false :: x' :: L', false, []⟩⟩ out :=
      ⟨_, hstep _ _ _ _ _ (hstepT _ _ _ _ true Dir.R rfl) h2'⟩
    rcases hS with ⟨rfl, rfl⟩ | rfl
    · obtain ⟨_, h4⟩ : ∃ T, haltsAt tmF1 T ⟨⟨2, by decide⟩, moveRight ⟨L', x', []⟩⟩ out :=
        ⟨_, hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.R rfl) h3'⟩
      have h5 := hskipR tmF1 ⟨2, by decide⟩ rfl a false (List.replicate c false) [] x' L' _ out
        hxL h4
      exact ⟨_, hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.R rfl) h5⟩
    · obtain ⟨x3, L3, hZ⟩ := hcons (List.replicate (2 * b) true) false (x' :: L')
      rw [← hZ] at h3'
      have h7 := hskipR tmF1 ⟨3, by decide⟩ rfl (2 * b) false (x' :: L') [] x3 L3 _ out hZ h3'
      rw [List.append_nil] at h7
      obtain ⟨_, h8⟩ : ∃ T, haltsAt tmF1 T ⟨⟨2, by decide⟩,
          moveRight ⟨L', x', false :: List.replicate (2 * b) true⟩⟩ out :=
        ⟨_, hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.R rfl) h7⟩
      have h9 := hskipR tmF1 ⟨2, by decide⟩ rfl a false (List.replicate c false) _ x' L' _ out
        hxL h8
      exact ⟨_, hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.R rfl) h9⟩
  have hmain : ∀ a c b (S : List Bool), (S = [] ∧ b = 0 ∨ S = false :: List.replicate (2 * b) true) →
      ∃ t out, haltsAt tmF1 t ⟨⟨1, by decide⟩, ⟨List.replicate c false, true,
        List.replicate a true ++ S⟩⟩ out ∧ tapeOnes out = 2 * (a + 1 + b) := by
    intro a
    induction a with
    | zero =>
      intro c b S hS
      have hh : haltsAt tmF1 1 ⟨⟨6, by decide⟩, moveLeft ⟨List.replicate 0 true ++ false ::
          List.replicate c false, false, List.replicate (2 * b + 2) true⟩⟩
          ⟨false :: List.replicate c false, false, List.replicate (2 * b + 2) true⟩ :=
        hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.R rfl) ⟨rfl, rfl⟩
      obtain ⟨t', ht'⟩ := hphase 0 c b S hS 1 _ hh
      refine ⟨t', _, ht', ?_⟩
      rw [hT, hLc]
      have := hrepf c
      have := hrept (2 * b + 2)
      omega
    | succ a ih =>
      intro c b S hS
      obtain ⟨t, out, h, hones⟩ := ih (c + 1) (b + 1) (false :: List.replicate (2 * b + 2) true)
        (Or.inr (congrArg (fun k => false :: List.replicate k true) (by ring)))
      have h7 : haltsAt tmF1 (t + 1) ⟨⟨7, by decide⟩, moveLeft ⟨false :: List.replicate c false,
          true, List.replicate a true ++ false :: List.replicate (2 * b + 2) true⟩⟩ out :=
        hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.R rfl) h
      have h7' := hskipL tmF1 ⟨7, by decide⟩ rfl a true
        (false :: List.replicate (2 * b + 2) true) (false :: List.replicate c false) true
        (List.replicate a true ++ false :: List.replicate (2 * b + 2) true) (t + 1) out
        (hrc a _) h7
      have h6 : haltsAt tmF1 (t + 1 + a + 1) ⟨⟨6, by decide⟩, moveLeft ⟨List.replicate (a + 1) true ++
          false :: List.replicate c false, false, List.replicate (2 * b + 2) true⟩⟩ out :=
        hstep _ _ _ _ _ (hstepT _ _ _ _ true Dir.L rfl) h7'
      obtain ⟨t', ht'⟩ := hphase (a + 1) c b S hS _ out h6
      exact ⟨t', out, ht', by omega⟩
  have hF1 : tmComputes tmF1 (fgh (ordNat 1)) := by
    intro n
    cases n with
    | zero =>
      exact ⟨1, ⟨[false], false, []⟩, hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.R rfl) ⟨rfl, rfl⟩,
        rfl⟩
    | succ n =>
      obtain ⟨t, out, h, hones⟩ := hmain n 1 0 [] (Or.inl ⟨rfl, rfl⟩)
      rw [List.append_nil] at h
      refine ⟨t + 1, out, hstep _ _ _ _ _ (hstepT _ _ _ _ false Dir.R rfl) h, ?_⟩
      rw [h2]
      omega
  have hloopNo : ∀ t (c : Config tmLoop) out, ¬ haltsAt tmLoop t c out := by
    intro t
    induction t with
    | zero =>
      intro c out h
      exact absurd h.1 (by simp [tmLoop])
    | succ t ih =>
      intro c out h
      have hs : step tmLoop c = some ⟨⟨0, by decide⟩, writeAndMove c.tape c.tape.cur Dir.R⟩ := rfl
      simp only [haltsAt, hs] at h
      exact ih _ _ h
  have hP3 : part3_witnesses :=
    ⟨rfl, hF0, rfl, hF1,
      fun m hB => by
        have := (hP2.2 _ tmF0 hF0 m).2.2.2 m hB
        have h' : fgh (ordNat 0) m = m + 1 := rfl
        omega,
      fun m hm hB => by
        have := (hP2.2 _ tmF1 hF1 m).2.2.2 _ hB
        have := h2 m
        omega,
      fun m hm hB => by
        have := (hP2.2 _ tmF1 hF1 m).2.2.1 _ hB
        have := h2 m
        omega,
      rfl, fun t out => hloopNo t _ out⟩
  exact ⟨hP1, hP2, hP3⟩
