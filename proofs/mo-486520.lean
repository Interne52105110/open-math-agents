import OMAStatements.S_mo_486520
import Mathlib

/-!
Elementary cohomology of a cyclic group. Everything reduces to the additivity of the iterated
action, the formula `N_(a+b) x = N_a x + σ^a (N_b x)` for the partial norms, the telescoping
identity `N_k (σ y - y) = σ^k y - y`, and the carry identity behind Kaletha's cocycle.
A 2-coboundary `f` of Kaletha's cocycle satisfies `f k = N_k (f 1)` for `k < d`, which gives
`π = N_d (f 1)`; a 1-cocycle `c` satisfies `c k = N_k (c 1)`.
-/

open OMA.S_mo_486520 in
theorem OMA.solution : type_of% @OMA.S_mo_486520.main := by
  have hit0 : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (x : M),
      iterAct S 0 x = x := fun _ _ => rfl
  have hitS : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (x : M),
      iterAct S (k + 1) x = S.act (iterAct S k x) := fun S k x =>
    Function.iterate_succ_apply' S.act k x
  have hitS' : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (x : M),
      iterAct S (k + 1) x = iterAct S k (S.act x) := fun S k x =>
    Function.iterate_succ_apply S.act k x
  have hitadd : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (x y : M),
      iterAct S k (x + y) = iterAct S k x + iterAct S k y := by
    intro d M _ S k x y
    induction k with
    | zero => rfl
    | succ k ih => rw [hitS, hitS, hitS, ih, S.map_add]
  have hitzero : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ),
      iterAct S k (0 : M) = 0 := fun S k =>
    (AddMonoidHom.mk' (iterAct S k) (hitadd S k)).map_zero
  have hitsub : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (x y : M),
      iterAct S k (x - y) = iterAct S k x - iterAct S k y := fun S k x y =>
    (AddMonoidHom.mk' (iterAct S k) (hitadd S k)).map_sub x y
  have hitadd' : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (a b : ℕ) (x : M),
      iterAct S (a + b) x = iterAct S a (iterAct S b x) := fun S a b x =>
    Function.iterate_add_apply S.act a b x
  have hitd : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (x : M),
      iterAct S d x = x := fun S x => S.iter_d x
  have hinv : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (x : M),
      S.act x = x → ∀ k : ℕ, iterAct S k x = x := by
    intro d M _ S x h k
    induction k with
    | zero => rfl
    | succ k ih => rw [hitS, ih, h]
  have hns0 : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (x : M),
      normSum S 0 x = 0 := fun _ _ => rfl
  have hnsS : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (x : M),
      normSum S (k + 1) x = normSum S k x + iterAct S k x := fun _ _ _ => rfl
  have hns1 : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (x : M),
      normSum S 1 x = x := by
    intro d M _ S x
    show normSum S (0 + 1) x = x
    rw [hnsS, hns0, hit0, zero_add]
  have hnsadd : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (a b : ℕ) (x : M),
      normSum S (a + b) x = normSum S a x + iterAct S a (normSum S b x) := by
    intro d M _ S a b x
    induction b with
    | zero => rw [Nat.add_zero, hns0, hitzero, add_zero]
    | succ b ih =>
      rw [← add_assoc, hnsS, hnsS, ih, hitadd, hitadd']
      abel
  have hnsaddx : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (x y : M),
      normSum S k (x + y) = normSum S k x + normSum S k y := by
    intro d M _ S k x y
    induction k with
    | zero => simp only [hns0, add_zero]
    | succ k ih =>
      rw [hnsS, hnsS, hnsS, ih, hitadd]
      abel
  have htel : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (k : ℕ) (y : M),
      normSum S k (S.act y - y) = iterAct S k y - y := by
    intro d M _ S k y
    induction k with
    | zero => rw [hns0, hit0, sub_self]
    | succ k ih =>
      rw [hnsS, ih, hitsub, hitS']
      abel
  have hmod : ∀ d x : ℕ, d ≤ x → x < d + d → x % d = x - d := by
    intro d x h1 h2
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  have hcocyc : ∀ {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M) (t : M),
      normSum S d t = 0 → IsCocycle1 S (fun a => normSum S a.1 t) := by
    intro d M _ S t ht a b
    have ha := a.2
    have hb := b.2
    show normSum S ((a.1 + b.1) % d) t = normSum S a.1 t + iterAct S a.1 (normSum S b.1 t)
    rw [← hnsadd]
    rcases Nat.lt_or_ge (a.1 + b.1) d with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [hmod d (a.1 + b.1) h (by omega)]
      obtain ⟨e, he⟩ : ∃ e, a.1 + b.1 = d + e := ⟨a.1 + b.1 - d, by omega⟩
      rw [he, Nat.add_sub_cancel_left, hnsadd, ht, hitd, zero_add]
  have key : ∀ {A : Type} [AddCommGroup A] (d : ℕ) (π : A) (a b c : ℕ), a < d → b < d → c < d →
      (if b + c < d then (0 : A) else π) + (if a + (b + c) % d < d then (0 : A) else π) =
      (if (a + b) % d + c < d then (0 : A) else π) + (if a + b < d then (0 : A) else π) := by
    intro A _ d π a b c ha hb hc
    have e1 : (b + c) % d = if b + c < d then b + c else b + c - d := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · exact hmod d (b + c) (by omega) (by omega)
    have e2 : (a + b) % d = if a + b < d then a + b else a + b - d := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · exact hmod d (a + b) (by omega) (by omega)
    rw [e1, e2]
    split_ifs <;> first | omega | abel
  have hcobL : ∀ {d : ℕ} {A : Type} [AddCommGroup A] (SA : CyclicMod d A) (π u : A),
      normSum SA d u = π → IsCoboundary2 SA (kalethaCocycle π) := by
    intro d A _ SA π u hu
    unfold IsCoboundary2
    refine ⟨fun a => normSum SA a.1 u, fun a b => ?_⟩
    have ha := a.2
    have hb := b.2
    show (if a.1 + b.1 < d then (0 : A) else π) =
      iterAct SA a.1 (normSum SA b.1 u) - normSum SA ((a.1 + b.1) % d) u + normSum SA a.1 u
    have e1 := hnsadd SA a.1 b.1 u
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h, e1]
      abel
    · rw [hmod d (a.1 + b.1) (by omega) (by omega)]
      obtain ⟨e, he⟩ : ∃ e, a.1 + b.1 = d + e := ⟨a.1 + b.1 - d, by omega⟩
      rw [he, Nat.add_sub_cancel_left]
      rw [he, hnsadd, hu, hitd] at e1
      rw [show iterAct SA a.1 (normSum SA b.1 u) = π + normSum SA e u - normSum SA a.1 u by
        rw [e1]; abel]
      abel
  have hcobR : ∀ {d : ℕ} {A : Type} [AddCommGroup A] (SA : CyclicMod d A) (π : A), 0 < d →
      IsCoboundary2 SA (kalethaCocycle π) → ∃ u : A, normSum SA d u = π := by
    intro d A _ SA π hd h
    unfold IsCoboundary2 at h
    obtain ⟨f, hf⟩ := h
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ → A, ∀ k, F k = f ⟨k % d, Nat.mod_lt k hd⟩ :=
      ⟨_, fun _ => rfl⟩
    have hfF : ∀ i : Fin d, f i = F i.1 := fun i => by
      rw [hFdef]
      exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.2).symm)
    have hF : ∀ a b : ℕ, a < d → b < d →
        (if a + b < d then (0 : A) else π) = iterAct SA a (F b) - F (a + b) + F a := by
      intro a b ha hb
      have h := hf ⟨a, ha⟩ ⟨b, hb⟩
      rw [hfF ⟨a, ha⟩, hfF ⟨b, hb⟩] at h
      rw [hFdef (a + b)]
      exact h
    have hF0 : F 0 = 0 := by
      have h := hF 0 0 hd hd
      rw [if_pos (show 0 + 0 < d by omega), hit0, Nat.add_zero, sub_self, zero_add] at h
      exact h.symm
    have hFk : ∀ k, k < d → F k = normSum SA k (F 1) := by
      intro k
      induction k with
      | zero => intro _; rw [hF0, hns0]
      | succ k ih =>
        intro hk
        have h := hF 1 k (by omega) (by omega)
        rw [if_pos (show 1 + k < d by omega), ih (by omega)] at h
        rw [eq_comm, sub_add_eq_add_sub, sub_eq_zero] at h
        rw [Nat.add_comm k 1, hnsadd, hns1, ← h, add_comm]
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · refine ⟨π, ?_⟩
      obtain rfl : d = 1 := by omega
      exact hns1 SA π
    · refine ⟨F 1, ?_⟩
      have h := hF 1 (d - 1) (by omega) (by omega)
      rw [if_neg (show ¬ (1 + (d - 1) < d) by omega), show 1 + (d - 1) = d by omega,
        hFk (d - 1) (by omega)] at h
      have hFd : F d = 0 := by
        rw [hFdef, ← hF0, hFdef]
        exact congrArg f (Fin.ext (by simp))
      rw [hFd, sub_zero] at h
      have e := hnsadd SA 1 (d - 1) (F 1)
      rw [show 1 + (d - 1) = d by omega, hns1] at e
      rw [e, h, add_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd A _ SA π hπ
    have hz : ∀ (k : ℕ) (b c : Fin d),
        iterAct SA k (kalethaCocycle π b c) = kalethaCocycle π b c := by
      intro k b c
      unfold kalethaCocycle
      split_ifs
      · exact hitzero SA k
      · exact hinv SA π hπ k
    refine ⟨?_, ⟨hcobR SA π hd, fun ⟨u, hu⟩ => hcobL SA π u hu⟩⟩
    intro a b c
    rw [hz]
    exact key d π a.1 b.1 c.1 a.2 b.2 c.2
  · intro d hd A _ SA π v hvadd hvinv hvπ hcob
    obtain ⟨u, hu⟩ := hcobR SA π (by omega) hcob
    have hv0 : v 0 = 0 := by
      have h := hvadd 0 0
      rw [add_zero] at h
      omega
    have hvit : ∀ (k : ℕ) (x : A), v (iterAct SA k x) = v x := by
      intro k x
      induction k with
      | zero => rfl
      | succ k ih => rw [hitS, hvinv, ih]
    have hvN : ∀ k : ℕ, v (normSum SA k u) = k * v u := by
      intro k
      induction k with
      | zero => rw [hns0, hv0]; simp
      | succ k ih =>
        rw [hnsS, hvadd, ih, hvit]
        push_cast
        ring
    have h1 := hvN d
    rw [hu, hvπ] at h1
    have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
    rcases le_or_gt (v u) 0 with hw | hw
    · nlinarith
    · nlinarith
  · intro d hd M A T _ _ _ SM SA ST P π hπ
    have hpair0 : ∀ u : A, P.pair 0 u = 0 := fun u =>
      (AddMonoidHom.mk' (fun m => P.pair m u) (fun a b => P.map_add_left a b u)).map_zero
    have hpairsub : ∀ (m₁ m₂ : M) (u : A), P.pair (m₁ - m₂) u = P.pair m₁ u - P.pair m₂ u :=
      fun m₁ m₂ u =>
        (AddMonoidHom.mk' (fun m => P.pair m u) (fun a b => P.map_add_left a b u)).map_sub m₁ m₂
    have hpit : ∀ (k : ℕ) (m : M), iterAct ST k (P.pair m π) = P.pair (iterAct SM k m) π := by
      intro k m
      induction k with
      | zero => rfl
      | succ k ih => rw [hitS, hitS, ih, P.equivariant, hπ]
    have hpN : ∀ (k : ℕ) (m : M), normSum ST k (P.pair m π) = P.pair (normSum SM k m) π := by
      intro k m
      induction k with
      | zero => rw [hns0, hns0, hpair0]
      | succ k ih => rw [hnsS, hnsS, ih, hpit, P.map_add_left]
    refine ⟨fun m hm => ?_, fun m₁ m₂ a => ?_, fun x => ?_⟩
    · have h0 : normSum ST d (P.pair m π) = 0 := by rw [hpN, hm, hpair0]
      exact hcocyc ST (P.pair m π) h0
    · show normSum ST a.1 (P.pair (m₁ + m₂) π) =
        normSum ST a.1 (P.pair m₁ π) + normSum ST a.1 (P.pair m₂ π)
      rw [P.map_add_left, hnsaddx]
    · unfold IsCoboundary1
      refine ⟨P.pair x π, fun a => ?_⟩
      show normSum ST a.1 (P.pair (SM.act x - x) π) = iterAct ST a.1 (P.pair x π) - P.pair x π
      have e : P.pair (SM.act x) π = ST.act (P.pair x π) := by rw [P.equivariant, hπ]
      rw [hpairsub, e, htel]
  · intro d hd M _ SM
    refine ⟨fun m hm => hcocyc SM m hm, fun c hc => ?_, fun m hm => ⟨?_, ?_⟩⟩
    · obtain ⟨C, hCdef⟩ : ∃ C : ℕ → M, ∀ k, C k = c ⟨k % d, Nat.mod_lt k hd⟩ :=
        ⟨_, fun _ => rfl⟩
      have hcC : ∀ i : Fin d, c i = C i.1 := fun i => by
        rw [hCdef]
        exact congrArg c (Fin.ext (Nat.mod_eq_of_lt i.2).symm)
      have hC : ∀ a b : ℕ, a < d → b < d → C (a + b) = C a + iterAct SM a (C b) := by
        intro a b ha hb
        have h := hc ⟨a, ha⟩ ⟨b, hb⟩
        rw [hcC ⟨a, ha⟩, hcC ⟨b, hb⟩] at h
        rw [hCdef (a + b)]
        exact h
      have hC0 : C 0 = 0 := by
        have h := hC 0 0 hd hd
        rw [hit0, Nat.add_zero, left_eq_add] at h
        exact h
      have hCk : ∀ k, k ≤ d → C k = normSum SM k (C 1) := by
        intro k
        induction k with
        | zero => intro _; rw [hC0, hns0]
        | succ k ih =>
          intro hk
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0
            show C 1 = normSum SM 1 (C 1)
            rw [hns1]
          · have h := hC 1 k (by omega) (by omega)
            rw [Nat.add_comm k 1, h, ih (by omega), hnsadd, hns1]
      have hCd : C d = C 0 := by
        rw [hCdef, hCdef]
        exact congrArg c (Fin.ext (by simp))
      refine ExistsUnique.intro (C 1) ⟨?_, fun a => ?_⟩ ?_
      · rw [← hCk d le_rfl, hCd, hC0]
      · rw [hcC, hCk a.1 (le_of_lt a.2)]
      · rintro y ⟨hy0, hy⟩
        rcases Nat.lt_or_ge d 2 with hd2 | hd2
        · obtain rfl : d = 1 := by omega
          rw [hns1] at hy0
          rw [hy0, hCd, hC0]
        · have h := hy ⟨1, by omega⟩
          rw [hcC] at h
          exact (h.trans (hns1 SM y)).symm
    · intro h
      unfold IsCoboundary1 at h
      obtain ⟨y, hy⟩ := h
      refine ⟨y, ?_⟩
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · obtain rfl : d = 1 := by omega
        rw [hns1] at hm
        have h1 := SM.iter_d y
        rw [Function.iterate_one] at h1
        rw [hm, h1, sub_self]
      · exact (hns1 SM m).symm.trans (hy ⟨1, by omega⟩)
    · rintro ⟨x, rfl⟩
      unfold IsCoboundary1
      exact ⟨x, fun a => htel SM a.1 x⟩
