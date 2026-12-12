import OMAStatements.S_mo_326134
import Mathlib

/-!
Parts (1) and (4) are formal manipulations: the affine open given by (P) is reused, and the
stalk maps are restriction to `V ∩ V₀` and forgetting the bound `V ⊆ V₀`.
For (2a) the polynomial is read off from the `x`-localisation: the compatibility forces the
negative coefficients to vanish. The origin is the prime `{p | p (0, 0) = 0}`.
For (3) the prime `pt n` is the only prime missing `eₙ`, since `s eₙ` is `0` or `eₙ`.
The glued spaces are handled with invariants of the gluing relation lifted through `Quot.lift`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_326134.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part 1
  · intro _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ f hf V hV
      exact ⟨fun x => V (f x), hf V hV, fun _ h => h⟩
    · intro _ _ _ _ _ _ f _ hf hg V hV
      obtain ⟨U, hU, hVU⟩ := hg V hV
      obtain ⟨U', hU', hUU'⟩ := hf U hU
      exact ⟨U', hU', fun x hx => hUU' x (hVU (f x) hx)⟩
    · intro _ _ _ _ _ hext hY
      constructor
      · intro h
        obtain ⟨U, hU, hTU⟩ := h _ hY
        exact hext U _ (fun x => ⟨fun _ => trivial, fun _ => hTU x trivial⟩) hU
      · intro h V _
        exact ⟨fun _ => True, h, fun _ _ => trivial⟩
    · intro _ _ _ _ _ _ _ hAO hOpre _ hP hQC V hV
      obtain ⟨U, hU, hVU⟩ := hP V hV
      exact ⟨U, hU, hOpre V (hAO V hV), hVU, hQC V hV⟩
  -- Part 2
  · intro _ zeroK oneK addK mulK hz hzm hmz hne hdom _ _ _ _ _ _ _ _ IsPrimeP SpecA2 U_punct
      _ _ _ _ _ _ _ _ _
    have hm0 : ∃ m0 : SpecA2, ¬ U_punct m0 := by
      have hpr : IsPrimeP (fun p => p (0, 0) = zeroK) := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · show ¬ (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then oneK else zeroK) = zeroK
          rw [if_pos ⟨rfl, rfl⟩]
          exact hne
        · intro p q hp hq
          have hp' : p (0, 0) = zeroK := hp
          have hq' : q (0, 0) = zeroK := hq
          show addK (p (0, 0)) (q (0, 0)) = zeroK
          rw [hp', hq', hz]
        · intro p q
          show addK zeroK (addK zeroK (mulK (p (0, 0)) (q (0, 0)))) = zeroK ↔
            p (0, 0) = zeroK ∨ q (0, 0) = zeroK
          rw [hz, hz]
          refine ⟨hdom _ _, fun h => ?_⟩
          rcases h with h | h
          · rw [h, hzm]
          · rw [h, hmz]
      refine ⟨⟨fun p => p (0, 0) = zeroK, hpr⟩, ?_⟩
      rintro (h | h)
      · apply h
        show (if (0 : ℕ) = 1 ∧ (0 : ℕ) = 0 then oneK else zeroK) = zeroK
        exact if_neg (by decide)
      · apply h
        show (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 1 then oneK else zeroK) = zeroK
        exact if_neg (by decide)
    refine ⟨⟨?_, ?_, hm0⟩, ?_⟩
    · intro p
      funext ij
      obtain ⟨i, j⟩ := ij
      show (if 0 ≤ j then (if 0 ≤ i then p (i.toNat, j.toNat) else zeroK) else zeroK) =
        (if 0 ≤ i then (if 0 ≤ j then p (i.toNat, j.toNat) else zeroK) else zeroK)
      split_ifs <;> rfl
    · intro s t hst
      have key : ∀ i j : ℤ, (if 0 ≤ j then s (i, j.toNat) else zeroK) =
          (if 0 ≤ i then t (i.toNat, j) else zeroK) := fun i j => congrFun hst (i, j)
      have hs_neg : ∀ (i : ℤ) (j : ℕ), i < 0 → s (i, j) = zeroK := by
        intro i j hi
        have h := key i (j : ℤ)
        rw [if_pos (show (0 : ℤ) ≤ (j : ℤ) by omega), if_neg (show ¬ (0 : ℤ) ≤ i by omega)] at h
        exact h
      have ht_neg : ∀ (i : ℕ) (j : ℤ), j < 0 → t (i, j) = zeroK := by
        intro i j hj
        have h := key (i : ℤ) j
        rw [if_neg (show ¬ (0 : ℤ) ≤ j by omega), if_pos (show (0 : ℤ) ≤ (i : ℤ) by omega)] at h
        exact h.symm
      have ht_pos : ∀ i j : ℕ, t (i, (j : ℤ)) = s ((i : ℤ), j) := by
        intro i j
        have h := key (i : ℤ) (j : ℤ)
        rw [if_pos (show (0 : ℤ) ≤ (j : ℤ) by omega), if_pos (show (0 : ℤ) ≤ (i : ℤ) by omega)] at h
        exact h.symm
      refine ⟨fun ij => s ((ij.1 : ℤ), ij.2), ?_, ?_, ?_, ?_⟩
      · funext ij
        obtain ⟨i, j⟩ := ij
        show (if 0 ≤ i then s ((i.toNat : ℤ), j) else zeroK) = s (i, j)
        split_ifs with hi
        · rw [Int.toNat_of_nonneg hi]
        · exact (hs_neg i j (not_le.mp hi)).symm
      · funext ij
        obtain ⟨i, j⟩ := ij
        show (if 0 ≤ j then s ((i : ℤ), j.toNat) else zeroK) = t (i, j)
        split_ifs with hj
        · rw [← ht_pos, Int.toNat_of_nonneg hj]
        · exact (ht_neg i j (not_le.mp hj)).symm
      · intro q hq _
        funext ij
        obtain ⟨i, j⟩ := ij
        show q (i, j) = s ((i : ℤ), j)
        rw [← hq]
        show q (i, j) = if (0 : ℤ) ≤ (i : ℤ) then q ((i : ℤ).toNat, j) else zeroK
        rw [if_pos (show (0 : ℤ) ≤ (i : ℤ) by omega)]
        rfl
      · rintro ⟨N, hN⟩ _
        exact ⟨N, fun i j h => hN (i : ℤ) j (by rw [Int.natAbs_natCast]; exact h)⟩
    · intro Rel _ _ _ _
      have hinj : ∀ P Q : SpecA2, Quot.mk Rel (false, P) = Quot.mk Rel (false, Q) → P = Q := by
        intro P Q h
        have resp : ∀ a b : Bool × SpecA2, Rel a b → a.2 = b.2 := fun a b hab =>
          Or.elim hab (fun e => congrArg Prod.snd e) And.left
        exact congrArg (Quot.lift (fun a : Bool × SpecA2 => a.2) resp) h
      have hiff : ∀ P : SpecA2,
          (∃ Q : SpecA2, Quot.mk Rel (true, Q) = Quot.mk Rel (false, P)) ↔ U_punct P := by
        intro P
        constructor
        · rintro ⟨Q, hQ⟩
          by_contra hU
          have resp : ∀ a b : Bool × SpecA2, Rel a b →
              (a.1 = false ∧ ¬ U_punct a.2) = (b.1 = false ∧ ¬ U_punct b.2) := by
            intro a b hab
            have hab' : a = b ∨ (a.2 = b.2 ∧ U_punct a.2) := hab
            rcases hab' with e | ⟨e, hu⟩
            · rw [e]
            · exact propext ⟨fun h => absurd hu h.2, fun h => absurd (e ▸ hu) h.2⟩
          have h2 : (true = false ∧ ¬ U_punct Q) = (false = false ∧ ¬ U_punct P) :=
            congrArg (Quot.lift (fun a : Bool × SpecA2 => a.1 = false ∧ ¬ U_punct a.2) resp) hQ
          have h3 : true = false ∧ ¬ U_punct Q := by
            rw [h2]
            exact ⟨rfl, hU⟩
          exact absurd h3.1 (by decide)
        · intro hU
          exact ⟨P, Quot.sound (Or.inr ⟨rfl, hU⟩)⟩
      refine ⟨hinj, hiff, ?_⟩
      obtain ⟨m, hm⟩ := hm0
      exact ⟨m, fun h => hm ((hiff m).1 h)⟩
  -- Part 3
  · intro _ zeroR _ _ mulR IsPrimeR SpecR D idem pt W
    have hx : ∀ u v : Bool, u = false → v = false → xor u v = false := by
      intro u v hu hv
      subst hu
      subst hv
      rfl
    have hprime : ∀ n, IsPrimeR (pt n) := by
      intro n
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show ¬ (true = false)
        decide
      · intro a b ha hb
        exact hx _ _ ha hb
      · intro a b
        show (a n && b n) = false ↔ a n = false ∨ b n = false
        exact Bool.and_eq_false_iff
    have hself : ∀ m : ℕ, ¬ (decide (m = m) = false) := fun m h => by
      rw [decide_eq_true (rfl : m = m)] at h
      exact absurd h (by decide)
    have hD : ∀ n (P : SpecR), D (idem n) P ↔ P.1 = pt n := by
      intro n P
      obtain ⟨hP0, -, -, hPm⟩ : IsPrimeR P.1 := P.2
      constructor
      · intro hne
        funext s
        apply propext
        constructor
        · intro hs
          show s n = false
          cases hsv : s n
          · rfl
          · exfalso
            have hmul : mulR s (idem n) = idem n := funext fun k => by
              show (s k && decide (k = n)) = decide (k = n)
              by_cases hk : k = n
              · rw [hk, hsv, Bool.true_and]
              · rw [decide_eq_false hk, Bool.and_false]
            have h1 : P.1 (mulR s (idem n)) := (hPm s (idem n)).2 (Or.inl hs)
            rw [hmul] at h1
            exact hne h1
        · intro hs
          have hs' : s n = false := hs
          have hmul : mulR s (idem n) = zeroR := funext fun k => by
            show (s k && decide (k = n)) = false
            by_cases hk : k = n
            · rw [hk, hs', Bool.false_and]
            · rw [decide_eq_false hk, Bool.and_false]
          have h1 : P.1 (mulR s (idem n)) := by
            rw [hmul]
            exact hP0
          exact ((hPm s (idem n)).1 h1).resolve_right hne
      · intro h
        show ¬ P.1 (idem n)
        rw [h]
        exact hself n
    have h3b : ∀ L : List ℕ, ∃ P : SpecR, W P ∧ ∀ n ∈ L, ¬ D (idem n) P := by
      intro L
      obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset L.toFinset
      rw [List.mem_toFinset] at hm
      refine ⟨⟨pt m, hprime m⟩, ⟨m, hself m⟩, fun n hn hDn => hDn ?_⟩
      show decide (m = n) = false
      exact decide_eq_false (fun h => hm (by rw [h]; exact hn))
    refine ⟨fun n => ⟨⟨pt n, hprime n⟩, rfl, fun P => (hD n P).trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩⟩, h3b, ?_⟩
    intro Rel _ _ _ _
    have hinj : ∀ P Q : SpecR, Quot.mk Rel (false, P) = Quot.mk Rel (false, Q) → P = Q := by
      intro P Q h
      have resp : ∀ a b : Bool × SpecR, Rel a b → a.2 = b.2 := fun a b hab =>
        Or.elim hab (fun e => congrArg Prod.snd e) And.left
      exact congrArg (Quot.lift (fun a : Bool × SpecR => a.2) resp) h
    have hiff : ∀ P : SpecR,
        (∃ Q : SpecR, Quot.mk Rel (true, Q) = Quot.mk Rel (false, P)) ↔ W P := by
      intro P
      constructor
      · rintro ⟨Q, hQ⟩
        by_contra hU
        have resp : ∀ a b : Bool × SpecR, Rel a b →
            (a.1 = false ∧ ¬ W a.2) = (b.1 = false ∧ ¬ W b.2) := by
          intro a b hab
          have hab' : a = b ∨ (a.2 = b.2 ∧ W a.2) := hab
          rcases hab' with e | ⟨e, hu⟩
          · rw [e]
          · exact propext ⟨fun h => absurd hu h.2, fun h => absurd (e ▸ hu) h.2⟩
        have h2 : (true = false ∧ ¬ W Q) = (false = false ∧ ¬ W P) :=
          congrArg (Quot.lift (fun a : Bool × SpecR => a.1 = false ∧ ¬ W a.2) resp) hQ
        have h3 : true = false ∧ ¬ W Q := by
          rw [h2]
          exact ⟨rfl, hU⟩
        exact absurd h3.1 (by decide)
      · intro hU
        exact ⟨P, Quot.sound (Or.inr ⟨rfl, hU⟩)⟩
    refine ⟨hinj, hiff, fun L => ?_⟩
    obtain ⟨P, hW, hP⟩ := h3b L
    exact ⟨P, (hiff P).2 hW, hP⟩
  -- Part 4
  · intro _ _ _ _ _ f hInt hAO hP _ res _ hcomp _ V₀ hV₀ hy
    obtain ⟨U₀, hU₀, hsub⟩ := hP V₀ hV₀
    refine ⟨U₀, hU₀, hsub, ?_⟩
    intro FullPair FullEq ChartPair ChartEq
    have hO0 := hAO V₀ hV₀
    let toP : FullPair → ChartPair := fun p =>
      ⟨⟨fun z => p.1.1 z ∧ V₀ z, hInt _ _ p.1.2.1 hO0, ⟨p.1.2.2, hy⟩, fun _ hz => hz.2⟩,
        res (fun x (hx : p.1.1 (f x) ∧ V₀ (f x)) => hx.1) p.2⟩
    let ofP : ChartPair → FullPair := fun p => ⟨⟨p.1.1, p.1.2.1, p.1.2.2.1⟩, p.2⟩
    refine ⟨Quot.lift (fun p => Quot.mk ChartEq (toP p)) ?_,
      Quot.lift (fun p => Quot.mk FullEq (ofP p)) ?_, ?_, ?_⟩
    · rintro a b ⟨W, hWo, hWy, hW1, hW2, heq⟩
      apply Quot.sound
      refine ⟨fun z => W z ∧ V₀ z, hInt _ _ hWo hO0, ⟨hWy, hy⟩,
        fun z hz => ⟨hW1 z hz.1, hz.2⟩, fun z hz => ⟨hW2 z hz.1, hz.2⟩, ?_⟩
      have h2 := congrArg (res (U₁ := fun x => W (f x)) (U₂ := fun x => W (f x) ∧ V₀ (f x))
        (fun x hx => hx.1)) heq
      rw [hcomp, hcomp] at h2
      show res _ (res _ a.2) = res _ (res _ b.2)
      rw [hcomp, hcomp]
      exact h2
    · rintro a b ⟨W, hWo, hWy, hW1, hW2, heq⟩
      exact Quot.sound ⟨W, hWo, hWy, hW1, hW2, heq⟩
    · intro g
      induction g using Quot.ind with
      | mk a =>
        apply Quot.sound
        refine ⟨fun z => a.1.1 z ∧ V₀ z, hInt _ _ a.1.2.1 hO0, ⟨a.1.2.2, hy⟩,
          fun _ hz => hz, fun _ hz => hz.1, ?_⟩
        exact hcomp _ _ _ _ _ _
    · intro g
      induction g using Quot.ind with
      | mk a =>
        apply Quot.sound
        refine ⟨fun z => a.1.1 z ∧ V₀ z, hInt _ _ a.1.2.1 hO0, ⟨a.1.2.2.1, hy⟩,
          fun _ hz => hz, fun _ hz => hz.1, ?_⟩
        exact hcomp _ _ _ _ _ _
