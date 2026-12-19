import OMAStatements.S_mo_256732
import Mathlib

/-!
Part 1: any point `b0 : * -> A(0_+)` gives a pointed lift (basepoints `b0 ; A(0_+ -> n_+)`);
specialness makes `pi0 A(0_+)` a subsingleton, which gives (1b), and contradicts
`pi0 (A(0_+)_+) = Option (pi0 A(0_+))` for (1c).
Part 2: `ku_gp` has levels `Omega E_1, E_1, E_2, ...`, `KU` alternates `K, Omega K` with
structure maps `beta` and `id`; everything follows from iterating `beta` and periodicity.
Part 3: a model with spaces the finite sets `Fin n`, weak equivalences the bijections,
`pi0 = id` and the identity loop functor.
-/

open OMA.S_mo_256732 in
theorem OMA.solution : type_of% @OMA.S_mo_256732.main := by
  have heq : ∀ (α : Type), HasEquiv α α := fun α => ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
  have hsymm : ∀ {α β : Type}, HasEquiv α β → HasEquiv β α := by
    rintro α β ⟨f, g, h1, h2⟩
    exact ⟨g, f, h2, h1⟩
  have htrans : ∀ {α β γ : Type}, HasEquiv α β → HasEquiv β γ → HasEquiv α γ := by
    rintro α β γ ⟨f, g, h1, h2⟩ ⟨f', g', h1', h2'⟩
    exact ⟨fun x => f' (f x), fun z => g (g' z), fun x => (congrArg g (h1' (f x))).trans (h1 x),
      fun z => (congrArg f' (h2 (g' z))).trans (h2' z)⟩
  have hbij : ∀ {α β : Type} (f : α → β), IsBijective f → HasEquiv α β := by
    rintro α β f ⟨g, h1, h2⟩
    exact ⟨f, g, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro H A
    have ptExt : ∀ {X Y : PtSpace H} (u v : PtMap X Y), u.map = v.map → u = v := by
      rintro X Y ⟨a, ha⟩ ⟨b, hb⟩ h
      obtain rfl : a = b := h
      rfl
    have hz : ∀ {m n : ℕ} (f : GammaOpHom m n), gammaComp (zeroTo m) f = zeroTo n := by
      rintro m n ⟨g, hg⟩
      unfold gammaComp zeroTo
      congr 1
      funext x
      exact hg
    have hsub : ∀ (X Y : H.Space) (φ : H.Map X Y), IsBijective (H.pi0_map φ) →
        HasEquiv (H.pi0 Y) Unit → ∀ a b : H.pi0 X, a = b := by
      rintro X Y φ ⟨g, hg1, -⟩ ⟨f, f', hf1, -⟩ a b
      have hY : ∀ c d : H.pi0 Y, c = d := fun c d =>
        (hf1 c).symm.trans ((congrArg f' (Subsingleton.elim (f c) (f d))).trans (hf1 d))
      exact (hg1 a).symm.trans ((congrArg g (hY _ _)).trans (hg1 b))
    have mkP : ∀ b0 : H.Map H.pt (A.obj 0), ∃ P : PtGammaSpace H,
        (∀ n, (P.obj n).space = A.obj n) ∧
        (∀ {m n : ℕ} (f : GammaOpHom m n), HEq (P.map f).map (A.map f)) ∧
        (∀ n, HEq (P.obj n).base (H.comp b0 (A.map (zeroTo n)))) := by
      intro b0
      refine ⟨{ obj := fun n => ⟨A.obj n, H.comp b0 (A.map (zeroTo n))⟩
                map := fun {m n} f => ⟨A.map f, ?_⟩
                map_id := fun n => ptExt _ _ (A.map_id n)
                map_comp := fun f g => ptExt _ _ (A.map_comp f g) },
        fun _ => rfl, fun _ => HEq.rfl, fun _ => HEq.rfl⟩
      show H.comp (H.comp b0 (A.map (zeroTo m))) (A.map f) = H.comp b0 (A.map (zeroTo n))
      rw [H.comp_assoc, ← A.map_comp, hz]
    refine ⟨fun hR => ?_, fun hS x0 y0 => ⟨?_, ?_⟩, fun hS hS' => ?_⟩
    · obtain ⟨P, h1, h2, -⟩ :=
        mkP (cast (congrArg (fun X => H.Map X (A.obj 0)) hR) (H.id (A.obj 0)))
      exact ⟨P, h1, fun f => h2 f⟩
    · obtain ⟨P, h1, -, h3⟩ := mkP x0
      exact ⟨P, h1, h3⟩
    · intro n u
      rw [H.pi0_map_comp, H.pi0_map_comp,
        hsub _ _ _ (H.pi0_we (hS 0)) H.pi0_pt (H.pi0_map x0 u) (H.pi0_map y0 u)]
    · have h0' := hsub _ _ _ (H.pi0_we (hS' 0)) H.pi0_pt
      obtain ⟨ginv, -, -⟩ := H.pi0_we (hS 0)
      obtain ⟨-, e, -, -⟩ := H.pi0_pt
      obtain ⟨f, g, -, hfg⟩ := H.pi0_disjoint (A.obj 0)
      have h1 := hfg none
      rw [h0' (g none) (g (some (ginv (e ())))), hfg] at h1
      exact Option.some_ne_none _ h1
  · intro L E β
    have hit : ∀ (k : ℕ) {X Y : PtSpace L.H} (g : PtMap X Y), L.H.IsWE g.map →
        L.H.IsWE (iterLoopMap L k g).map := by
      intro k
      induction k with
      | zero => intro X Y g h; exact h
      | succ k ih => intro X Y g h; exact L.loop_preserves_we _ (ih g h)
    have hiter2 : ∀ (k : ℕ) (X : PtSpace L.H), iterLoop L k (iterLoop L 2 X) = iterLoop L (k + 2) X := by
      intro k X
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg L.loop ih
    let K : PtSpace L.H := L.loop (E.level 1)
    let kl : ℕ → PtSpace L.H := fun n =>
      Nat.rec (motive := fun _ => PtSpace L.H) K (fun m _ => E.level (m + 1)) n
    let sm : ∀ n, PtMap (kl n) (L.loop (kl (n + 1))) := fun n =>
      Nat.rec (motive := fun n => PtMap (kl n) (L.loop (kl (n + 1)))) (ptId K)
        (fun m _ => E.structMap (m + 1)) n
    let ku : OmegaSpectrum L :=
      { level := kl
        structMap := sm
        isOmega := by
          intro n
          cases n with
          | zero => exact L.H.we_id _
          | succ m => exact E.isPosOmega (m + 1) (Nat.le_add_left 1 m) }
    let p2 : ℕ → PtSpace L.H × PtSpace L.H := fun n =>
      Nat.rec (motive := fun _ => PtSpace L.H × PtSpace L.H) (K, L.loop K) (fun _ p => (p.2, p.1)) n
    let kl2 : ℕ → PtSpace L.H := fun n => (p2 n).1
    let sm2 : ∀ n, PtMap (kl2 n) (L.loop (kl2 (n + 1))) × PtMap (kl2 (n + 1)) (L.loop (kl2 (n + 2))) :=
      fun n => Nat.rec
        (motive := fun n => PtMap (kl2 n) (L.loop (kl2 (n + 1))) × PtMap (kl2 (n + 1)) (L.loop (kl2 (n + 2))))
        (β.bottMap, ptId (L.loop K)) (fun _ q => (q.2, q.1)) n
    have hsm2 : ∀ n, L.H.IsWE (sm2 n).1.map ∧ L.H.IsWE (sm2 n).2.map := by
      intro n
      induction n with
      | zero => exact ⟨β.bott_we, L.H.we_id _⟩
      | succ n ih => exact ⟨ih.2, ih.1⟩
    let KU : OmegaSpectrum L :=
      { level := kl2
        structMap := fun n => (sm2 n).1
        isOmega := fun n => (hsm2 n).1 }
    have h2a : ∀ k : ℕ, HasEquiv (stablePi L ku (Int.ofNat k)) (stablePi L KU (Int.ofNat k)) :=
      fun k => heq _
    have hKU : ∀ m : ℤ, HasEquiv (stablePi L KU m) (stablePi L KU (m + 2)) := by
      intro m
      rcases m with k | (_ | _ | k)
      · have h := hbij _ (L.H.pi0_we (hit k β.bottMap β.bott_we))
        rw [hiter2] at h
        exact h
      · exact heq _
      · exact heq _
      · exact heq _
    refine ⟨ku, KU, h2a, hKU, ?_, ?_, fun hc k => hc (k + 1) (Nat.le_add_left 1 k), ?_,
      fun f hf k => L.H.pi0_we (hit k _ hf)⟩
    · intro j
      induction j with
      | zero => exact heq _
      | succ j ih => exact ih
    · intro j
      induction j with
      | zero => exact heq _
      | succ j ih => exact ih
    · intro F hF h0 h1
      have fwd : ∀ m : ℤ, HasEquiv (stablePi L F m) (stablePi L KU m) →
          HasEquiv (stablePi L F (m + 2)) (stablePi L KU (m + 2)) :=
        fun m h => htrans (htrans (hsymm (hF m)) h) (hKU m)
      have bwd : ∀ m : ℤ, HasEquiv (stablePi L F (m + 2)) (stablePi L KU (m + 2)) →
          HasEquiv (stablePi L F m) (stablePi L KU m) :=
        fun m h => htrans (htrans (hF m) h) (hsymm (hKU m))
      have hpos : ∀ k : ℕ, HasEquiv (stablePi L F (Int.ofNat k)) (stablePi L KU (Int.ofNat k)) ∧
          HasEquiv (stablePi L F (Int.ofNat (k + 1))) (stablePi L KU (Int.ofNat (k + 1))) := by
        intro k
        induction k with
        | zero => exact ⟨htrans h0 (h2a 0), htrans h1 (h2a 1)⟩
        | succ k ih => exact ⟨ih.2, fwd (Int.ofNat k) ih.1⟩
      have hneg : ∀ k : ℕ, HasEquiv (stablePi L F (Int.negSucc k)) (stablePi L KU (Int.negSucc k)) ∧
          HasEquiv (stablePi L F (Int.negSucc (k + 1))) (stablePi L KU (Int.negSucc (k + 1))) := by
        intro k
        induction k with
        | zero => exact ⟨bwd (Int.negSucc 0) (hpos 1).1, bwd (Int.negSucc 1) (hpos 0).1⟩
        | succ k ih => exact ⟨ih.2, bwd (Int.negSucc (k + 2)) ih.1⟩
      intro m
      rcases m with k | k
      · exact (hpos k).1
      · exact (hneg k).1
  · let H0 : HomotopySpaceCat :=
      { Space := ℕ
        Map := fun X Y => Fin X → Fin Y
        id := fun _ x => x
        comp := fun f g x => g (f x)
        id_comp := fun _ => rfl
        comp_id := fun _ => rfl
        comp_assoc := fun _ _ _ => rfl
        IsWE := fun f => Function.Bijective f
        we_id := fun _ => Function.bijective_id
        we_comp := fun hf hg => hg.comp hf
        we_two_of_three_left := @fun _ _ _ f _ hg hfg => (Function.Bijective.of_comp_iff' hg f).mp hfg
        we_two_of_three_right := @fun _ _ _ _ g hf hfg => (Function.Bijective.of_comp_iff g hf).mp hfg
        pt := 1
        toPt := fun _ _ => (0 : Fin 1)
        toPt_unique := fun f g => funext fun x => Subsingleton.elim (α := Fin 1) (f x) (g x)
        prod := fun X Y => X * Y
        fst := fun X Y (z : Fin (X * Y)) => (finProdFinEquiv.symm z).1
        snd := fun X Y (z : Fin (X * Y)) => (finProdFinEquiv.symm z).2
        pair := fun f g z => finProdFinEquiv (f z, g z)
        pair_fst := fun f g => funext fun z => by simp
        pair_snd := fun f g => funext fun z => by simp
        pair_unique := fun h₁ h₂ e1 e2 => funext fun z =>
          finProdFinEquiv.symm.injective (Prod.ext (congrFun e1 z) (congrFun e2 z))
        addDisjointPt := fun X => X + 1
        disjointMap := @fun _ Y f z =>
          Fin.cases (motive := fun _ => Fin (Y + 1)) (0 : Fin (Y + 1)) (fun x => (f x).succ) z
        disjointMap_id := fun X => funext fun z => by
          cases z using Fin.cases <;> simp
        disjointMap_comp := fun f g => funext fun z => by
          cases z using Fin.cases <;> simp
        disjointInl := fun X (x : Fin X) => (x.succ : Fin (X + 1))
        disjointBase := fun X _ => (0 : Fin (X + 1))
        disjointRec := @fun _ Y f p z => Fin.cases (motive := fun _ => Fin Y) (p (0 : Fin 1)) f z
        disjointRec_inl := fun f p => funext fun x => by simp
        disjointRec_base := fun f p => funext fun x => by simp [Subsingleton.elim (α := Fin 1) x 0]
        disjointRec_unique := fun h₁ h₂ e1 e2 => funext fun z => by
          cases z using Fin.cases with
          | zero => exact congrFun e2 0
          | succ i => exact congrFun e1 i
        pi0 := fun X => Fin X
        pi0_map := fun f => f
        pi0_map_id := fun _ _ => rfl
        pi0_map_comp := fun _ _ _ => rfl
        pi0_we := fun hf => ⟨Function.surjInv hf.2, Function.leftInverse_surjInv hf,
          Function.rightInverse_surjInv hf.2⟩
        pi0_pt := ⟨fun _ => (), fun _ => (0 : Fin 1), fun x => Subsingleton.elim (α := Fin 1) _ _,
          fun _ => rfl⟩
        pi0_disjoint := fun X =>
          ⟨fun z => Fin.cases (motive := fun _ => Option (Fin X)) none some z,
            fun o => Option.elim o (0 : Fin (X + 1)) Fin.succ,
            fun z => by cases z using Fin.cases <;> simp,
            fun o => by cases o <;> simp⟩ }
    let L0 : LoopSystem :=
      { H := H0
        loop := fun X => X
        loopMap := fun f => f
        loopMap_id := fun _ => rfl
        loopMap_comp := fun _ _ => rfl
        loop_preserves_we := fun _ h => h }
    let A0 : GammaSpace L0.H :=
      { obj := fun _ => L0.H.pt
        map := fun _ => L0.H.id _
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let E0 : PosOmegaSpectrum L0 :=
      { level := fun _ => ⟨L0.H.pt, L0.H.id _⟩
        structMap := fun _ => ptId _
        isPosOmega := fun _ _ => L0.H.we_id _ }
    let B0 : BottPeriodicityData L0 E0 :=
      { bottMap := ptId _
        bott_we := L0.H.we_id _ }
    let KU0 : OmegaSpectrum L0 :=
      { level := fun _ => ⟨(2 : ℕ), (fun _ => 0 : Fin 1 → Fin 2)⟩
        structMap := fun _ => ptId _
        isOmega := fun _ => L0.H.we_id _ }
    have hid : ∀ (k : ℕ) (X : PtSpace L0.H), iterLoop L0 k X = X := by
      intro k X
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    have hst : ∀ m : ℤ, stablePi L0 KU0 m = Fin 2 := by
      intro m
      rcases m with k | k
      · exact congrArg (fun X : PtSpace L0.H => L0.H.pi0 X.space) (hid k (KU0.level 0))
      · rfl
    have hper : ∀ m : ℤ, HasEquiv (stablePi L0 KU0 m) (stablePi L0 KU0 (m + 2)) := by
      intro m
      rw [hst m, hst (m + 2)]
      exact heq _
    have hip : ∀ n, iterProd L0.H L0.H.pt n = L0.H.pt := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (L0.H.prod L0.H.pt) ih).trans rfl
    have hb : ∀ (m : ℕ), m = 1 → ∀ φ : Fin 1 → Fin m, Function.Bijective φ := by
      rintro m rfl φ
      exact ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b,
        fun y => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
    refine ⟨L0, A0, E0, B0, KU0, rfl, fun n => hb _ (hip n) _, ?_,
      fun _ _ => ⟨fun _ => (), fun _ => (0 : Fin 1), fun x => Subsingleton.elim (α := Fin 1) _ _,
        fun _ => rfl⟩,
      hper, ⟨(0 : Fin 2), (1 : Fin 2), (by decide : (0 : Fin 2) ≠ 1)⟩,
      ⟨(0 : Fin 2), (1 : Fin 2), (by decide : (0 : Fin 2) ≠ 1)⟩⟩
    intro h
    have e : (0 : Fin 2) = 1 := (h 0).1 (Subsingleton.elim (α := Fin 1) _ _)
    exact absurd e (by decide)
