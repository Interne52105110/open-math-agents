import OMAStatements.S_mo_450443
import Mathlib

/-!
Everything is elementary.  The suffix-product map `dlToMilnor` is characterised by its value
at the last index and by the recursion `Phi(f)_k = f_k * Phi(f)_(k+1)`; every statement about
it is proved by downward induction on the index.  The simplicial identities are checked
pointwise by case analysis on the index inequalities.  For the monoid/group dichotomy a left
inverse is read off from surjectivity of `Phi_1` (and left inverses are two-sided), while
two-sided inverses give a group structure for which `milnorToDL` inverts `dlToMilnor`.
-/

set_option maxHeartbeats 1600000 in
open OMA.S_mo_450443 in
theorem OMA.solution : type_of% @OMA.S_mo_450443.main := by
  have key : ∀ (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier)
      (d : Nat) (hd : d ≤ n) (k : Fin (n + 1)), k.val + d = n →
      dlToMilnor M n f k = suffixProdAux M n f d hd := by
    intro M n f d hd k hk
    have hkd : n - k.val = d := by omega
    subst hkd
    rfl
  have hlast : ∀ (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (k : Fin (n + 1)),
      k.val = n → dlToMilnor M n f k = f k := by
    intro M n f k hk
    rw [key M n f 0 (Nat.zero_le n) k (by omega)]
    have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
    subst hk'
    rfl
  have hstep : ∀ (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (k : Fin (n + 1))
      (hk : k.val < n),
      dlToMilnor M n f k = M.mul (f k) (dlToMilnor M n f ⟨k.val + 1, by omega⟩) := by
    intro M n f k hk
    rw [key M n f (n - (k.val + 1) + 1) (by omega) k (by omega),
      key M n f (n - (k.val + 1)) (by omega) ⟨k.val + 1, by omega⟩
        (by show k.val + 1 + (n - (k.val + 1)) = n; omega)]
    show M.mul (f ⟨n - (n - (k.val + 1) + 1), by omega⟩)
      (suffixProdAux M n f (n - (k.val + 1)) (by omega)) = _
    congr 1
    exact congrArg f (Fin.ext (by show n - (n - (k.val + 1) + 1) = k.val; omega))
  have down : ∀ (n : Nat) (P : Fin (n + 1) → Prop),
      (∀ k : Fin (n + 1), k.val = n → P k) →
      (∀ (k : Fin (n + 1)) (hk : k.val < n), P ⟨k.val + 1, by omega⟩ → P k) → ∀ k, P k := by
    intro n P h0 hs
    have aux : ∀ m : Nat, ∀ k : Fin (n + 1), k.val + m = n → P k := by
      intro m
      induction m with
      | zero => exact fun k hk => h0 k (by omega)
      | succ m ih =>
        intro k hk
        exact hs k (by omega) (ih _ (by show k.val + 1 + m = n; omega))
    exact fun k => aux (n - k.val) k (by omega)
  have p1 : ∀ (M : MonoidOps) (f : Fin 2 → M.Carrier),
      dlToMilnor M 1 f ⟨0, by decide⟩ = M.mul (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
    intro M f
    rw [hstep M 1 f ⟨0, by decide⟩ (by decide), hlast M 1 f ⟨1, by decide⟩ rfl]
  have p1b : ∀ (M : MonoidOps) (f : Fin 2 → M.Carrier),
      dlToMilnor M 1 f ⟨1, by decide⟩ = f ⟨1, by decide⟩ :=
    fun M f => hlast M 1 f ⟨1, by decide⟩ rfl
  have rcancel : ∀ (G : GroupOps) (x y c : G.toMonoid.Carrier),
      G.toMonoid.mul x c = G.toMonoid.mul y c → x = y := by
    intro G x y c h
    have hx : x = G.toMonoid.mul (G.toMonoid.mul x c) (G.inv c) := by
      rw [G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.mul_one]
    rw [hx, h, G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.mul_one]
  have hcan : ∀ (G : GroupOps) (a b h : G.toMonoid.Carrier),
      G.toMonoid.mul (G.toMonoid.mul a h) (G.inv (G.toMonoid.mul b h)) =
        G.toMonoid.mul a (G.inv b) := by
    intro G a b h
    apply rcancel G _ _ (G.toMonoid.mul b h)
    rw [G.toMonoid.mul_assoc (G.toMonoid.mul a h), G.mul_left_inv, G.toMonoid.mul_one,
      G.toMonoid.mul_assoc a (G.inv b), ← G.toMonoid.mul_assoc (G.inv b) b h, G.mul_left_inv,
      G.toMonoid.one_mul]
  have hcan2 : ∀ (G : GroupOps) (a b c : G.toMonoid.Carrier),
      G.toMonoid.mul a (G.inv c) =
        G.toMonoid.mul (G.toMonoid.mul a (G.inv b)) (G.toMonoid.mul b (G.inv c)) := by
    intro G a b c
    rw [G.toMonoid.mul_assoc a (G.inv b), ← G.toMonoid.mul_assoc (G.inv b) b, G.mul_left_inv,
      G.toMonoid.one_mul]
  have hcan3 : ∀ (G : GroupOps) (a b : G.toMonoid.Carrier),
      G.toMonoid.mul (G.toMonoid.mul a (G.inv b)) b = a := by
    intro G a b
    rw [G.toMonoid.mul_assoc, G.mul_left_inv, G.toMonoid.mul_one]
  have P3a : ∀ (G : GroupOps) (n : Nat) (f : Fin (n + 1) → G.toMonoid.Carrier),
      milnorToDL G n (dlToMilnor G.toMonoid n f) = f := by
    intro G n f
    funext k
    simp only [milnorToDL]
    split_ifs with hk
    · rw [hstep G.toMonoid n f k hk, G.toMonoid.mul_assoc, G.mul_right_inv,
        G.toMonoid.mul_one]
    · exact hlast G.toMonoid n f k (by omega)
  have P3b : ∀ (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier),
      dlToMilnor G.toMonoid n (milnorToDL G n x) = x := by
    intro G n x
    refine funext (down n _ ?_ ?_)
    · intro k hk
      rw [hlast G.toMonoid n (milnorToDL G n x) k hk]
      simp only [milnorToDL, dif_neg (show ¬ (k.val < n) by omega)]
    · intro k hk ih
      rw [hstep G.toMonoid n (milnorToDL G n x) k hk, ih]
      simp only [milnorToDL, dif_pos hk]
      rw [G.toMonoid.mul_assoc, G.mul_left_inv, G.toMonoid.mul_one]
  have P3c : ∀ (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier)
      (h : G.toMonoid.Carrier),
      milnorToDL G n (milnorAct G.toMonoid n x h) =
        dlAct G.toMonoid n (milnorToDL G n x) h := by
    intro G n x h
    funext k
    simp only [milnorToDL, milnorAct, dlAct]
    split_ifs <;> first | omega | rfl | exact hcan G _ _ _
  have P3d : ∀ (G : GroupOps) (n : Nat) (i : Fin (n + 2))
      (x : Fin (n + 2) → G.toMonoid.Carrier),
      milnorToDL G n (milnorFace G.toMonoid n i x) =
        dlFace G.toMonoid n i (milnorToDL G (n + 1) x) := by
    intro G n i x
    funext k
    simp only [milnorToDL, milnorFace, dlFace]
    split_ifs <;> first | omega | rfl | exact hcan2 G _ _ _ | exact (hcan3 G _ _).symm
  have P3e : ∀ (G : GroupOps) (n : Nat) (x y : Fin (n + 1) → G.toMonoid.Carrier),
      (∃ h : G.toMonoid.Carrier, milnorAct G.toMonoid n x h = y) ↔
      dlBaseProj G.toMonoid n (milnorToDL G n x) =
        dlBaseProj G.toMonoid n (milnorToDL G n y) := by
    intro G n x y
    constructor
    · rintro ⟨h, rfl⟩
      rw [P3c G n x h]
      funext k
      simp only [dlBaseProj, dlAct, if_neg (show ¬ (k.val = n) by omega)]
    · intro hb
      refine ⟨G.toMonoid.mul (G.inv (x (Fin.last n))) (y (Fin.last n)), ?_⟩
      refine funext (down n _ ?_ ?_)
      · intro k hk
        obtain rfl : k = Fin.last n := Fin.ext hk
        simp only [milnorAct]
        rw [← G.toMonoid.mul_assoc, G.mul_right_inv, G.toMonoid.one_mul]
      · intro k hk ih
        simp only [milnorAct] at ih ⊢
        have hr := congrFun hb ⟨k.val, hk⟩
        simp only [dlBaseProj, milnorToDL, dif_pos hk] at hr
        rw [← hcan3 G (x k) (x ⟨k.val + 1, by omega⟩), G.toMonoid.mul_assoc, ih, hr, hcan3]
  have P1 : Pillar1SimplicialStructuresAndEquivariance := by
    unfold Pillar1SimplicialStructuresAndEquivariance
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro M n i j hij f
      constructor
      · funext k
        simp only [dlFace]
        split_ifs <;> first | omega | rfl | exact (M.mul_assoc _ _ _).symm
      · funext k
        simp only [milnorFace]
        split_ifs <;> first | omega | rfl
    · intro M n i f
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext k
        simp only [dlFace, dlDegen]
        split_ifs <;> first | omega | rfl | exact M.mul_one _
      · funext k
        simp only [dlFace, dlDegen]
        split_ifs <;> first | omega | rfl | exact M.one_mul _
      · funext k
        simp only [milnorFace, milnorDegen]
        split_ifs <;> first | omega | rfl
      · funext k
        simp only [milnorFace, milnorDegen]
        split_ifs <;> first | omega | rfl
    · intro M n f h1 h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext k
        by_cases hk : k.val = n
        · simp only [dlAct, if_pos hk]
          exact M.mul_one _
        · simp only [dlAct, if_neg hk]
      · funext k
        by_cases hk : k.val = n
        · simp only [dlAct, if_pos hk]
          exact M.mul_assoc _ _ _
        · simp only [dlAct, if_neg hk]
      · funext k
        exact M.mul_one _
      · funext k
        exact M.mul_assoc _ _ _
    · intro M n i f h
      constructor
      · funext k
        simp only [dlFace, dlAct]
        split_ifs <;> first | omega | rfl | exact (M.mul_assoc _ _ _).symm
      · funext k
        by_cases hk : k.val < i.val
        · simp only [milnorFace, milnorAct, dif_pos hk]
        · simp only [milnorFace, milnorAct, dif_neg hk]
    · intro M n i f h
      constructor
      · funext k
        simp only [dlDegen, dlAct]
        split_ifs <;> first | omega | rfl
      · funext k
        by_cases hk : k.val ≤ i.val
        · simp only [milnorDegen, milnorAct, dif_pos hk]
        · simp only [milnorDegen, milnorAct, dif_neg hk]
  have P2 : Pillar2GeneralNStageComparisonFormula := by
    unfold Pillar2GeneralNStageComparisonFormula
    refine ⟨?_, ?_, ?_, fun M f => ⟨p1 M f, p1b M f⟩⟩
    · intro M n f h
      refine funext (down n _ ?_ ?_)
      · intro k hk
        simp only [milnorAct]
        rw [hlast M n (dlAct M n f h) k hk, hlast M n f k hk]
        simp only [dlAct, if_pos hk]
      · intro k hk ih
        simp only [milnorAct] at ih ⊢
        rw [hstep M n (dlAct M n f h) k hk, ih, hstep M n f k hk, ← M.mul_assoc]
        simp only [dlAct, if_neg (show ¬ (k.val = n) by omega)]
    · intro M n i f
      refine funext (down n _ ?_ ?_)
      · intro k hk
        rw [hlast M n (dlFace M n i f) k hk]
        by_cases hB : k.val + 1 = i.val
        · simp only [dlFace, milnorFace, dif_neg (show ¬ (k.val + 1 < i.val) by omega),
            dif_pos hB, dif_pos (show k.val < i.val by omega)]
          rw [hstep M (n + 1) f ⟨k.val, by omega⟩ (by show k.val < n + 1; omega),
            hlast M (n + 1) f ⟨k.val + 1, by omega⟩ (by show k.val + 1 = n + 1; omega)]
        · simp only [dlFace, milnorFace, dif_neg (show ¬ (k.val + 1 < i.val) by omega),
            dif_neg hB, dif_neg (show ¬ (k.val < i.val) by omega)]
          rw [hlast M (n + 1) f ⟨k.val + 1, by omega⟩ (by show k.val + 1 = n + 1; omega)]
      · intro k hk ih
        rw [hstep M n (dlFace M n i f) k hk, ih]
        rcases Nat.lt_trichotomy (k.val + 1) i.val with hA | hB | hC
        · simp only [dlFace, milnorFace, dif_pos hA, dif_pos (show k.val < i.val by omega)]
          rw [hstep M (n + 1) f ⟨k.val, by omega⟩ (by show k.val < n + 1; omega)]
        · simp only [dlFace, milnorFace, dif_neg (show ¬ (k.val + 1 < i.val) by omega),
            dif_pos hB, dif_pos (show k.val < i.val by omega)]
          rw [hstep M (n + 1) f ⟨k.val, by omega⟩ (by show k.val < n + 1; omega),
            hstep M (n + 1) f ⟨k.val + 1, by omega⟩ (by show k.val + 1 < n + 1; omega),
            M.mul_assoc]
        · simp only [dlFace, milnorFace, dif_neg (show ¬ (k.val + 1 < i.val) by omega),
            dif_neg (show ¬ (k.val + 1 = i.val) by omega),
            dif_neg (show ¬ (k.val < i.val) by omega)]
          rw [hstep M (n + 1) f ⟨k.val + 1, by omega⟩ (by show k.val + 1 < n + 1; omega)]
    · intro M n i f
      refine funext (down (n + 1) _ ?_ ?_)
      · intro k hk
        rw [hlast M (n + 1) (dlDegen M n i f) k hk]
        simp only [dlDegen, milnorDegen, dif_neg (show ¬ (k.val < i.val) by omega),
          dif_neg (show ¬ (k.val = i.val) by omega), dif_neg (show ¬ (k.val ≤ i.val) by omega)]
        rw [hlast M n f ⟨k.val - 1, by omega⟩ (by show k.val - 1 = n; omega)]
      · intro k hk ih
        rw [hstep M (n + 1) (dlDegen M n i f) k hk, ih]
        rcases Nat.lt_trichotomy k.val i.val with hA | hB | hC
        · simp only [dlDegen, milnorDegen, dif_pos hA,
            dif_pos (show k.val + 1 ≤ i.val by omega), dif_pos (show k.val ≤ i.val by omega)]
          rw [hstep M n f ⟨k.val, by omega⟩ (by show k.val < n; omega)]
        · simp only [dlDegen, milnorDegen, dif_neg (show ¬ (k.val < i.val) by omega),
            dif_pos hB, dif_neg (show ¬ (k.val + 1 ≤ i.val) by omega),
            dif_pos (show k.val ≤ i.val by omega)]
          exact M.one_mul _
        · simp only [dlDegen, milnorDegen, dif_neg (show ¬ (k.val < i.val) by omega),
            dif_neg (show ¬ (k.val = i.val) by omega),
            dif_neg (show ¬ (k.val + 1 ≤ i.val) by omega),
            dif_neg (show ¬ (k.val ≤ i.val) by omega)]
          rw [hstep M n f ⟨k.val - 1, by omega⟩ (by show k.val - 1 < n; omega)]
          exact congrArg (M.mul (f ⟨k.val - 1, by omega⟩)) (congrArg (dlToMilnor M n f)
            (Fin.ext (by show k.val + 1 - 1 = k.val - 1 + 1; omega)))
  have P3 : Pillar3GroupInverseAndBaseOrbitIdentification := by
    unfold Pillar3GroupInverseAndBaseOrbitIdentification
    exact ⟨P3a, P3b, P3c, P3d, P3e⟩
  have P4 : Pillar4MonoidVsGroupDichotomy := by
    unfold Pillar4MonoidVsGroupDichotomy
    refine ⟨fun M => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have h1a : (∀ y : Fin 2 → M.Carrier, ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y) ↔
          (∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one) := by
        constructor
        · intro hs
          have linv : ∀ a : M.Carrier, ∃ b, M.mul b a = M.one := by
            intro a
            obtain ⟨f, hf⟩ := hs (fun k => if k.val = 0 then M.one else a)
            have e0 : M.mul (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) = M.one := by
              rw [← p1 M f]
              exact congrFun hf ⟨0, by decide⟩
            have e1 : f ⟨1, by decide⟩ = a := by
              rw [← p1b M f]
              exact congrFun hf ⟨1, by decide⟩
            exact ⟨f ⟨0, by decide⟩, by rw [← e1]; exact e0⟩
          intro a
          obtain ⟨b, hb⟩ := linv a
          obtain ⟨c, hc⟩ := linv b
          have hca : c = a := by
            calc c = M.mul c M.one := (M.mul_one c).symm
              _ = M.mul c (M.mul b a) := by rw [hb]
              _ = M.mul (M.mul c b) a := (M.mul_assoc c b a).symm
              _ = M.mul M.one a := by rw [hc]
              _ = a := M.one_mul a
          refine ⟨b, hb, ?_⟩
          rw [← hca]
          exact hc
        · intro hinv y
          obtain ⟨b, hb1, _⟩ := hinv (y ⟨1, by decide⟩)
          refine ⟨fun k => if k.val = 0 then M.mul (y ⟨0, by decide⟩) b else y ⟨1, by decide⟩, ?_⟩
          funext k
          obtain ⟨k, hk⟩ := k
          interval_cases k
          · rw [p1]
            show M.mul (M.mul (y ⟨0, by decide⟩) b) (y ⟨1, by decide⟩) = y ⟨0, _⟩
            rw [M.mul_assoc, hb1, M.mul_one]
          · exact (p1b M _).trans rfl
      refine ⟨h1a, fun hinv n => ?_, fun h => h1a.mp (fun y => (h 1).2 y)⟩
      let G : GroupOps :=
        { toMonoid := M
          inv := fun a => Classical.choose (hinv a)
          mul_left_inv := fun a => (Classical.choose_spec (hinv a)).1
          mul_right_inv := fun a => (Classical.choose_spec (hinv a)).2 }
      refine ⟨fun f g hfg => ?_, fun y => ⟨milnorToDL G n y, P3b G n y⟩⟩
      calc f = milnorToDL G n (dlToMilnor G.toMonoid n f) := (P3a G n f).symm
        _ = milnorToDL G n (dlToMilnor G.toMonoid n g) := congrArg (milnorToDL G n) hfg
        _ = g := P3a G n g
    · intro f g hfg
      have e0 : f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ :=
        (p1 natAddMonoid f).symm.trans ((congrFun hfg ⟨0, by decide⟩).trans (p1 natAddMonoid g))
      have e1 : f ⟨1, by decide⟩ = g ⟨1, by decide⟩ :=
        (p1b natAddMonoid f).symm.trans ((congrFun hfg ⟨1, by decide⟩).trans (p1b natAddMonoid g))
      funext k
      obtain ⟨k, hk⟩ := k
      interval_cases k
      · omega
      · exact e1
    · refine ⟨fun k => if k.val = 0 then 0 else 1, fun f hf => ?_⟩
      have e0 : f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = 0 :=
        (p1 natAddMonoid f).symm.trans (congrFun hf ⟨0, by decide⟩)
      have e1 : f ⟨1, by decide⟩ = 1 :=
        (p1b natAddMonoid f).symm.trans (congrFun hf ⟨1, by decide⟩)
      omega
    · refine ⟨fun _ => 0, fun k => if k.val = 0 then 1 else 0, ?_, ?_⟩
      · intro h
        exact absurd (congrFun h ⟨0, by decide⟩) (by decide)
      · funext k
        obtain ⟨k, hk⟩ := k
        interval_cases k <;> rfl
    · refine ⟨fun k => if k.val = 0 then 1 else 0, fun f hf => ?_⟩
      have e0 : f ⟨0, by decide⟩ * f ⟨1, by decide⟩ = 1 :=
        (p1 natMulMonoid f).symm.trans (congrFun hf ⟨0, by decide⟩)
      have e1 : f ⟨1, by decide⟩ = 0 :=
        (p1b natMulMonoid f).symm.trans (congrFun hf ⟨1, by decide⟩)
      rw [e1, Nat.mul_zero] at e0
      exact absurd e0 (by decide)
  exact ⟨P1, P2, P3, P4⟩
