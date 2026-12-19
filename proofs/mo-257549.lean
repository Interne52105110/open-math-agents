import OMAStatements.S_mo_257549
import Mathlib

/-!
Parts (1) and (2) are finite computations on the two groups of order 4 (case analysis on
the group, the inertia generator and the values of the CM type).
Part (3): each model satisfies `V (σ σ x) = F x` and `F (σInv σInv x) = V x`, hence is
superspecial, and explicit coordinate permutations give the isomorphisms with `N ⊕ N`.
Part (4a): the map `(l, r) ↦ (l + r, α l + σ(α) r)` is an isomorphism, inverted using `diffInv`.
Parts (4b), (4c): the Lie-algebra conditions transport along an equivariant isomorphism;
evaluating them on the all-ones vector gives `p * s = 1` or `p * s = ±(σ α - α)`, impossible
because `p` reduces to zero in the nontrivial ring `k` while `σ α - α` is a unit.
-/

open OMA.S_mo_257549 in
theorem OMA.solution : type_of% @OMA.S_mo_257549.main := by
  let RW : ∀ B : WittBase, CommRing B.W := fun B =>
    @CommRing.ofMinimalAxioms B.W ⟨B.add⟩ ⟨B.mul⟩ ⟨B.neg⟩ ⟨B.zero⟩ ⟨B.one⟩
      B.add_assoc B.zero_add B.add_left_neg B.mul_assoc B.mul_comm B.one_mul B.left_distrib
  have hnu : ∀ (B : WittBase) (t : B.W), B.mul B.p t ≠ B.one := by
    intro B _ h
    have h' := congrArg B.red h
    rw [B.red_mul, B.red_p, B.kZero_mul, B.red_one] at h'
    exact B.kOne_ne_kZero h'.symm
  have simB : ∀ (B : WittBase) (a b : B.W),
      B.σInv (B.mul a b) = B.mul (B.σInv a) (B.σInv b) := by
    intro B a b
    have h := B.σ_mul (B.σInv a) (B.σInv b)
    rw [B.σ_σInv, B.σ_σInv] at h
    rw [← h, B.σInv_σ]
  have hsiα : ∀ B : WittBase, B.σInv B.α = B.σ B.α := by
    intro B
    have h := B.σ_σ_α
    rw [← h, B.σInv_σ, h]
  have hsip : ∀ B : WittBase, B.σInv B.p = B.p := by
    intro B
    have h := B.σ_p
    rw [← h, B.σInv_σ, h]
  have hswap : ∀ (B : WittBase) (a b c : B.W), B.mul a (B.mul b c) = B.mul b (B.mul a c) := by
    intro B a b _
    rw [← B.mul_assoc, B.mul_comm a b, B.mul_assoc]
  have hnegm : ∀ (B : WittBase) (a b : B.W), B.neg (B.mul a b) = B.mul (B.neg a) b := by
    intro B a b
    let _ : CommRing B.W := RW B
    show -(a * b) = -a * b
    ring
  have hvcomm : ∀ (B : WittBase) (r : Nat) (a b : Fin r → B.W), vecAdd a b = vecAdd b a :=
    fun B _ _ _ => funext fun _ => B.add_comm _ _
  have hLC : ∀ (B : WittBase) (r1 r2 : Nat) (a : Fin r1 → B.W) (b : Fin r2 → B.W),
      vecLeft (vecConcat a b) = a := by
    intro _ _ _ _ _
    funext j
    exact dif_pos j.isLt
  have hRC : ∀ (B : WittBase) (r1 r2 : Nat) (a : Fin r1 → B.W) (b : Fin r2 → B.W),
      vecRight (vecConcat a b) = b := by
    intro _ r1 _ _ b
    funext j
    have hj : ¬ (r1 + j.val < r1) := by omega
    refine (dif_neg hj).trans ?_
    exact congrArg b (Fin.ext (Nat.add_sub_cancel_left _ _))
  have hLR : ∀ (B : WittBase) (r1 r2 : Nat) (x : Fin (r1 + r2) → B.W),
      vecConcat (vecLeft x) (vecRight x) = x := by
    intro _ r1 _ x
    funext i
    by_cases h : i.val < r1
    · exact dif_pos h
    · refine (dif_neg h).trans ?_
      exact congrArg x (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h)))
  have hext : ∀ (B : WittBase) (r1 r2 : Nat) (z w : Fin (r1 + r2) → B.W),
      vecLeft z = vecLeft w → vecRight z = vecRight w → z = w := by
    intro B r1 r2 z w h1 h2
    rw [← hLR B r1 r2 z, ← hLR B r1 r2 w, h1, h2]
  have hLA : ∀ (B : WittBase) (r1 r2 : Nat) (x y : Fin (r1 + r2) → B.W),
      vecLeft (vecAdd x y) = vecAdd (vecLeft x) (vecLeft y) := fun _ _ _ _ _ => rfl
  have hRA : ∀ (B : WittBase) (r1 r2 : Nat) (x y : Fin (r1 + r2) → B.W),
      vecRight (vecAdd x y) = vecAdd (vecRight x) (vecRight y) := fun _ _ _ _ _ => rfl
  have hLS : ∀ (B : WittBase) (r1 r2 : Nat) (w : B.W) (x : Fin (r1 + r2) → B.W),
      vecLeft (vecSmul w x) = vecSmul w (vecLeft x) := fun _ _ _ _ _ => rfl
  have hRS : ∀ (B : WittBase) (r1 r2 : Nat) (w : B.W) (x : Fin (r1 + r2) → B.W),
      vecRight (vecSmul w x) = vecSmul w (vecRight x) := fun _ _ _ _ _ => rfl
  have hSS : ∀ (B : WittBase) (M : DieudonneModule B),
      (∀ x, M.V (fun i => B.σ (B.σ (x i))) = M.F x) →
      (∀ x, M.F (fun i => B.σInv (B.σInv (x i))) = M.V x) → M.isSuperspecial := by
    intro _ _ h1 h2 _
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, h1 x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, h2 x⟩
  have htransInv : ∀ (B : WittBase) (M M' : DieudonneModule B) (e : DieudonneIso M M')
      (a : (Fin M.rank → B.W) → (Fin M.rank → B.W))
      (a' : (Fin M'.rank → B.W) → (Fin M'.rank → B.W)),
      (∀ x, e.toFun (a x) = a' (e.toFun x)) → ∀ (c : B.W) (x : Fin M.rank → B.W),
      (∃ y, M'.V y = vecAdd (a' (e.toFun x)) (vecSmul c (e.toFun x))) →
      ∃ y, M.V y = vecAdd (a x) (vecSmul c x) := by
    intro _ M _ e a _ ha c x h
    obtain ⟨y, hy⟩ := h
    refine ⟨e.invFun y, ?_⟩
    have h1 : e.toFun (M.V (e.invFun y)) = e.toFun (vecAdd (a x) (vecSmul c x)) := by
      rw [e.map_V, e.right_inv, hy, e.map_add, e.map_smul, ha]
    have h2 := congrArg e.invFun h1
    rwa [e.left_inv, e.left_inv] at h2
  have htransInv0 : ∀ (B : WittBase) (M M' : DieudonneModule B) (e : DieudonneIso M M')
      (a : (Fin M.rank → B.W) → (Fin M.rank → B.W))
      (a' : (Fin M'.rank → B.W) → (Fin M'.rank → B.W)),
      (∀ x, e.toFun (a x) = a' (e.toFun x)) → ∀ (x : Fin M.rank → B.W),
      (∃ y, M'.V y = a' (e.toFun x)) → ∃ y, M.V y = a x := by
    intro _ M _ e a _ ha x h
    obtain ⟨y, hy⟩ := h
    refine ⟨e.invFun y, ?_⟩
    have h1 : e.toFun (M.V (e.invFun y)) = e.toFun (a x) := by
      rw [e.map_V, e.right_inv, hy, ha]
    have h2 := congrArg e.invFun h1
    rwa [e.left_inv, e.left_inv] at h2
  have hkeyA : ∀ (B : WittBase) (s : B.W),
      B.mul B.p s = B.add (B.mul B.α B.one) (B.mul (B.neg (B.σ B.α)) B.one) → False := by
    intro B s h
    let _ : CommRing B.W := RW B
    have hd : B.diffInv * (B.σ B.α + -B.α) = 1 := B.diffInv_mul
    have hw : B.p * s = B.α * 1 + -B.σ B.α * 1 := h
    exact hnu B (-(B.diffInv * s))
      (show B.p * -(B.diffInv * s) = 1 by linear_combination (-B.diffInv) * hw + hd)
  have hkeyB : ∀ (B : WittBase) (s : B.W),
      B.mul B.p s = B.add (B.mul (B.σ B.α) B.one) (B.mul (B.neg B.α) B.one) → False := by
    intro B s h
    let _ : CommRing B.W := RW B
    have hd : B.diffInv * (B.σ B.α + -B.α) = 1 := B.diffInv_mul
    have hw : B.p * s = B.σ B.α * 1 + -B.α * 1 := h
    exact hnu B (B.diffInv * s)
      (show B.p * (B.diffInv * s) = 1 by linear_combination B.diffInv * hw + hd)
  have hquadG : ∀ (B : WittBase) (c y : B.W), (c = B.α ∨ c = B.σ B.α) →
      B.mul c (B.mul c y) = B.add (B.mul (B.add B.α (B.σ B.α)) (B.mul c y))
        (B.neg (B.mul (B.mul B.α (B.σ B.α)) y)) := by
    intro B c y hc
    let _ : CommRing B.W := RW B
    show c * (c * y) = (B.α + B.σ B.α) * (c * y) + -(B.α * B.σ B.α * y)
    rcases hc with rfl | rfl <;> ring
  have hcF : ∀ (B : WittBase) (c d y : B.W), B.σ c = d →
      B.mul B.p (B.σ (B.mul c y)) = B.mul d (B.mul B.p (B.σ y)) := by
    intro B _ _ _ h
    rw [B.σ_mul, h]
    exact hswap B _ _ _
  have hcF1 : ∀ (B : WittBase) (c d y : B.W), B.σ c = d →
      B.σ (B.mul c y) = B.mul d (B.σ y) := by
    intro B _ _ _ h
    rw [B.σ_mul, h]
  have hcV : ∀ (B : WittBase) (c d y : B.W), B.σInv c = d →
      B.mul B.p (B.σInv (B.mul c y)) = B.mul d (B.mul B.p (B.σInv y)) := by
    intro B _ _ _ h
    rw [simB, h]
    exact hswap B _ _ _
  have hcV1 : ∀ (B : WittBase) (c d y : B.W), B.σInv c = d →
      B.σInv (B.mul c y) = B.mul d (B.σInv y) := by
    intro _ _ _ _ h
    rw [simB, h]
  have kC : ∀ n : Nat, n < 4 → n ≠ 0 → (n + n) % 4 = 0 → n ≠ 2 → False := by
    decide
  have ext4 : ∀ {β : Type} {f g : Fin 4 → β}, f 0 = g 0 → f 1 = g 1 → f 2 = g 2 → f 3 = g 3 →
      f = g := by
    intro _ _ _ h0 h1 h2 h3
    funext i
    fin_cases i
    exacts [h0, h1, h2, h3]
  have ext2 : ∀ {β : Type} {f g : Fin 2 → β}, f 0 = g 0 → f 1 = g 1 → f = g := by
    intro _ _ _ h0 h1
    funext i
    fin_cases i
    exacts [h0, h1]
  have kf : ∀ {α : Type} (m : α → Bool) (a b c d : α), m a ≠ m c → m b ≠ m d →
      (List.filter m [a, b, c, d]).length = 2 := by
    intro _ m a b c d h1 h2
    simp only [List.filter_cons, List.filter_nil]
    revert h1 h2
    cases m a <;> cases m b <;> cases m c <;> cases m d <;> simp
  let P1 : ∀ B : WittBase, DieudonneIso (case1Model B)
      (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) := fun B =>
    { toFun := fun (x : Fin 4 → B.W) => ![x 0, x 3, x 2, x 1]
      invFun := fun (x : Fin 4 → B.W) => ![x 0, x 3, x 2, x 1]
      left_inv := fun _ => ext4 rfl rfl rfl rfl
      right_inv := fun _ => ext4 rfl rfl rfl rfl
      map_add := fun _ _ => ext4 rfl rfl rfl rfl
      map_smul := fun _ _ => ext4 rfl rfl rfl rfl
      map_F := fun _ => ext4 rfl rfl rfl rfl
      map_V := fun _ => ext4 rfl rfl rfl rfl }
  let P2 : ∀ B : WittBase, DieudonneIso (serreTensorUnram (supersingularRank2 B))
      (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) := fun B =>
    { toFun := fun (x : Fin 4 → B.W) => ![x 0, x 3, x 2, x 1]
      invFun := fun (x : Fin 4 → B.W) => ![x 0, x 3, x 2, x 1]
      left_inv := fun _ => ext4 rfl rfl rfl rfl
      right_inv := fun _ => ext4 rfl rfl rfl rfl
      map_add := fun _ _ => ext4 rfl rfl rfl rfl
      map_smul := fun _ _ => ext4 rfl rfl rfl rfl
      map_F := fun _ => ext4 rfl rfl rfl rfl
      map_V := fun _ => ext4 rfl rfl rfl rfl }
  let P3 : ∀ B : WittBase, DieudonneIso (case2Sig20Model B)
      (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) := fun B =>
    { toFun := fun (x : Fin 4 → B.W) => ![x 0, x 2, x 1, x 3]
      invFun := fun (x : Fin 4 → B.W) => ![x 0, x 2, x 1, x 3]
      left_inv := fun _ => ext4 rfl rfl rfl rfl
      right_inv := fun _ => ext4 rfl rfl rfl rfl
      map_add := fun _ _ => ext4 rfl rfl rfl rfl
      map_smul := fun _ _ => ext4 rfl rfl rfl rfl
      map_F := fun _ => ext4 rfl rfl rfl rfl
      map_V := fun _ => ext4 rfl rfl rfl rfl }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1a)
  · have n0 : @Ne (Bool × Bool) (true, false) (false, false) := by decide
    have q2 : ∀ n : Nat, n < 3 → ((n * n : Nat) : Int) % 3 ≠ 2 % 3 := by decide
    exact ⟨⟨2, 3, by decide, by decide, ⟨.V4, (true, false), n0, rfl⟩, rfl,
      Or.inl ⟨rfl, ⟨by decide, by rintro ⟨x, hx⟩; exact q2 x.val x.isLt hx⟩,
        by unfold isRamifiedAt3; decide⟩⟩, rfl⟩
  -- (1b)
  · have n1 : @Ne (Bool × Bool) (false, true) (false, false) := by decide
    have n2 : @Ne (Bool × Bool) (false, true) (true, false) := by decide
    have q1 : ∀ n : Nat, n < 3 → ((n * n : Nat) : Int) % 3 ≠ -1 % 3 := by decide
    exact ⟨⟨3, 1, by decide, by decide, ⟨.V4, (false, true), n1, rfl⟩, rfl,
      Or.inr ⟨n2, by unfold isRamifiedAt3; decide,
        ⟨by decide, by rintro ⟨x, hx⟩; exact q1 x.val x.isLt hx⟩⟩⟩, n2⟩
  -- (1c)
  · intro D hD
    obtain ⟨G, g, hne, hsq⟩ := D
    cases G
    · exact (kC (Fin.val g) (Fin.isLt g) (fun h => hne (Fin.ext h)) (congrArg Fin.val hsq)
        (fun h => hD (Fin.ext h))).elim
    · rfl
  -- (2a)
  · intro D Φ
    obtain ⟨G, _, _, _⟩ := D
    cases G
    · have hc : Φ.card = 2 :=
        kf Φ.mem _ _ _ _ (Φ.partition ⟨0, by decide⟩) (Φ.partition ⟨1, by decide⟩)
      unfold ShimuraTaniyamaSlopeIsHalf
      rw [hc]
      decide
    · have hc : Φ.card = 2 :=
        kf Φ.mem _ _ _ _ (Φ.partition (false, false)) (Φ.partition (false, true))
      unfold ShimuraTaniyamaSlopeIsHalf
      rw [hc]
      decide
  -- (2b)
  · intro D hD Φ
    obtain ⟨G, g, _, _⟩ := D
    cases G
    · have hD' : g = GaloisGroup4.conj .C4 := hD
      subst hD'
      obtain ⟨m, hp⟩ := Φ
      have h0 : m (⟨0, by decide⟩ : Fin 4) ≠ m (⟨2, by decide⟩ : Fin 4) := hp ⟨0, by decide⟩
      have h1 : m (⟨1, by decide⟩ : Fin 4) ≠ m (⟨3, by decide⟩ : Fin 4) := hp ⟨1, by decide⟩
      have hm : m = fun (g : Fin 4) =>
          ![m ⟨0, by decide⟩, m ⟨1, by decide⟩, m ⟨2, by decide⟩, m ⟨3, by decide⟩] g :=
        ext4 rfl rfl rfl rfl
      generalize m ⟨0, by decide⟩ = b0 at hm h0
      generalize m ⟨1, by decide⟩ = b1 at hm h1
      generalize m ⟨2, by decide⟩ = b2 at hm h0
      generalize m ⟨3, by decide⟩ = b3 at hm h1
      subst hm
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        first | exact (h0 rfl).elim | exact (h1 rfl).elim | rfl
    · have hD' : g = GaloisGroup4.conj .V4 := hD
      subst hD'
      obtain ⟨m, hp⟩ := Φ
      have h0 : m (false, false) ≠ m (true, false) := hp (false, false)
      have h1 : m (false, true) ≠ m (true, true) := hp (false, true)
      have hm : m = fun (g : Bool × Bool) => cond g.1 (cond g.2 (m (true, true)) (m (true, false)))
          (cond g.2 (m (false, true)) (m (false, false))) :=
        funext fun (g : Bool × Bool) => by
          obtain ⟨a, b⟩ := g
          cases a <;> cases b <;> rfl
      generalize m (false, false) = b0 at hm h0
      generalize m (false, true) = b1 at hm h1
      generalize m (true, false) = b2 at hm h0
      generalize m (true, true) = b3 at hm h1
      subst hm
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        first | exact (h0 rfl).elim | exact (h1 rfl).elim | rfl
  -- (2c)
  · intro D hD
    obtain ⟨G, g, hne, hsq⟩ := D
    cases G
    · exact (kC (Fin.val g) (Fin.isLt g) (fun h => hne (Fin.ext h)) (congrArg Fin.val hsq)
        (fun h => hD (Fin.ext h))).elim
    · have pE : ∀ g : Bool × Bool, (fun (g : Bool × Bool) => g.1 == g.2) g ≠
          (fun (g : Bool × Bool) => g.1 == g.2) (GaloisGroup4.mul .V4 (GaloisGroup4.conj .V4) g) := by
        intro g
        obtain ⟨a, b⟩ := g
        cases a <;> cases b <;> decide
      have pN : ∀ g : Bool × Bool, (fun (g : Bool × Bool) => !g.1) g ≠
          (fun (g : Bool × Bool) => !g.1) (GaloisGroup4.mul .V4 (GaloisGroup4.conj .V4) g) := by
        intro g
        obtain ⟨a, b⟩ := g
        cases a <;> cases b <;> decide
      obtain ⟨a, b⟩ := g
      cases a <;> cases b
      · exact (hne rfl).elim
      · exact ⟨⟨⟨fun (g : Bool × Bool) => g.1 == g.2, pE⟩, rfl⟩,
          ⟨⟨fun (g : Bool × Bool) => !g.1, pN⟩, rfl⟩⟩
      · exact (hD rfl).elim
      · exact ⟨⟨⟨fun (g : Bool × Bool) => !g.1, pN⟩, rfl⟩,
          ⟨⟨fun (g : Bool × Bool) => g.1 == g.2, pE⟩, rfl⟩⟩
  -- (3)
  · intro B
    refine ⟨hSS B _ ?_ ?_, hSS B _ ?_ ?_, hSS B _ ?_ ?_, ⟨P1 B⟩, ⟨P2 B⟩, ⟨P3 B⟩⟩
    · exact fun _ => ext4 (congrArg (B.mul B.p) (B.σInv_σ _)) (B.σInv_σ _)
        (congrArg (B.mul B.p) (B.σInv_σ _)) (B.σInv_σ _)
    · exact fun _ => ext4 (congrArg (B.mul B.p) (B.σ_σInv _)) (B.σ_σInv _)
        (congrArg (B.mul B.p) (B.σ_σInv _)) (B.σ_σInv _)
    · exact fun _ => ext4 (congrArg (B.mul B.p) (B.σInv_σ _)) (B.σInv_σ _)
        (congrArg (B.mul B.p) (B.σInv_σ _)) (B.σInv_σ _)
    · exact fun _ => ext4 (congrArg (B.mul B.p) (B.σ_σInv _)) (B.σ_σInv _)
        (congrArg (B.mul B.p) (B.σ_σInv _)) (B.σ_σInv _)
    · exact fun _ => ext4 (congrArg (B.mul B.p) (B.σInv_σ _)) (congrArg (B.mul B.p) (B.σInv_σ _))
        (B.σInv_σ _) (B.σInv_σ _)
    · exact fun _ => ext4 (congrArg (B.mul B.p) (B.σ_σInv _)) (congrArg (B.mul B.p) (B.σ_σInv _))
        (B.σ_σInv _) (B.σ_σInv _)
  -- (4a)
  · intro B N AN
    let _ : CommRing B.W := RW B
    have eA : ∀ a b : B.W, B.add a b = a + b := fun _ _ => rfl
    have eM : ∀ a b : B.W, B.mul a b = a * b := fun _ _ => rfl
    have eN : ∀ a : B.W, B.neg a = -a := fun _ => rfl
    have hd : B.diffInv * (B.σ B.α + -B.α) = 1 := B.diffInv_mul
    obtain ⟨T, hT⟩ : ∃ T : (Fin (N.rank + N.rank) → B.W) → (Fin (N.rank + N.rank) → B.W),
        ∀ x, T x = vecConcat (vecAdd (vecLeft x) (vecRight x))
          (vecAdd (vecSmul B.α (vecLeft x)) (vecSmul (B.σ B.α) (vecRight x))) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : (Fin (N.rank + N.rank) → B.W) → (Fin N.rank → B.W),
        ∀ y, D y = vecSmul B.diffInv (vecAdd (vecRight y) (vecNeg (vecSmul B.α (vecLeft y)))) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : (Fin (N.rank + N.rank) → B.W) → (Fin (N.rank + N.rank) → B.W),
        ∀ y, S y = vecConcat (vecAdd (vecLeft y) (vecNeg (D y))) (D y) :=
      ⟨_, fun _ => rfl⟩
    have hTS : ∀ x, S (T x) = x := by
      intro x
      apply hext
      · simp only [hS, hT, hD, hLC, hRC]
        funext i
        simp only [vecAdd, vecSmul, vecNeg, eA, eM, eN]
        linear_combination (-(vecRight x i)) * hd
      · simp only [hS, hT, hD, hLC, hRC]
        funext i
        simp only [vecAdd, vecSmul, vecNeg, eA, eM, eN]
        linear_combination (vecRight x i) * hd
    have hST : ∀ y, T (S y) = y := by
      intro y
      apply hext
      · simp only [hT, hS, hLC, hRC]
        funext i
        simp only [vecAdd, vecNeg, eA, eN]
        ring
      · simp only [hT, hS, hD, hLC, hRC]
        funext i
        simp only [vecAdd, vecSmul, vecNeg, eA, eM, eN]
        linear_combination (vecRight y i - B.α * vecLeft y i) * hd
    have hTadd : ∀ x y : Fin (N.rank + N.rank) → B.W, T (vecAdd x y) = vecAdd (T x) (T y) := by
      intro _ _
      apply hext
      · simp only [hT, hLC, hLA, hRA]
        funext i
        simp only [vecAdd, eA]
        ring
      · simp only [hT, hRC, hLA, hRA]
        funext i
        simp only [vecAdd, vecSmul, eA, eM]
        ring
    have hTsmul : ∀ (w : B.W) (x : Fin (N.rank + N.rank) → B.W),
        T (vecSmul w x) = vecSmul w (T x) := by
      intro _ _
      apply hext
      · simp only [hT, hLC, hLS, hRS]
        funext i
        simp only [vecAdd, vecSmul, eA, eM]
        ring
      · simp only [hT, hRC, hLS, hRS]
        funext i
        simp only [vecAdd, vecSmul, eA, eM]
        ring
    have hTF : ∀ x : Fin (N.rank + N.rank) → B.W,
        T (vecConcat (N.F (vecRight x)) (N.F (vecLeft x))) =
          vecConcat (N.F (vecLeft (T x))) (N.F (vecRight (T x))) := by
      intro _
      simp only [hT, hLC, hRC, N.F_add, N.F_smul, B.σ_σ_α]
      exact congrArg₂ vecConcat (hvcomm B _ _ _) (hvcomm B _ _ _)
    have hTV : ∀ x : Fin (N.rank + N.rank) → B.W,
        T (vecConcat (N.V (vecRight x)) (N.V (vecLeft x))) =
          vecConcat (N.V (vecLeft (T x))) (N.V (vecRight (T x))) := by
      intro _
      simp only [hT, hLC, hRC, N.V_add, N.V_smul, hsiα B, B.σInv_σ]
      exact congrArg₂ vecConcat (hvcomm B _ _ _) (hvcomm B _ _ _)
    have hTpi : ∀ x : Fin (N.rank + N.rank) → B.W,
        T (vecConcat (AN.piAct (vecLeft x)) (AN.piAct (vecRight x))) =
          vecConcat (AN.piAct (vecLeft (T x))) (AN.piAct (vecRight (T x))) := by
      intro _
      simp only [hT, hLC, hRC, AN.pi_add, AN.pi_smul]
    exact ⟨⟨⟨T, S, hTS, hST, hTadd, hTsmul, hTF, hTV⟩, hTpi⟩⟩
  -- (4a')
  · intro B
    let AN : RamifiedQuadAction (supersingularRank2 B) :=
      { piAct := fun (x : Fin 2 → B.W) => ![B.mul B.p (x 1), x 0]
        pi_add := fun _ _ => ext2 (B.left_distrib _ _ _) rfl
        pi_smul := fun _ _ => ext2 (hswap B _ _ _) rfl
        pi_sq := fun _ => ext2 rfl rfl
        pi_comm_F := fun _ => ext2 rfl (hcF1 B B.p B.p _ B.σ_p)
        pi_comm_V := fun _ => ext2 rfl (hcV1 B B.p B.p _ (hsip B)) }
    refine ⟨AN, ?_⟩
    intro x
    exact ⟨fun i => B.σ (x i), ext2 (congrArg (B.mul B.p) (B.σInv_σ _)) (B.σInv_σ _)⟩
  -- (4b)
  · intro B N AN hK e
    have hsumK : ∀ z : Fin (N.rank + N.rank) → B.W, ∃ y : Fin (N.rank + N.rank) → B.W,
        vecConcat (N.V (vecLeft y)) (N.V (vecRight y)) =
          vecConcat (AN.piAct (vecLeft z)) (AN.piAct (vecRight z)) := by
      intro z
      obtain ⟨y1, h1⟩ := hK (vecLeft z)
      obtain ⟨y2, h2⟩ := hK (vecRight z)
      exact ⟨vecConcat y1 y2, by rw [hLC, hRC, h1, h2]⟩
    obtain ⟨y, hy⟩ := htransInv0 B _ _ e.iso _ _ e.map_pi (fun _ => B.one) (hsumK _)
    exact hnu B _ (congrFun hy ⟨1, (by decide : 1 < 4)⟩)
  -- (4c)
  · intro B N AN hpure e
    rcases hpure with hp0 | hp1
    · have hsum : ∀ z : Fin (N.rank + N.rank) → B.W, ∃ y : Fin (N.rank + N.rank) → B.W,
          vecConcat (N.V (vecLeft y)) (N.V (vecRight y)) =
            vecAdd (vecConcat (AN.alphaAct (vecLeft z)) (AN.alphaAct (vecRight z)))
              (vecSmul (B.neg B.α) z) := by
        intro z
        obtain ⟨y1, h1⟩ := hp0 (vecLeft z)
        obtain ⟨y2, h2⟩ := hp0 (vecRight z)
        refine ⟨vecConcat y1 y2, ?_⟩
        apply hext
        · simp only [hLC, hLA, hLS, h1]
          exact congrArg (vecAdd _) (funext fun _ => hnegm B _ _)
        · simp only [hRC, hRA, hRS, h2]
          exact congrArg (vecAdd _) (funext fun _ => hnegm B _ _)
      obtain ⟨y, hy⟩ :=
        htransInv B _ _ e.iso _ _ e.map_alpha (B.neg B.α) (fun _ => B.one) (hsum _)
      exact hkeyB B _ (congrFun hy ⟨2, (by decide : 2 < 4)⟩)
    · have hsum : ∀ z : Fin (N.rank + N.rank) → B.W, ∃ y : Fin (N.rank + N.rank) → B.W,
          vecConcat (N.V (vecLeft y)) (N.V (vecRight y)) =
            vecAdd (vecConcat (AN.alphaAct (vecLeft z)) (AN.alphaAct (vecRight z)))
              (vecSmul (B.neg (B.σ B.α)) z) := by
        intro z
        obtain ⟨y1, h1⟩ := hp1 (vecLeft z)
        obtain ⟨y2, h2⟩ := hp1 (vecRight z)
        refine ⟨vecConcat y1 y2, ?_⟩
        apply hext
        · simp only [hLC, hLA, hLS, h1]
          exact congrArg (vecAdd _) (funext fun _ => hnegm B _ _)
        · simp only [hRC, hRA, hRS, h2]
          exact congrArg (vecAdd _) (funext fun _ => hnegm B _ _)
      obtain ⟨y, hy⟩ :=
        htransInv B _ _ e.iso _ _ e.map_alpha (B.neg (B.σ B.α)) (fun _ => B.one) (hsum _)
      exact hkeyA B _ (congrFun hy ⟨0, (by decide : 0 < 4)⟩)
  -- (4c')
  · intro B
    let _ : CommRing B.W := RW B
    let A0 : UnramifiedQuadAction (supersingularRank2 B) :=
      { alphaAct := fun (x : Fin 2 → B.W) => ![B.mul B.α (x 0), B.mul (B.σ B.α) (x 1)]
        alpha_add := fun _ _ => ext2 (B.left_distrib _ _ _) (B.left_distrib _ _ _)
        alpha_smul := fun _ _ => ext2 (hswap B _ _ _) (hswap B _ _ _)
        alpha_quad := fun _ => ext2 (hquadG B _ _ (Or.inl rfl)) (hquadG B _ _ (Or.inr rfl))
        alpha_comm_F := fun _ => ext2 (hcF B _ _ _ B.σ_σ_α) (hcF1 B _ _ _ rfl)
        alpha_comm_V := fun _ => ext2 (hcV B _ _ _ (B.σInv_σ _)) (hcV1 B _ _ _ (hsiα B)) }
    let A1 : UnramifiedQuadAction (supersingularRank2 B) :=
      { alphaAct := fun (x : Fin 2 → B.W) => ![B.mul (B.σ B.α) (x 0), B.mul B.α (x 1)]
        alpha_add := fun _ _ => ext2 (B.left_distrib _ _ _) (B.left_distrib _ _ _)
        alpha_smul := fun _ _ => ext2 (hswap B _ _ _) (hswap B _ _ _)
        alpha_quad := fun _ => ext2 (hquadG B _ _ (Or.inr rfl)) (hquadG B _ _ (Or.inl rfl))
        alpha_comm_F := fun _ => ext2 (hcF B _ _ _ rfl) (hcF1 B _ _ _ B.σ_σ_α)
        alpha_comm_V := fun _ => ext2 (hcV B _ _ _ (hsiα B)) (hcV1 B _ _ _ (B.σInv_σ _)) }
    refine ⟨A0, A1, ⟨⟨P1 B, fun _ => ext4 rfl rfl rfl rfl⟩⟩, ?_⟩
    intro e
    have hPA1 : ∀ x : Fin 2 → B.W, ∃ y : Fin 2 → B.W, (supersingularRank2 B).V y =
        vecAdd (A1.alphaAct x) (vecSmul (B.neg (B.σ B.α)) x) := by
      intro x
      refine ⟨![B.σ (B.add (B.mul B.α (x 1)) (B.mul (B.neg (B.σ B.α)) (x 1))), B.σ B.zero],
        ext2 ?_ (B.σInv_σ _)⟩
      show B.p * B.σInv (B.σ 0) = B.σ B.α * x 0 + -B.σ B.α * x 0
      rw [B.σInv_σ]
      ring
    obtain ⟨y, hy⟩ :=
      htransInv B _ _ e.iso _ _ e.map_alpha (B.neg (B.σ B.α)) (fun _ => B.one) (hPA1 _)
    exact hkeyA B _ (congrFun hy (0 : Fin 2))
