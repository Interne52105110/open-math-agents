import OMAStatements.S_mo_346063
import Mathlib

/-!
Everything is elementary algebra in the given structures. Generic lemmas (cancellation,
negation, inner product with zero, additive maps) are proved first; then the Laplacian
identity `ip (lap a) b = ip (d0s a) (d0s b) + ip (d1 a) (d1 b)` gives self-adjointness and
the harmonic characterisation by positivity. Uniqueness statements use the trick: if
`ip x1 T = ip x2 T` with `T = x1 - x2` then `ip T T = 0`, so `x1 = x2`.
-/

open OMA.S_mo_346063 in
theorem OMA.solution : type_of% @OMA.S_mo_346063.main := by
  have Radd0 : ∀ {K : Type} (R : PosRingData K) (a : K), R.add a R.zero = a := by
    intro K R a
    rw [R.add_comm]
    exact R.zero_add a
  have Rcancel : ∀ {K : Type} (R : PosRingData K) (a : K), R.add a a = a → a = R.zero := by
    intro K R a h
    have h2 : R.add (R.add a a) (R.neg a) = R.add a (R.neg a) := by rw [h]
    rw [R.add_assoc, R.add_neg, Radd0 R] at h2
    exact h2
  have add0 : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (x : V),
      M.add x M.zero = x := by
    intro K V R M x
    rw [M.add_comm]
    exact M.zero_add x
  have negadd : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (x : V),
      M.add (M.neg x) x = M.zero := by
    intro K V R M x
    rw [M.add_comm]
    exact M.add_neg x
  have Mcancel : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (x : V),
      M.add x x = x → x = M.zero := by
    intro K V R M x h
    have h2 : M.add (M.add x x) (M.neg x) = M.add x (M.neg x) := by rw [h]
    rw [M.add_assoc, M.add_neg, add0 M] at h2
    exact h2
  have eqOfSub : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (x y : V),
      M.add x (M.neg y) = M.zero → x = y := by
    intro K V R M x y h
    calc x = M.add x (M.add (M.neg y) y) := by rw [negadd M, add0 M]
      _ = M.add (M.add x (M.neg y)) y := by rw [M.add_assoc]
      _ = y := by rw [h, M.zero_add]
  have negUnique : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (x y : V),
      M.add x y = M.zero → y = M.neg x := by
    intro K V R M x y h
    calc y = M.add (M.add (M.neg x) x) y := by rw [negadd M, M.zero_add]
      _ = M.add (M.neg x) (M.add x y) := by rw [M.add_assoc]
      _ = M.neg x := by rw [h, add0 M]
  have negZero : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V),
      M.neg M.zero = M.zero := by
    intro K V R M
    exact (negUnique M M.zero M.zero (M.zero_add M.zero)).symm
  have swap4 : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (a b c d : V),
      M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
    intro K V R M a b c d
    rw [M.add_assoc a b, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d,
      ← M.add_assoc a c]
  have negAdd : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (a b : V),
      M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
    intro K V R M a b
    refine (negUnique M (M.add a b) (M.add (M.neg a) (M.neg b)) ?_).symm
    rw [swap4 M, M.add_neg, M.add_neg, M.zero_add]
  have addNegLeft : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (a b : V),
      M.add (M.add a b) (M.neg a) = b := by
    intro K V R M a b
    rw [M.add_comm a b, M.add_assoc, M.add_neg, add0 M]
  have subEq : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (x y z : V),
      M.add x (M.neg y) = z → x = M.add y z := by
    intro K V R M x y z h
    rw [← h, M.add_comm y, M.add_assoc, negadd M, add0 M]
  have ip0L : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (y : V),
      M.ip M.zero y = R.zero := by
    intro K V R M y
    apply Rcancel R
    rw [← M.ip_add_left, M.zero_add]
  have ip0R : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (x : V),
      M.ip x M.zero = R.zero := by
    intro K V R M x
    rw [M.ip_symm]
    exact ip0L M x
  have orth : ∀ {K V : Type} {R : PosRingData K} (M : InnerModData R V) (x₁ x₂ : V),
      M.ip x₁ (M.add x₁ (M.neg x₂)) = M.ip x₂ (M.add x₁ (M.neg x₂)) → x₁ = x₂ := by
    intro K V R M x₁ x₂ h
    apply eqOfSub M
    apply M.ip_self_zero
    rw [M.ip_add_left x₁ (M.neg x₂), h, ← M.ip_add_left, M.add_neg, ip0L M]
  have map0 : ∀ {K V W : Type} {R : PosRingData K} (M : InnerModData R V)
      (N : InnerModData R W) (f : V → W),
      (∀ x y, f (M.add x y) = N.add (f x) (f y)) → f M.zero = N.zero := by
    intro K V W R M N f hf
    apply Mcancel N
    rw [← hf, M.zero_add]
  have mapNeg : ∀ {K V W : Type} {R : PosRingData K} (M : InnerModData R V)
      (N : InnerModData R W) (f : V → W),
      (∀ x y, f (M.add x y) = N.add (f x) (f y)) → ∀ x, f (M.neg x) = N.neg (f x) := by
    intro K V W R M N f hf x
    apply negUnique N
    rw [← hf, M.add_neg, map0 M N f hf]
  have lapIp : ∀ {K V₀ V₁ V₂ : Type} {R : PosRingData K} {M₀ : InnerModData R V₀}
      {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂} (C : DolbeaultComplex M₀ M₁ M₂)
      (α β : V₁),
      M₁.ip (laplacian C α) β = R.add (M₀.ip (C.d₀s α) (C.d₀s β)) (M₂.ip (C.d₁ α) (C.d₁ β)) := by
    intro K V₀ V₁ V₂ R M₀ M₁ M₂ C α β
    unfold OMA.S_mo_346063.laplacian
    rw [M₁.ip_add_left, C.d₀_adj, M₁.ip_symm (C.d₁s (C.d₁ α)) β, ← C.d₁_adj, M₂.ip_symm]
  have lapAdj : ∀ {K V₀ V₁ V₂ : Type} {R : PosRingData K} {M₀ : InnerModData R V₀}
      {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂} (C : DolbeaultComplex M₀ M₁ M₂)
      (α β : V₁), M₁.ip (laplacian C α) β = M₁.ip α (laplacian C β) := by
    intro K V₀ V₁ V₂ R M₀ M₁ M₂ C α β
    rw [lapIp C α β, M₁.ip_symm α, lapIp C β α, M₀.ip_symm (C.d₀s α), M₂.ip_symm (C.d₁ α)]
  have lapAdd : ∀ {K V₀ V₁ V₂ : Type} {R : PosRingData K} {M₀ : InnerModData R V₀}
      {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂} (C : DolbeaultComplex M₀ M₁ M₂)
      (x y : V₁), laplacian C (M₁.add x y) = M₁.add (laplacian C x) (laplacian C y) := by
    intro K V₀ V₁ V₂ R M₀ M₁ M₂ C x y
    unfold OMA.S_mo_346063.laplacian
    rw [C.d₀s_add, C.d₀_add, C.d₁_add, C.d₁s_add, swap4 M₁]
  have harm : ∀ {K V₀ V₁ V₂ : Type} {R : PosRingData K} {M₀ : InnerModData R V₀}
      {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂} (C : DolbeaultComplex M₀ M₁ M₂)
      (α : V₁), laplacian C α = M₁.zero ↔ C.d₁ α = M₂.zero ∧ C.d₀s α = M₀.zero := by
    intro K V₀ V₁ V₂ R M₀ M₁ M₂ C α
    constructor
    · intro h
      have e := lapIp C α α
      rw [h, ip0L M₁] at e
      obtain ⟨h0, h2⟩ := R.nonneg_add_eq_zero _ _ (M₀.ip_nonneg _) (M₂.ip_nonneg _) e.symm
      exact ⟨M₂.ip_self_zero _ h2, M₀.ip_self_zero _ h0⟩
    · rintro ⟨h1, h0⟩
      unfold OMA.S_mo_346063.laplacian
      rw [h1, h0, map0 M₀ M₁ C.d₀ C.d₀_add, map0 M₂ M₁ C.d₁s C.d₁s_add, M₁.zero_add]
  have keyIm : ∀ {K V₀ V₁ V₂ : Type} {R : PosRingData K} {M₀ : InnerModData R V₀}
      {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂} (C : DolbeaultComplex M₀ M₁ M₂)
      (x y : V₁), laplacian C x = M₁.zero → x = laplacian C y → x = M₁.zero := by
    intro K V₀ V₁ V₂ R M₀ M₁ M₂ C x y hx hxy
    apply M₁.ip_self_zero
    have e := lapAdj C y x
    rw [← hxy, hx, ip0R M₁] at e
    exact e
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V₀ V₁ V₂ R M₀ M₁ M₂ C
    have hd0z : C.d₀ M₀.zero = M₁.zero := map0 M₀ M₁ C.d₀ C.d₀_add
    have hT : ∀ a b : V₁, laplacian C a = M₁.zero → laplacian C b = M₁.zero →
        laplacian C (M₁.add a (M₁.neg b)) = M₁.zero := by
      intro a b ha hb
      rw [lapAdd C, mapNeg M₁ M₁ (laplacian C) (lapAdd C), ha, hb, negZero M₁, M₁.zero_add]
    refine ⟨lapAdj C, fun α => lapIp C α α, harm C, ?_, ?_, ?_, ?_⟩
    · intro h β γ hh
      refine ⟨?_, ?_, ?_⟩
      · rw [M₁.ip_symm, C.d₀_adj, ((harm C h).1 hh).2, ip0R M₀]
      · rw [← C.d₁_adj, ((harm C h).1 hh).1, ip0L M₂]
      · rw [← C.d₁_adj, C.dd_zero, ip0L M₂]
    · intro h₁ h₂ β₁ β₂ γ₁ γ₂ hh₁ hh₂ E
      have projH : ∀ h β γ t, laplacian C t = M₁.zero →
          M₁.ip (M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) t = M₁.ip h t := by
        intro h β γ t ht
        rw [M₁.ip_add_left, M₁.ip_add_left, C.d₀_adj, ((harm C t).1 ht).2, ip0R M₀,
          M₁.ip_symm (C.d₁s γ), ← C.d₁_adj, ((harm C t).1 ht).1, ip0L M₂, R.zero_add, Radd0 R]
      have projD : ∀ h β γ b, laplacian C h = M₁.zero →
          M₁.ip (M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) (C.d₀ b) = M₁.ip (C.d₀ β) (C.d₀ b) := by
        intro h β γ b hh
        rw [M₁.ip_add_left, M₁.ip_add_left, M₁.ip_symm h, C.d₀_adj b, ((harm C h).1 hh).2,
          ip0R M₀, M₁.ip_symm (C.d₁s γ), ← C.d₁_adj, C.dd_zero, ip0L M₂, R.zero_add, Radd0 R]
      have projS : ∀ h β γ g, laplacian C h = M₁.zero →
          M₁.ip (M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) (C.d₁s g) =
            M₁.ip (C.d₁s γ) (C.d₁s g) := by
        intro h β γ g hh
        rw [M₁.ip_add_left, M₁.ip_add_left, ← C.d₁_adj h, ((harm C h).1 hh).1, ip0L M₂,
          ← C.d₁_adj (C.d₀ β), C.dd_zero, ip0L M₂, R.zero_add, R.zero_add]
      have e1 : h₁ = h₂ := by
        apply orth M₁
        have ht := hT h₁ h₂ hh₁ hh₂
        have a1 := projH h₁ β₁ γ₁ _ ht
        have a2 := projH h₂ β₂ γ₂ _ ht
        rw [E] at a1
        exact a1.symm.trans a2
      have e2 : C.d₀ β₁ = C.d₀ β₂ := by
        apply orth M₁
        rw [← mapNeg M₀ M₁ C.d₀ C.d₀_add, ← C.d₀_add]
        have a1 := projD h₁ β₁ γ₁ (M₀.add β₁ (M₀.neg β₂)) hh₁
        have a2 := projD h₂ β₂ γ₂ (M₀.add β₁ (M₀.neg β₂)) hh₂
        rw [E] at a1
        exact a1.symm.trans a2
      have e3 : C.d₁s γ₁ = C.d₁s γ₂ := by
        apply orth M₁
        rw [← mapNeg M₂ M₁ C.d₁s C.d₁s_add, ← C.d₁s_add]
        have a1 := projS h₁ β₁ γ₁ (M₂.add γ₁ (M₂.neg γ₂)) hh₁
        have a2 := projS h₂ β₂ γ₂ (M₂.add γ₁ (M₂.neg γ₂)) hh₂
        rw [E] at a1
        exact a1.symm.trans a2
      exact ⟨e1, e2, e3⟩
    · intro h₁ h₂ hh₁ hh₂
      unfold OMA.S_mo_346063.CohomEq
      constructor
      · rintro ⟨β, hβ⟩
        apply eqOfSub M₁
        apply M₁.ip_self_zero
        have ht := hT h₁ h₂ hh₁ hh₂
        have e : M₁.ip (M₁.add h₁ (M₁.neg h₂)) (C.d₀ β) = R.zero := by
          rw [M₁.ip_symm, C.d₀_adj, ((harm C _).1 ht).2, ip0R M₀]
        rw [← hβ] at e
        exact e
      · intro h
        rw [h]
        exact ⟨M₀.zero, by rw [M₁.add_neg, hd0z]⟩
    · intro hdec α hα
      obtain ⟨h, β, γ, hh, hαe⟩ := hdec α
      have hc : C.d₁s γ = M₁.zero := by
        have e := congrArg C.d₁ hαe
        rw [C.d₁_add, C.d₁_add, C.dd_zero, ((harm C h).1 hh).1, hα, M₂.zero_add,
          M₂.zero_add] at e
        apply M₁.ip_self_zero
        rw [← C.d₁_adj, ← e, ip0L M₂]
      rw [hc, add0 M₁] at hαe
      refine ⟨h, hh, ?_, ?_⟩
      · unfold OMA.S_mo_346063.CohomEq
        exact ⟨β, (congrArg (fun t => M₁.add t (M₁.neg h)) hαe).trans
          (addNegLeft M₁ h (C.d₀ β))⟩
      · intro h' hh' hc'
        unfold OMA.S_mo_346063.CohomEq at hc'
        obtain ⟨β', hβ'⟩ := hc'
        have hαe' := subEq M₁ _ _ _ hβ'
        have ht := hT h' h hh' hh
        have ht0 := ((harm C _).1 ht).2
        apply orth M₁
        have a1 : M₁.ip α (M₁.add h' (M₁.neg h)) = M₁.ip h (M₁.add h' (M₁.neg h)) := by
          rw [hαe, M₁.ip_add_left, C.d₀_adj, ht0, ip0R M₀, Radd0 R]
        have a2 : M₁.ip α (M₁.add h' (M₁.neg h)) = M₁.ip h' (M₁.add h' (M₁.neg h)) := by
          rw [hαe', M₁.ip_add_left, C.d₀_adj, ht0, ip0R M₀, Radd0 R]
        exact a2.symm.trans a1
  · intro K V₀ V₁ V₂ W₀ W₁ W₂ R M₀ M₁ M₂ N₀ N₁ N₂ C D S
    have h2a : ∀ α, S.star1 (laplacian C α) = laplacian D (S.star1 α) := by
      intro α
      unfold OMA.S_mo_346063.laplacian
      rw [S.star1_add, S.star1_d0, S.star0_d0s, S.star1_d1s, S.star2_d1, D.d₁s_smul, D.d₀_smul,
        ← N₁.smul_mul, ← N₁.smul_mul, S.ε₀_sq, S.ε₁_sq, N₁.smul_one, N₁.smul_one, N₁.add_comm]
    have h2b : ∀ α, laplacian C α = M₁.zero ↔ laplacian D (S.star1 α) = N₁.zero := by
      intro α
      rw [← h2a α]
      constructor
      · intro h
        rw [h]
        exact map0 M₁ N₁ S.star1 S.star1_add
      · intro h
        have e := congrArg S.inv1 h
        rw [S.inv1_star1, ← map0 M₁ N₁ S.star1 S.star1_add, S.inv1_star1] at e
        exact e
    refine ⟨h2a, h2b, ?_⟩
    intro β hβ
    refine ⟨S.inv1 β, (h2b (S.inv1 β)).2 (by rw [S.star1_inv1]; exact hβ), S.star1_inv1 β, ?_⟩
    intro α' h
    rw [← h, S.inv1_star1]
  · intro K V₀ V₁ V₂ R M₀ M₁ M₂ C GD
    have Hzero : ∀ z, (∀ h, laplacian C h = M₁.zero → M₁.ip z h = R.zero) →
        GD.H z = M₁.zero := by
      intro z hz
      apply M₁.ip_self_zero
      have e := hz (GD.H z) (GD.lap_H z)
      have e2 : M₁.ip z (GD.H z) =
          M₁.ip (M₁.add (GD.H z) (laplacian C (GD.G z))) (GD.H z) :=
        congrArg (fun t => M₁.ip t (GD.H z)) (GD.decomp z)
      rw [e2, M₁.ip_add_left, lapAdj C, GD.lap_H, ip0R M₁, Radd0 R] at e
      exact e
    have closedDecomp : ∀ α, C.d₁ α = M₂.zero →
        α = M₁.add (GD.H α) (C.d₀ (C.d₀s (GD.G α))) := by
      intro α hα
      have hd : α = M₁.add (GD.H α)
          (M₁.add (C.d₀ (C.d₀s (GD.G α))) (C.d₁s (C.d₁ (GD.G α)))) := GD.decomp α
      have e := congrArg C.d₁ hd
      rw [C.d₁_add, C.d₁_add, C.dd_zero, ((harm C _).1 (GD.lap_H α)).1, hα, M₂.zero_add,
        M₂.zero_add] at e
      have hy : C.d₁s (C.d₁ (GD.G α)) = M₁.zero := by
        apply M₁.ip_self_zero
        rw [← C.d₁_adj, ← e, ip0L M₂]
      rw [hy, add0 M₁] at hd
      exact hd
    have h3iii : ∀ β, GD.H (C.d₀ β) = M₁.zero := fun β =>
      Hzero _ (fun h hh => by rw [C.d₀_adj, ((harm C h).1 hh).2, ip0R M₀])
    refine ⟨?_, ?_, h3iii, ?_, ?_, ?_, ?_⟩
    · intro α
      have ha := GD.decomp (GD.H α)
      have e := congrArg (laplacian C) ha
      rw [lapAdd C, GD.lap_H, GD.lap_H, M₁.zero_add] at e
      have h0 := keyIm C _ _ e.symm rfl
      rw [h0, add0 M₁] at ha
      exact ha.symm
    · intro h hh
      have hd := GD.decomp h
      have e := congrArg (laplacian C) hd
      rw [lapAdd C, GD.lap_H, hh, M₁.zero_add] at e
      have h0 := keyIm C _ _ e.symm rfl
      rw [h0, add0 M₁] at hd
      exact hd.symm
    · exact fun γ => Hzero _ (fun h hh => by
        rw [M₁.ip_symm, ← C.d₁_adj, ((harm C h).1 hh).1, ip0L M₂])
    · exact fun α => Hzero _ (fun h hh => by rw [lapAdj C, hh, ip0R M₁])
    · intro α hα
      unfold OMA.S_mo_346063.CohomEq
      exact ⟨C.d₀s (GD.G α), (congrArg (fun t => M₁.add t (M₁.neg (GD.H α)))
        (closedDecomp α hα)).trans (addNegLeft M₁ _ _)⟩
    · intro α₁ α₂ hα₁ hα₂
      unfold OMA.S_mo_346063.CohomEq
      constructor
      · rintro ⟨β, hβ⟩
        apply eqOfSub M₁
        rw [← mapNeg M₁ M₁ GD.H GD.H_add, ← GD.H_add, hβ, h3iii β]
      · intro h
        refine ⟨M₀.add (C.d₀s (GD.G α₁)) (M₀.neg (C.d₀s (GD.G α₂))), ?_⟩
        rw [C.d₀_add, mapNeg M₀ M₁ C.d₀ C.d₀_add]
        have e₁ := closedDecomp α₁ hα₁
        have e₂ := closedDecomp α₂ hα₂
        calc M₁.add α₁ (M₁.neg α₂)
            = M₁.add (M₁.add (GD.H α₂) (C.d₀ (C.d₀s (GD.G α₁))))
                (M₁.neg (M₁.add (GD.H α₂) (C.d₀ (C.d₀s (GD.G α₂))))) := by
              rw [← e₂, ← h, ← e₁]
          _ = M₁.add (C.d₀ (C.d₀s (GD.G α₁))) (M₁.neg (C.d₀ (C.d₀s (GD.G α₂)))) := by
              rw [negAdd M₁, swap4 M₁, M₁.add_neg, M₁.zero_add]
  · intro K R hne
    have Rneg0 : R.neg R.zero = R.zero := by
      have e := R.add_neg R.zero
      rw [R.zero_add] at e
      exact e
    have hlap : ∀ x y, laplacian (witnessComplex R) (x, y) = (x, R.zero) := by
      intro x y
      show (R.add x R.zero, R.add R.zero R.zero) = (x, R.zero)
      rw [Radd0 R x, Radd0 R R.zero]
    have hdual : ∀ x y, laplacian (dualWitnessComplex R) (x, y) = (R.zero, y) := by
      intro x y
      show (R.add R.zero R.zero, R.add R.zero y) = (R.zero, y)
      rw [R.zero_add R.zero, R.zero_add y]
    refine ⟨hlap, hdual, ?_, by rw [hlap], ?_, ?_, rfl⟩
    · intro x y
      rw [hlap]
      show ((R.zero, x) : K × K) = laplacian (dualWitnessComplex R) (y, x)
      rw [hdual]
    · intro h
      exact hne (Prod.mk.inj h).2
    · unfold OMA.S_mo_346063.CohomEq
      rintro ⟨β, hβ⟩
      have e := congrArg Prod.snd hβ
      change R.add R.one (R.neg R.zero) = R.zero at e
      rw [Rneg0, Radd0 R] at e
      exact hne e
