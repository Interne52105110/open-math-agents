import OMAStatements.S_mo_235208
import Mathlib

/-!
All parts are elementary. We first derive the basic additive-group facts for the abstract
modules (cancellation, `c • 0 = 0`, `0 • x = 0`, `(-c) • x = -(c • x)`, additive maps send
`0` to `0`), then prove each spectral statement directly; the circle statements reduce to
the explicit description of the spectrum of `circleDirac s` and `omega`.
-/

open OMA.S_mo_235208 in
theorem OMA.solution : type_of% @OMA.S_mo_235208.main := by
  have hcan : ∀ {K V : Type} {R : CommRingData K} (M : ModData R V) (x y : V),
      M.add x y = x → y = M.zero := by
    intro K V R M x y h
    calc y = M.add M.zero y := (M.zero_add y).symm
      _ = M.add (M.add x (M.neg x)) y := by rw [M.add_neg]
      _ = M.add (M.add (M.neg x) x) y := by rw [M.add_comm x (M.neg x)]
      _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
      _ = M.add (M.neg x) x := by rw [h]
      _ = M.add x (M.neg x) := M.add_comm _ _
      _ = M.zero := M.add_neg x
  have hadd0 : ∀ {K V W : Type} {R : CommRingData K} (M : ModData R V) (N : ModData R W)
      (f : V → W), (∀ x y, f (M.add x y) = N.add (f x) (f y)) → f M.zero = N.zero := by
    intro K V W R M N f hf
    have h := hf M.zero M.zero
    rw [M.zero_add] at h
    exact hcan N _ _ h.symm
  have hsz : ∀ {K V : Type} {R : CommRingData K} (M : ModData R V) (c : K),
      M.smul c M.zero = M.zero := by
    intro K V R M c
    have h := M.smul_add c M.zero M.zero
    rw [M.zero_add] at h
    exact hcan M _ _ h.symm
  have hzs : ∀ {K V : Type} {R : CommRingData K} (M : ModData R V) (x : V),
      M.smul R.zero x = M.zero := by
    intro K V R M x
    have h := M.add_smul R.zero R.zero x
    rw [R.zero_add] at h
    exact hcan M _ _ h.symm
  have hnegs : ∀ {K V : Type} {R : CommRingData K} (M : ModData R V) (c : K) (x : V),
      M.smul (R.neg c) x = M.neg (M.smul c x) := by
    intro K V R M c x
    calc M.smul (R.neg c) x = M.add M.zero (M.smul (R.neg c) x) := (M.zero_add _).symm
      _ = M.add (M.add (M.neg (M.smul c x)) (M.smul c x)) (M.smul (R.neg c) x) := by
          rw [M.add_comm (M.neg (M.smul c x)) (M.smul c x), M.add_neg]
      _ = M.add (M.neg (M.smul c x)) (M.add (M.smul c x) (M.smul (R.neg c) x)) :=
          M.add_assoc _ _ _
      _ = M.neg (M.smul c x) := by
          rw [← M.add_smul, R.add_neg, hzs M x, M.add_comm, M.zero_add]
  have hnegneg : ∀ {K V : Type} {R : CommRingData K} (M : ModData R V) (x : V),
      M.neg (M.neg x) = x := by
    intro K V R M x
    calc M.neg (M.neg x) = M.add M.zero (M.neg (M.neg x)) := (M.zero_add _).symm
      _ = M.add (M.add x (M.neg x)) (M.neg (M.neg x)) := by rw [M.add_neg]
      _ = M.add x (M.add (M.neg x) (M.neg (M.neg x))) := M.add_assoc _ _ _
      _ = x := by rw [M.add_neg, M.add_comm, M.zero_add]
  have hnegnegR : ∀ {K : Type} (R : CommRingData K) (c : K), R.neg (R.neg c) = c := by
    intro K R c
    calc R.neg (R.neg c) = R.add R.zero (R.neg (R.neg c)) := (R.zero_add _).symm
      _ = R.add (R.add c (R.neg c)) (R.neg (R.neg c)) := by rw [R.add_neg]
      _ = R.add c (R.add (R.neg c) (R.neg (R.neg c))) := R.add_assoc _ _ _
      _ = c := by rw [R.add_neg, R.add_comm, R.zero_add]
  have hsub : ∀ {K V : Type} {R : CommRingData K} (M : ModData R V) (a b d : V),
      M.add a b = d ↔ a = M.add d (M.neg b) := by
    intro K V R M a b d
    constructor
    · rintro rfl
      rw [M.add_assoc, M.add_neg, M.add_comm, M.zero_add]
    · rintro rfl
      rw [M.add_assoc, M.add_comm (M.neg b) b, M.add_neg, M.add_comm, M.zero_add]
  -- Part 1a
  have hgauge : ∀ {K V W : Type} {R : CommRingData K} {M : ModData R V} {N : ModData R W}
      (D₁ : LinOp M) (D₂ : LinOp N) (U : GaugeEquiv D₁ D₂) (lam : K),
      (∀ v, Eigenspace D₁ lam v ↔ Eigenspace D₂ lam (U.toFun v)) ∧
      (IsEigenvalue D₁ lam ↔ IsEigenvalue D₂ lam) := by
    intro K V W R M N D₁ D₂ U lam
    have hinj : ∀ a b, U.toFun a = U.toFun b → a = b := fun a b h => by
      rw [← U.left_inv a, h, U.left_inv]
    have hE : ∀ v, Eigenspace D₁ lam v ↔ Eigenspace D₂ lam (U.toFun v) := by
      intro v
      unfold Eigenspace
      constructor
      · intro h
        rw [← U.intertwine, h, U.map_smul]
      · intro h
        apply hinj
        rw [U.intertwine, h, U.map_smul]
    refine ⟨hE, ?_⟩
    constructor
    · rintro ⟨v, hv0, hv⟩
      refine ⟨U.toFun v, ?_, (hE v).1 hv⟩
      intro h
      apply hv0
      apply hinj
      rw [h, hadd0 M N U.toFun U.map_add]
    · rintro ⟨w, hw0, hw⟩
      refine ⟨U.invFun w, ?_, ?_⟩
      · intro h
        apply hw0
        rw [← U.right_inv w, h, hadd0 M N U.toFun U.map_add]
      · rw [hE, U.right_inv]
        exact hw
  -- Part 1b
  have hcharge : ∀ {K V : Type} {R : CommRingData K} {M : ModData R V}
      (D : LinOp M) (J : ChargeConj D) (lam : K),
      (∀ v, Eigenspace D lam v → Eigenspace D (J.σ lam) (J.toFun v)) ∧
      (J.σ lam = lam → IsEigenvalue D lam → ∃ v, v ≠ M.zero ∧ Eigenspace D lam (J.toFun v)) := by
    intro K V R M D J lam
    have hJ : ∀ v, Eigenspace D lam v → Eigenspace D (J.σ lam) (J.toFun v) := by
      intro v hv
      unfold Eigenspace at hv ⊢
      rw [← J.comm, hv, J.map_smul]
    refine ⟨hJ, ?_⟩
    rintro hσ ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    have := hJ v hv
    rw [hσ] at this
    exact this
  -- Part 1c
  have hchirE : ∀ {K V : Type} {R : CommRingData K} {M : ModData R V}
      (D : LinOp M) (Γ : ChiralityOp D) (lam : K) (v : V),
      Eigenspace D lam v → Eigenspace D (R.neg lam) (Γ.toFun v) := by
    intro K V R M D Γ lam v hv
    unfold Eigenspace at hv ⊢
    have h1 := Γ.anticomm v
    rw [hv, Γ.map_smul] at h1
    rw [hnegs, h1, hnegneg]
  have hchir : ∀ {K V : Type} {R : CommRingData K} {M : ModData R V}
      (D : LinOp M) (Γ : ChiralityOp D) (lam : K),
      IsEigenvalue D lam ↔ IsEigenvalue D (R.neg lam) := by
    intro K V R M D Γ lam
    have hne : ∀ v, v ≠ M.zero → Γ.toFun v ≠ M.zero := by
      intro v hv0 h
      apply hv0
      calc v = Γ.invFun (Γ.toFun v) := (Γ.left_inv v).symm
        _ = Γ.invFun (Γ.toFun M.zero) := by rw [h, hadd0 M M Γ.toFun Γ.map_add]
        _ = M.zero := Γ.left_inv _
    constructor
    · rintro ⟨v, hv0, hv⟩
      exact ⟨Γ.toFun v, hne v hv0, hchirE D Γ lam v hv⟩
    · rintro ⟨v, hv0, hv⟩
      have := hchirE D Γ _ v hv
      rw [hnegnegR] at this
      exact ⟨Γ.toFun v, hne v hv0, this⟩
  -- Part 1d
  have hshift : ∀ {K V : Type} {R : CommRingData K} {M : ModData R V}
      (D : LinOp M) (c mu : K),
      IsEigenvalue (shiftOp D c) mu ↔ IsEigenvalue D (R.add mu (R.neg c)) := by
    intro K V R M D c mu
    have key : ∀ v, Eigenspace (shiftOp D c) mu v ↔ Eigenspace D (R.add mu (R.neg c)) v := by
      intro v
      unfold Eigenspace
      rw [M.add_smul, hnegs]
      exact hsub M _ _ _
    unfold IsEigenvalue
    exact exists_congr fun v => and_congr_right fun _ => key v
  -- Part 2a
  have hdir : ∀ {K V₁ V₂ : Type} {R : CommRingData K} {M₁ : ModData R V₁} {M₂ : ModData R V₂}
      (D₁ : LinOp M₁) (D₂ : LinOp M₂) (lam : K),
      IsEigenvalue (dirSumOp D₁ D₂) lam ↔ IsEigenvalue D₁ lam ∨ IsEigenvalue D₂ lam := by
    intro K V₁ V₂ R M₁ M₂ D₁ D₂ lam
    constructor
    · rintro ⟨⟨v1, v2⟩, h0, h⟩
      have h1 : D₁.apply v1 = M₁.smul lam v1 := congrArg Prod.fst h
      have h2 : D₂.apply v2 = M₂.smul lam v2 := congrArg Prod.snd h
      by_cases hv1 : v1 = M₁.zero
      · right
        refine ⟨v2, ?_, h2⟩
        intro hv2
        apply h0
        subst hv1
        subst hv2
        rfl
      · left
        exact ⟨v1, hv1, h1⟩
    · rintro (⟨v, hv0, hv⟩ | ⟨v, hv0, hv⟩)
      · refine ⟨(v, M₂.zero), fun h => hv0 (congrArg Prod.fst h), Prod.ext hv ?_⟩
        show D₂.apply M₂.zero = M₂.smul lam M₂.zero
        rw [hsz, hadd0 M₂ M₂ D₂.apply D₂.map_add]
      · refine ⟨(M₁.zero, v), fun h => hv0 (congrArg Prod.snd h), Prod.ext ?_ hv⟩
        show D₁.apply M₁.zero = M₁.smul lam M₁.zero
        rw [hsz, hadd0 M₁ M₁ D₁.apply D₁.map_add]
  -- Part 2b
  have htwist : ∀ {K V : Type} {R : CommRingData K} {M : ModData R V}
      (r : Nat) (hr : 0 < r) (D : LinOp M) (lam : K),
      (IsEigenvalue (trivialTwistOp r D) lam ↔ IsEigenvalue D lam) ∧
      (∀ v, v ≠ M.zero → Eigenspace D lam v →
        (∀ k : Fin r, coordEmbed (M := M) k v ≠ (finPowMod r M).zero ∧
          Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v)) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ →
          coordEmbed (M := M) k₁ v ≠ coordEmbed (M := M) k₂ v)) := by
    intro K V R M r hr D lam
    have hce : ∀ v, v ≠ M.zero → Eigenspace D lam v →
        (∀ k : Fin r, coordEmbed (M := M) k v ≠ (finPowMod r M).zero ∧
          Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v)) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ →
          coordEmbed (M := M) k₁ v ≠ coordEmbed (M := M) k₂ v) := by
      intro v hv0 hv
      refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
      · intro h
        have := congrFun h k
        change (if k = k then v else M.zero) = M.zero at this
        rw [if_pos rfl] at this
        exact hv0 this
      · unfold Eigenspace
        funext j
        change D.apply (if j = k then v else M.zero) = M.smul lam (if j = k then v else M.zero)
        split_ifs
        · exact hv
        · rw [hsz, hadd0 M M D.apply D.map_add]
      · intro k₁ k₂ hk h
        have := congrFun h k₁
        change (if k₁ = k₁ then v else M.zero) = (if k₁ = k₂ then v else M.zero) at this
        rw [if_pos rfl, if_neg hk] at this
        exact hv0 this
    refine ⟨⟨?_, ?_⟩, hce⟩
    · rintro ⟨f, hf0, hf⟩
      have : ∃ i, f i ≠ M.zero := by
        by_contra hc
        apply hf0
        funext i
        by_contra hi
        exact hc ⟨i, hi⟩
      obtain ⟨i, hi⟩ := this
      exact ⟨f i, hi, congrFun hf i⟩
    · rintro ⟨v, hv0, hv⟩
      exact ⟨coordEmbed (M := M) ⟨0, hr⟩ v, ((hce v hv0 hv).1 ⟨0, hr⟩).1,
        ((hce v hv0 hv).1 ⟨0, hr⟩).2⟩
  -- Part 2c
  have hadd : ∀ {K V : Type} {R : CommRingData K} {M : ModData R V}
      (D B : LinOp M) (lam mu : K) (v : V),
      Eigenspace D lam v → Eigenspace B mu v →
      Eigenspace (addOp D B) (R.add lam mu) v := by
    intro K V R M D B lam mu v h1 h2
    show M.add (D.apply v) (B.apply v) = M.smul (R.add lam mu) v
    rw [h1, h2, M.add_smul]
  -- Part 3
  have hspec : ∀ (s lam : Int),
      IsEigenvalue (circleDirac s) lam ↔ ∃ n : Int, lam = 2 * n + s := by
    intro s lam
    constructor
    · rintro ⟨f, hf, he⟩
      have : ∃ n, f n ≠ 0 := by
        by_contra h
        apply hf
        funext n
        by_contra h'
        exact h ⟨n, h'⟩
      obtain ⟨n, hn⟩ := this
      have h2 : (2 * n + s) * f n = lam * f n := congrFun he n
      exact ⟨n, (mul_right_cancel₀ hn h2).symm⟩
    · rintro ⟨n, rfl⟩
      refine ⟨fun m => if m = n then 1 else 0, ?_, ?_⟩
      · intro h
        have := congrFun h n
        change (if n = n then (1 : Int) else 0) = 0 at this
        simp at this
      · unfold Eigenspace
        funext m
        change (2 * m + s) * (if m = n then (1 : Int) else 0) =
          (2 * n + s) * (if m = n then (1 : Int) else 0)
        split_ifs with h
        · rw [h]
        · simp
  refine ⟨hgauge, hcharge, hchir, hshift, hdir, htwist, hadd, hspec, ?_, ?_, ?_⟩
  · refine ⟨(hspec 0 0).2 ⟨0, by norm_num⟩, ?_, ?_⟩
    · intro h
      obtain ⟨n, hn⟩ := (hspec 1 0).1 h
      omega
    · rintro lam ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := (hspec 0 lam).1 h1
      obtain ⟨m, hm⟩ := (hspec 1 lam).1 h2
      omega
  · intro s k lam
    refine ⟨?_, fun v => (hgauge _ _ (circleLargeGauge s k) lam).1 v, ?_⟩
    · rw [hspec, hspec]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n + k, by omega⟩
      · rintro ⟨n, hn⟩
        exact ⟨n - k, by omega⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := (hspec _ _).1 h1
      obtain ⟨m, hm⟩ := (hspec _ _).1 h2
      omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro lam
      refine (hdir _ _ lam).2 ?_
      rcases Int.emod_two_eq_zero_or_one lam with h | h
      · exact Or.inl ((hspec 0 lam).2 ⟨lam / 2, by omega⟩)
      · exact Or.inr ((hspec 1 lam).2 ⟨lam / 2, by omega⟩)
    · intro h
      obtain ⟨n, hn⟩ := (hspec 0 1).1 ((htwist 2 (by norm_num) (circleDirac 0) 1).1.1 h)
      omega
    · exact (htwist 2 (by norm_num) (circleDirac 0) 0).1.2 ((hspec 0 0).2 ⟨0, by norm_num⟩)
    · intro lam
      exact ⟨hchir (circleDirac 0) circleChirality lam,
        fun v hv => hchirE (circleDirac 0) circleChirality lam v hv⟩
