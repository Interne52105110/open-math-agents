import OMAStatements.S_mo_350950
import Mathlib

/-!
Snake lemma by hand for the short exact sequence `0 → X → X × Y → Y → 0` with vertical maps
`f`, `d`, `g`. We build the maps of the exact sequence
`0 → ker f → ker d → ker g → coker f → coker d → coker g → 0`
explicitly, prove exactness at each place, deduce finiteness of `ker g` and `coker g`,
and conclude with rank-nullity applied to each map.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350950.main := by
  intro k X Y _ _ _ _ _ f b g d _ _ _ _
  have hd : ∀ x y, d (x, y) = (f x + b y, g y) := fun _ _ => rfl
  have ha : ∀ x ∈ LinearMap.ker f, LinearMap.inl k X Y x ∈ LinearMap.ker d := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [LinearMap.inl_apply, hd, hx, map_zero, map_zero, add_zero]
    rfl
  let a := (LinearMap.inl k X Y).restrict ha
  have hp : ∀ z ∈ LinearMap.ker d, LinearMap.snd k X Y z ∈ LinearMap.ker g := by
    rintro ⟨x, y⟩ hz
    rw [LinearMap.mem_ker, hd] at hz
    rw [LinearMap.mem_ker, LinearMap.snd_apply]
    exact congrArg Prod.snd hz
  let p := (LinearMap.snd k X Y).restrict hp
  let φ := (LinearMap.range f).mkQ ∘ₗ b ∘ₗ (LinearMap.ker g).subtype
  have hι : LinearMap.range f ≤
      LinearMap.ker ((LinearMap.range d).mkQ ∘ₗ LinearMap.inl k X Y) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨(x, 0), ?_⟩
    rw [hd, map_zero, map_zero, add_zero]
    rfl
  let ι := (LinearMap.range f).liftQ ((LinearMap.range d).mkQ ∘ₗ LinearMap.inl k X Y) hι
  have hπ : LinearMap.range d ≤
      LinearMap.ker ((LinearMap.range g).mkQ ∘ₗ LinearMap.snd k X Y) := by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hd, LinearMap.snd_apply]
    exact ⟨y, rfl⟩
  let π := (LinearMap.range d).liftQ ((LinearMap.range g).mkQ ∘ₗ LinearMap.snd k X Y) hπ
  -- exactness
  have ha_inj : Function.Injective a := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (congrArg (fun z : LinearMap.ker d => (z : X × Y).1) hx)
  have hap : LinearMap.range a = LinearMap.ker p := by
    ext ⟨⟨x, y⟩, hz⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, hw⟩
      rw [← hw]
      rfl
    · intro h
      have hy : y = 0 := congrArg Subtype.val h
      subst hy
      have hx : x ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, hd] at hz
        have h1 : f x + b 0 = 0 := congrArg Prod.fst hz
        rw [map_zero, add_zero] at h1
        exact h1
      exact ⟨⟨x, hx⟩, rfl⟩
  have hpφ : LinearMap.range p = LinearMap.ker φ := by
    ext ⟨y, hy⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ z, p z = ⟨y, hy⟩) ↔
      Submodule.Quotient.mk (b y) = (0 : X ⧸ LinearMap.range f)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨⟨x, y'⟩, hz⟩, hzy⟩
      have hy' : y' = y := congrArg Subtype.val hzy
      subst hy'
      rw [LinearMap.mem_ker, hd] at hz
      have h1 : f x + b y' = 0 := congrArg Prod.fst hz
      refine ⟨-x, ?_⟩
      rw [map_neg, neg_eq_iff_add_eq_zero]
      exact h1
    · rintro ⟨x, hx⟩
      refine ⟨⟨(-x, y), ?_⟩, rfl⟩
      rw [LinearMap.mem_ker] at hy
      rw [LinearMap.mem_ker, hd, map_neg, hx, neg_add_cancel, hy]
      rfl
  have hιφ : LinearMap.ker ι = LinearMap.range φ := by
    ext z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change Submodule.Quotient.mk ((x, 0) : X × Y) = (0 : (X × Y) ⧸ LinearMap.range d) ↔
      ∃ y : LinearMap.ker g, Submodule.Quotient.mk (b y) =
        (Submodule.Quotient.mk x : X ⧸ LinearMap.range f)
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨x', y'⟩, h⟩
      rw [hd] at h
      have h1 : f x' + b y' = x := congrArg Prod.fst h
      have h2 : g y' = 0 := congrArg Prod.snd h
      refine ⟨⟨y', h2⟩, ?_⟩
      rw [Submodule.Quotient.eq]
      refine ⟨-x', ?_⟩
      show f (-x') = b y' - x
      rw [map_neg, ← h1]
      abel
    · rintro ⟨⟨y, hy⟩, h⟩
      rw [Submodule.Quotient.eq] at h
      obtain ⟨w, hw⟩ := h
      rw [LinearMap.mem_ker] at hy
      refine ⟨(-w, y), ?_⟩
      rw [hd, map_neg, hw, hy]
      refine Prod.ext ?_ rfl
      show -(b y - x) + b y = x
      abel
  have hιπ : LinearMap.range ι = LinearMap.ker π := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ w, ι w = Submodule.Quotient.mk (x, y)) ↔
      (Submodule.Quotient.mk y : Y ⧸ LinearMap.range g) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ w
      change Submodule.Quotient.mk ((x', 0) : X × Y) = _ at hw
      rw [Submodule.Quotient.eq] at hw
      obtain ⟨⟨u, v⟩, huv⟩ := hw
      rw [hd] at huv
      have h2 : g v = 0 - y := congrArg Prod.snd huv
      refine ⟨-v, ?_⟩
      rw [map_neg, h2, zero_sub, neg_neg]
    · rintro ⟨v, rfl⟩
      refine ⟨Submodule.Quotient.mk (x - b v), ?_⟩
      change Submodule.Quotient.mk ((x - b v, 0) : X × Y) = _
      rw [Submodule.Quotient.eq]
      refine ⟨(0, -v), ?_⟩
      rw [hd, map_zero, map_neg, map_neg, zero_add]
      refine Prod.ext ?_ ?_
      · show -b v = x - b v - x
        abel
      · show -g v = 0 - g v
        abel
  have hπs : Function.Surjective π := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk (0, y), rfl⟩
  -- finiteness
  have hG : Module.Finite k (LinearMap.ker g) := by
    refine Module.Finite.of_exact (f := p) (g := φ.rangeRestrict) ?_
      (LinearMap.surjective_rangeRestrict φ)
    intro y
    rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict, ← hpφ]
    exact Iff.rfl
  have hE : Module.Finite k (Y ⧸ LinearMap.range g) := Module.Finite.of_surjective π hπs
  refine ⟨hG, hE, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker p
  have h2 := LinearMap.finrank_range_of_inj ha_inj
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  have h4 := LinearMap.finrank_range_add_finrank_ker ι
  have h5 := LinearMap.finrank_range_add_finrank_ker π
  rw [hap] at h2
  rw [hpφ] at h1
  rw [hιφ, hιπ] at h4
  rw [LinearMap.range_eq_top.mpr hπs, finrank_top] at h5
  unfold OMA.S_mo_350950.index
  omega
