import OMAStatements.S_mo_250387
import Mathlib

/-!
If G is the unit group of a valuation v, then M is exactly the set of x with v x < 1 (if v x < 1
then v (1 + x g) = 1; if v x = 1 take g = -1/x, if v x > 1 take g = 1), which gives both axioms.
Conversely, from the two axioms one gets that -1 lies in G, that M is stable under multiplication
by G and by M (x y = x (1 + y) - x), that G + M lies in G and that G + G lies in the union of M
and G, so this union is a valuation subring A. For its valuation, v x = 1 means that x and 1/x
lie in A, and this forces x in G because x and 1/x cannot both lie in M (else 1 would).
-/

private lemma mo_250387_sub {K : Type*} [Field K] (S : Set K) (h0 : (0 : K) ∈ S)
    (h1 : (1 : K) ∈ S) (hadd : ∀ x y, x ∈ S → y ∈ S → x + y ∈ S)
    (hmul : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S) (hneg : ∀ x, x ∈ S → -x ∈ S)
    (hinv : ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S) : ∃ A : ValuationSubring K, ∀ x, x ∈ A ↔ x ∈ S :=
  ⟨{ carrier := S
     mul_mem' := fun ha hb => hmul _ _ ha hb
     one_mem' := h1
     add_mem' := fun ha hb => hadd _ _ ha hb
     zero_mem' := h0
     neg_mem' := fun hx => hneg _ hx
     mem_or_inv_mem' := hinv }, fun _ => Iff.rfl⟩

open OMA.S_mo_250387 in
private lemma mo_250387_forward {K : Type*} [Field K] (G : Subgroup Kˣ) (Γ : Type*)
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (hv : ∀ x : Kˣ, x ∈ G ↔ v (x : K) = 1) :
    (∀ x : Kˣ, x ∈ G ∨ InM G (x : K) ∨ InM G ((x : K)⁻¹)) ∧
      ∀ x y : K, InM G x → InM G y → InM G (x + y) := by
  have hneg1 : (-1 : Kˣ) ∈ G := by
    rw [hv, Units.val_neg, Units.val_one, Valuation.map_neg, map_one]
  have key : ∀ x : K, InM G x ↔ v x < 1 := by
    intro x
    constructor
    · intro hM
      by_contra hnot
      have hge : 1 ≤ v x := not_lt.mp hnot
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [map_zero] at hge
        exact absurd hge (not_le.mpr zero_lt_one)
      rcases hge.eq_or_lt with h1 | h1
      · have hxu : Units.mk0 x hx0 ∈ G := (hv _).mpr h1.symm
        obtain ⟨h, _, e⟩ := hM ((-1) * (Units.mk0 x hx0)⁻¹) (mul_mem hneg1 (inv_mem hxu))
        have e0 : (h : K) = 0 := by
          rw [e, Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
            Units.val_mk0, neg_one_mul, mul_neg, mul_inv_cancel₀ hx0, add_neg_cancel]
        exact h.ne_zero e0
      · obtain ⟨h, hh, e⟩ := hM 1 (one_mem G)
        have hvh := (hv h).mp hh
        rw [e, Units.val_one, mul_one] at hvh
        have h2 : v (1 + x) = v x := v.map_add_eq_of_lt_right (by rw [map_one]; exact h1)
        rw [h2] at hvh
        exact h1.ne' hvh
    · intro hx g hg
      have hg1 := (hv g).mp hg
      have h1 : v (1 + x * (g : K)) = 1 :=
        v.map_one_add_of_lt (by rw [map_mul, hg1, mul_one]; exact hx)
      have hne : 1 + x * (g : K) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      exact ⟨Units.mk0 _ hne, (hv _).mpr h1, rfl⟩
  constructor
  · intro x
    rcases lt_trichotomy (v (x : K)) 1 with h | h | h
    · exact Or.inr (Or.inl ((key _).mpr h))
    · exact Or.inl ((hv x).mpr h)
    · exact Or.inr (Or.inr ((key _).mpr (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)))
  · intro x y hx hy
    exact (key _).mpr (v.map_add_lt ((key x).mp hx) ((key y).mp hy))

open OMA.S_mo_250387 in
private lemma mo_250387_backward {K : Type*} [Field K] (G : Subgroup Kˣ)
    (ha : ∀ x : Kˣ, x ∈ G ∨ InM G (x : K) ∨ InM G ((x : K)⁻¹))
    (hb : ∀ x y : K, InM G x → InM G y → InM G (x + y)) :
    ∃ A : ValuationSubring K, ∀ x : Kˣ, x ∈ G ↔ A.valuation (x : K) = 1 := by
  have f1 : (-1 : Kˣ) ∈ G := by
    rcases ha (-1) with h | h | h
    · exact h
    · obtain ⟨k, _, hk⟩ := h 1 (one_mem G)
      exact absurd (by rw [hk, Units.val_neg, Units.val_one]; ring) k.ne_zero
    · obtain ⟨k, _, hk⟩ := h 1 (one_mem G)
      exact absurd (by rw [hk, Units.val_neg, Units.val_one, inv_neg, inv_one]; ring) k.ne_zero
  have f2 : ∀ (x : K) (g : Kˣ), g ∈ G → InM G x → InM G (x * (g : K)) := by
    intro x g hg hx k hk
    obtain ⟨h, hh, e⟩ := hx (g * k) (mul_mem hg hk)
    exact ⟨h, hh, by rw [e, Units.val_mul]; ring⟩
  have f3 : ∀ x : K, InM G x → InM G (-x) := by
    intro x hx
    have e : x * ((-1 : Kˣ) : K) = -x := by rw [Units.val_neg, Units.val_one, mul_neg, mul_one]
    rw [← e]
    exact f2 x (-1) f1 hx
  have f4 : InM G (0 : K) := by
    intro g _
    exact ⟨1, one_mem G, by rw [zero_mul, add_zero, Units.val_one]⟩
  have f5 : ∀ x y : K, InM G x → InM G y → InM G (x * y) := by
    intro x y hx hy
    obtain ⟨h, hh, e⟩ := hy 1 (one_mem G)
    have h3 := hb _ _ (f2 x h hh hx) (f3 x hx)
    have e2 : x * (h : K) + -x = x * y := by rw [e, Units.val_one]; ring
    rw [← e2]
    exact h3
  have f6 : ¬ InM G (1 : K) := by
    intro h
    obtain ⟨k, _, hk⟩ := h (-1) f1
    exact k.ne_zero (by rw [hk, Units.val_neg, Units.val_one]; ring)
  have f7 : ∀ (g : Kˣ) (x : K), g ∈ G → InM G x → ∃ k ∈ G, (k : K) = (g : K) + x := by
    intro g x hg hx
    obtain ⟨h, hh, e⟩ := hx g⁻¹ (inv_mem hg)
    refine ⟨g * h, mul_mem hg hh, ?_⟩
    have hgi : (g : K) * ((g⁻¹ : Kˣ) : K) = 1 := Units.mul_inv g
    rw [Units.val_mul, e]
    linear_combination x * hgi
  have f8 : ∀ g₁ g₂ : Kˣ, g₁ ∈ G → g₂ ∈ G →
      InM G ((g₁ : K) + (g₂ : K)) ∨ ∃ k ∈ G, (k : K) = (g₁ : K) + (g₂ : K) := by
    intro g₁ g₂ hg₁ hg₂
    have hgi : (g₁ : K) * ((g₁⁻¹ : Kˣ) : K) = 1 := Units.mul_inv g₁
    have ht : g₂ * g₁⁻¹ ∈ G := mul_mem hg₂ (inv_mem hg₁)
    by_cases hz : (1 : K) + (g₂ : K) * ((g₁⁻¹ : Kˣ) : K) = 0
    · left
      have e : (g₁ : K) + (g₂ : K) = 0 := by
        linear_combination (g₁ : K) * hz - (g₂ : K) * hgi
      rw [e]
      exact f4
    · have eu : (Units.mk0 _ hz : K) * (g₁ : K) = (g₁ : K) + (g₂ : K) := by
        rw [Units.val_mk0]
        linear_combination (g₂ : K) * hgi
      rcases ha (Units.mk0 _ hz) with h | h | h
      · right
        refine ⟨Units.mk0 _ hz * g₁, mul_mem h hg₁, ?_⟩
        rw [Units.val_mul]
        exact eu
      · left
        rw [← eu]
        exact f2 _ g₁ hg₁ h
      · exfalso
        have h2 := f2 _ (g₂ * g₁⁻¹) ht h
        have h3 := hb _ _ h h2
        have e1 : ((Units.mk0 _ hz : Kˣ) : K)⁻¹
            + ((Units.mk0 _ hz : Kˣ) : K)⁻¹ * ((g₂ * g₁⁻¹ : Kˣ) : K) = 1 := by
          rw [Units.val_mk0, Units.val_mul]
          have h4 := inv_mul_cancel₀ hz
          linear_combination h4
        rw [e1] at h3
        exact f6 h3
  obtain ⟨A, hA⟩ := mo_250387_sub {x : K | InM G x ∨ ∃ g ∈ G, (g : K) = x}
    (Or.inl f4) (Or.inr ⟨1, one_mem G, Units.val_one⟩)
    (by
      rintro x y (hx | ⟨g, hg, rfl⟩) (hy | ⟨k, hk, rfl⟩)
      · exact Or.inl (hb x y hx hy)
      · obtain ⟨k', hk', e⟩ := f7 k x hk hx
        exact Or.inr ⟨k', hk', by rw [e, add_comm]⟩
      · exact Or.inr (f7 g y hg hy)
      · exact f8 g k hg hk)
    (by
      rintro x y (hx | ⟨g, hg, rfl⟩) (hy | ⟨k, hk, rfl⟩)
      · exact Or.inl (f5 x y hx hy)
      · exact Or.inl (f2 x k hk hx)
      · exact Or.inl (by rw [mul_comm]; exact f2 y g hg hy)
      · exact Or.inr ⟨g * k, mul_mem hg hk, Units.val_mul g k⟩)
    (by
      rintro x (hx | ⟨g, hg, rfl⟩)
      · exact Or.inl (f3 x hx)
      · exact Or.inr ⟨-g, by rw [← neg_one_mul]; exact mul_mem f1 hg, Units.val_neg g⟩)
    (by
      intro x
      by_cases hx : x = 0
      · left
        rw [hx]
        exact Or.inl f4
      · rcases ha (Units.mk0 x hx) with h | h | h
        · exact Or.inl (Or.inr ⟨_, h, Units.val_mk0 hx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h))
  refine ⟨A, fun x => ⟨fun hx => ?_, fun hvx => ?_⟩⟩
  · have hxA : (x : K) ∈ A := (hA _).mpr (Or.inr ⟨x, hx, rfl⟩)
    have hxA' : ((x⁻¹ : Kˣ) : K) ∈ A := (hA _).mpr (Or.inr ⟨x⁻¹, inv_mem hx, rfl⟩)
    have hu : IsUnit (⟨(x : K), hxA⟩ : A) :=
      ⟨⟨⟨(x : K), hxA⟩, ⟨((x⁻¹ : Kˣ) : K), hxA'⟩, Subtype.ext x.mul_inv,
        Subtype.ext x.inv_mul⟩, rfl⟩
    exact (A.valuation_eq_one_iff ⟨(x : K), hxA⟩).mp hu
  · have hxA : (x : K) ∈ A := (A.valuation_le_one_iff _).mp (le_of_eq hvx)
    have hvx' : A.valuation ((x⁻¹ : Kˣ) : K) = 1 := by
      have hm := A.valuation.map_mul (x : K) ((x⁻¹ : Kˣ) : K)
      rw [x.mul_inv, map_one, hvx, one_mul] at hm
      exact hm.symm
    have hxA' : ((x⁻¹ : Kˣ) : K) ∈ A := (A.valuation_le_one_iff _).mp (le_of_eq hvx')
    rcases (hA _).mp hxA with h | ⟨g, hg, e⟩
    · rcases (hA _).mp hxA' with h' | ⟨g, hg, e⟩
      · exfalso
        have h5 := f5 _ _ h h'
        rw [x.mul_inv] at h5
        exact f6 h5
      · have hgx : g = x⁻¹ := Units.ext e
        rw [hgx] at hg
        have h6 := inv_mem hg
        rw [inv_inv] at h6
        exact h6
    · have hgx : g = x := Units.ext e
      rw [hgx] at hg
      exact hg

open OMA.S_mo_250387 in
theorem OMA.solution : type_of% @OMA.S_mo_250387.main := by
  intro K _ G
  constructor
  · rintro ⟨Γ, _, v, hv⟩
    exact mo_250387_forward G Γ v hv
  · rintro ⟨ha, hb⟩
    obtain ⟨A, hA⟩ := mo_250387_backward G ha hb
    exact ⟨A.ValueGroup, inferInstance, A.valuation, hA⟩
