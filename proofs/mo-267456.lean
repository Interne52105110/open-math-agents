import OMAStatements.S_mo_267456
import Mathlib

/-!
Expand both compositions by equivariance. The mixed terms cancel, leaving
the two central terms. Compare this with the third action on faithful vectors.
-/

open OMA.S_mo_267456 in
theorem OMA.solution : type_of% @OMA.S_mo_267456.main := by
  intro R G _ br κ
  have expand {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
      [Module R U] [Module R V] [Module R W] (F : U → V → W)
      (bil : IsBiLinear (R := R) F)
      (a b c : U → U) (d e f : V → V) (g h i : W → W)
      (hg : ∀ u v, g (F u v) = F (a u) v + F u (d v))
      (hh : ∀ u v, h (F u v) = F (b u) v + F u (e v))
      (hi : ∀ u v, i (F u v) = F (c u) v + F u (f v))
      (ag : ∀ x y, g (x + y) = g x + g y)
      (ah : ∀ x y, h (x + y) = h x + h y)
      (s t : R) (u : U) (v : V)
      (hu : a (b u) - b (a u) = c u + s • u)
      (hv : d (e v) - e (d v) = f v + t • v) :
      g (h (F u v)) - h (g (F u v)) = i (F u v) + (s + t) • F u v := by
    have hu' := congrArg (fun z => F z v) (sub_eq_iff_eq_add.mp hu)
    have hv' := congrArg (F u) (sub_eq_iff_eq_add.mp hv)
    simp only [bil.1, bil.2.2.1] at hu'
    simp only [bil.2.1, bil.2.2.2] at hv'
    simp only [hg, hh, hi, ag, ah, hu', hv', add_smul]
    abel
  have tensor : ∀ {A M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [Module R M₁] [Module R M₂] [Module R M₃] (amul : A → A → A)
      (ω : A → A → R)
      (k₁ k₂ : R)
      (ρ₁ : G → A → M₁ → M₁)
      (ρ₂ : G → A → M₂ → M₂)
      (ρ₃ : G → A → M₃ → M₃)
      (Φ : M₁ → M₂ → M₃), IsAffineAction br κ amul ω k₁ ρ₁ →
      IsAffineAction br κ amul ω k₂ ρ₂ → (∀ x : G, ∀ a : A, ∀ u v : M₃, ρ₃ x a (u + v) = ρ₃ x a u + ρ₃ x a v) →
      IsBiLinear (R := R) Φ →
      IsDiagEquiv ρ₁ ρ₂ ρ₃ Φ → ∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂, ρ₃ x a (ρ₃ y b (Φ v₁ v₂)) - ρ₃ y b (ρ₃ x a (Φ v₁ v₂)) = ρ₃ (br x y)
      (amul a b)
      (Φ v₁ v₂) + ((k₁ + k₂) * κ x y * ω a b) • Φ v₁ v₂ := by
    intro A U V W _ _ _ _ _ _ m w k l a b c F ha hb hc hf he x y p q u v
    rw [add_mul, add_mul]
    exact expand F hf _ _ _ _ _ _ _ _ _ (he x p) (he y q) (he (br x y) (m p q))
      (hc x p) (hc y q) _ _ u v (ha.2 x y p q u) (hb.2 x y p q v)
  have diag : ∀ {A M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [Module R M₁] [Module R M₂] [Module R M₃] (amul : A → A → A)
      (ω : A → A → R)
      (k₁ k₂ k₃ : R)
      (ρ₁ : G → A → M₁ → M₁)
      (ρ₂ : G → A → M₂ → M₂)
      (ρ₃ : G → A → M₃ → M₃)
      (Φ : M₁ → M₂ → M₃), IsAffineAction br κ amul ω k₁ ρ₁ →
      IsAffineAction br κ amul ω k₂ ρ₂ →
      IsAffineAction br κ amul ω k₃ ρ₃ →
      IsBiLinear (R := R) Φ →
      IsDiagEquiv ρ₁ ρ₂ ρ₃ Φ → (∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂, ((k₃ - (k₁ + k₂)) * κ x y * ω a b) • Φ v₁ v₂ = 0) ∧ (∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂, κ x y * ω a b = 1 →
      IsFaithfulVec (R := R)
      (Φ v₁ v₂) → k₃ = k₁ + k₂) := by
    intro A U V W _ _ _ _ _ _ m w k l z a b c F ha hb hc hf he
    have eq (x y : G) (p q : A) (u : U) (v : V) :
        ((z - (k + l)) * κ x y * w p q) • F u v = 0 := by
      rw [sub_mul, sub_mul, sub_smul, sub_eq_zero]
      exact add_left_cancel ((hc.2 x y p q (F u v)).symm.trans
        (tensor m w k l a b c F ha hb hc.1 hf he x y p q u v))
    refine ⟨eq, ?_⟩
    intro x y p q u v h faith
    have hz := faith _ (eq x y p q u v)
    rwa [mul_assoc, h, mul_one, sub_eq_zero] at hz
  have ward : ∀ {O A₁ A₂ A₃ M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [Module R M₁] [Module R M₂] [Module R M₃] (omul : O → O → O)
      (amul₁ : A₁ → A₁ → A₁)
      (amul₂ : A₂ → A₂ → A₂)
      (amul₃ : A₃ → A₃ → A₃)
      (ω₁ : A₁ → A₁ → R)
      (ω₂ : A₂ → A₂ → R)
      (ω_inf : A₃ → A₃ → R)
      (e₁ : O → A₁)
      (e₂ : O → A₂)
      (e_inf : O → A₃)
      (k₁ k₂ k₃ : R)
      (ρ₁ : G → A₁ → M₁ → M₁)
      (ρ₂ : G → A₂ → M₂ → M₂)
      (ρ₃ : G → A₃ → M₃ → M₃)
      (Y : M₁ → M₂ → M₃), IsAlgMulHom omul amul₁ e₁ →
      IsAlgMulHom omul amul₂ e₂ →
      IsAlgMulHom omul amul₃ e_inf →
      IsAffineAction br κ amul₁ ω₁ k₁ ρ₁ →
      IsAffineAction br κ amul₂ ω₂ k₂ ρ₂ →
      IsAffineAction br κ amul₃ ω_inf k₃ ρ₃ →
      IsBiLinear (R := R) Y →
      IsWardEquiv e₁ e₂ e_inf ρ₁ ρ₂ ρ₃ Y → ∀ x y : G, ∀ f g : O, ∀ v₁ : M₁, ∀ v₂ : M₂, (κ x y * (k₃ * ω_inf (e_inf f)
      (e_inf g) - k₁ * ω₁ (e₁ f)
      (e₁ g) - k₂ * ω₂ (e₂ f)
      (e₂ g))) • Y v₁ v₂ = 0 := by
    intro O A B C U V W _ _ _ _ _ _ m a b c p q r i j l s t z P Q S F hi hj hl hp hq hs hf he x y u v o n
    have h1 := hp.2 x y (i u) (i v) o
    have h2 := hq.2 x y (j u) (j v) n
    have h3 := hs.2 x y (l u) (l v) (F o n)
    rw [← hi] at h1
    rw [← hj] at h2
    rw [← hl] at h3
    have h := expand F hf _ _ _ _ _ _ _ _ _ (he x u) (he y v) (he (br x y) (m u v))
      (hs.1 x (l u)) (hs.1 y (l v)) _ _ o n h1 h2
    have eq := sub_eq_zero.mpr (add_left_cancel (h3.symm.trans h))
    rw [← sub_smul] at eq
    convert eq using 2
    ring
  refine ⟨diag, tensor, ward, ?_, ?_, ?_⟩
  · intro O A B C U V W _ _ _ _ _ _ m a b c p q r i j l s t z P Q S F hi hj hl hp hq hs hf he
    rintro ⟨u, v, hu, hv, hw⟩ ⟨u', v', hu', hv', hw'⟩ ⟨x, y, hx⟩ ⟨o, n, faith⟩
    have h := ward m a b c p q r i j l s t z P Q S F hi hj hl hp hq hs hf he x y
    have e := faith _ (h u v o n)
    have e' := faith _ (h u' v' o n)
    simp only [hu, hv, hw, hx, mul_one, mul_zero, sub_zero, one_mul, sub_eq_zero] at e
    simp only [hu', hv', hw', hx, mul_one, mul_zero, sub_zero, one_mul, sub_eq_zero] at e'
    exact ⟨e.symm, e'.symm, e.symm.trans e'⟩
  · intro O A B C i j l p q r k h x y f g
    rw [h f g]
    ring
  · intro D O A B C U V W Z _ _ _ _ _ _ _ _ d w m a b c p q r i j l k s t
      X Y T P Q S Φ F hX hY hT hΦ hE
    rintro ⟨x, y, u, v, h⟩ ⟨o, n, hf⟩ hi hj hl hp hq hs hF he
      ⟨f, g, hu, hv, hw⟩ ⟨x', y', hx⟩ ⟨o', n', faith⟩
    have e := (diag d w k k s X Y T Φ hX hY hT hΦ hE).2 x y u v o n h hf
    have e' := faith _ (ward m a b c p q r i j l k k t P Q S F hi hj hl hp hq hs hF he
      x' y' f g o' n')
    simp only [hu, hv, hw, hx, mul_one, mul_zero, sub_zero, one_mul, sub_eq_zero] at e'
    simp [e, e']
