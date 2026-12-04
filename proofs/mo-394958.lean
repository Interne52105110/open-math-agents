import OMAStatements.S_mo_394958
import Mathlib

/-!
Take b g := t g * (v g * u g)⁻¹, which lies in ker p, hence is central in X.
The factor set u g * u h * (u (g*h))⁻¹ also lies in ker p, hence is central.
The identity then follows by moving these central elements around in the group X.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394958.main := by
  intro G E X _ _ _ q s _ _ a _ p _ hcen u v t hu hv ht
  have hb : ∀ g, t g * (v g * u g)⁻¹ ∈ p.ker := by
    intro g
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, ht, hv, hu, mul_inv_cancel]
  have hc : ∀ g x, (t g * (v g * u g)⁻¹) * x = x * (t g * (v g * u g)⁻¹) :=
    fun g x => hcen ⟨_, hb g⟩ x
  have hFk : ∀ g h, u g * u h * (u (g*h))⁻¹ ∈ p.ker := by
    intro g h
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hu, hu, hu, map_mul, mul_inv_cancel]
  have hF : ∀ g h x, (u g * u h * (u (g*h))⁻¹) * x = x * (u g * u h * (u (g*h))⁻¹) :=
    fun g h x => hcen ⟨_, hFk g h⟩ x
  have key1 : ∀ (c1 c2 c3 P Q R : X), (∀ x, c2 * x = x * c2) → (∀ x, c3 * x = x * c3) →
      c1 * P * (c2 * Q) * (c3 * R)⁻¹ = c1 * c2 * c3⁻¹ * (P * Q * R⁻¹) := by
    intro c1 c2 c3 P Q R h2 h3
    have e3 : (P * Q * R⁻¹) * c3⁻¹ = c3⁻¹ * (P * Q * R⁻¹) := by
      calc (P * Q * R⁻¹) * c3⁻¹ = c3⁻¹ * (c3 * (P * Q * R⁻¹)) * c3⁻¹ := by group
        _ = c3⁻¹ * ((P * Q * R⁻¹) * c3) * c3⁻¹ := by rw [h3 (P * Q * R⁻¹)]
        _ = c3⁻¹ * (P * Q * R⁻¹) := by group
    calc c1 * P * (c2 * Q) * (c3 * R)⁻¹ = c1 * (P * c2) * Q * R⁻¹ * c3⁻¹ := by group
      _ = c1 * (c2 * P) * Q * R⁻¹ * c3⁻¹ := by rw [h2 P]
      _ = c1 * c2 * ((P * Q * R⁻¹) * c3⁻¹) := by group
      _ = c1 * c2 * (c3⁻¹ * (P * Q * R⁻¹)) := by rw [e3]
      _ = c1 * c2 * c3⁻¹ * (P * Q * R⁻¹) := by group
  have key2 : ∀ (vg ug vh uh ugh vgh : X),
      (∀ x, (ug * uh * ugh⁻¹) * x = x * (ug * uh * ugh⁻¹)) →
      vg * ug * (vh * uh) * (vgh * ugh)⁻¹ * (ug * uh * ugh⁻¹)⁻¹
        = vg * (ug * vh * ug⁻¹) * vgh⁻¹ := by
    intro vg ug vh uh ugh vgh hF
    calc vg * ug * (vh * uh) * (vgh * ugh)⁻¹ * (ug * uh * ugh⁻¹)⁻¹
        = vg * ug * vh * ug⁻¹ * ((ug * uh * ugh⁻¹) * vgh⁻¹) * (ug * uh * ugh⁻¹)⁻¹ := by group
      _ = vg * ug * vh * ug⁻¹ * (vgh⁻¹ * (ug * uh * ugh⁻¹)) * (ug * uh * ugh⁻¹)⁻¹ := by
          rw [hF vgh⁻¹]
      _ = vg * (ug * vh * ug⁻¹) * vgh⁻¹ := by group
  refine ⟨fun g => ⟨t g * (v g * u g)⁻¹, hb g⟩, fun g h => ?_⟩
  show t g * t h * (t (g*h))⁻¹ * (u g * u h * (u (g*h))⁻¹)⁻¹
    = (t g * (v g * u g)⁻¹) * (t h * (v h * u h)⁻¹) * (t (g*h) * (v (g*h) * u (g*h))⁻¹)⁻¹
      * (v g * (u g * v h * (u g)⁻¹) * (v (g*h))⁻¹)
  calc t g * t h * (t (g*h))⁻¹ * (u g * u h * (u (g*h))⁻¹)⁻¹
      = ((t g * (v g * u g)⁻¹) * (v g * u g) * ((t h * (v h * u h)⁻¹) * (v h * u h))
          * ((t (g*h) * (v (g*h) * u (g*h))⁻¹) * (v (g*h) * u (g*h)))⁻¹)
          * (u g * u h * (u (g*h))⁻¹)⁻¹ := by group
    _ = (t g * (v g * u g)⁻¹) * (t h * (v h * u h)⁻¹) * (t (g*h) * (v (g*h) * u (g*h))⁻¹)⁻¹
          * ((v g * u g) * (v h * u h) * (v (g*h) * u (g*h))⁻¹)
          * (u g * u h * (u (g*h))⁻¹)⁻¹ := by
        rw [key1 _ _ _ _ _ _ (hc h) (hc (g*h))]
    _ = (t g * (v g * u g)⁻¹) * (t h * (v h * u h)⁻¹) * (t (g*h) * (v (g*h) * u (g*h))⁻¹)⁻¹
          * (v g * u g * (v h * u h) * (v (g*h) * u (g*h))⁻¹
            * (u g * u h * (u (g*h))⁻¹)⁻¹) := by group
    _ = (t g * (v g * u g)⁻¹) * (t h * (v h * u h)⁻¹) * (t (g*h) * (v (g*h) * u (g*h))⁻¹)⁻¹
          * (v g * (u g * v h * (u g)⁻¹) * (v (g*h))⁻¹) := by
        rw [key2 (v g) (u g) (v h) (u h) (u (g*h)) (v (g*h)) (hF g h)]
