import OMAStatements.S_mo_40326
import Mathlib

/-!
(1) From a cocycle C build the bundle with a g x = c x (g x) g x and frames f i x = c i x 1 x; the
cocycle identity shows its coordinate cocycle is C itself on the relevant domains, and b i j x = c i j 1 x
is a gauge equivalence. (2) A gauge b gives the isomorphism t x = f x x * b x x x * (f x x)⁻¹, and an
isomorphism t gives the gauge b i j x = (f j x)⁻¹ * t x * f i x; all checks are group algebra.
-/

open OMA.S_mo_40326 in
theorem OMA.solution : type_of% @OMA.S_mo_40326.main := by
  intro G X H _ _ _ _ _ _ _ _ _
  have alg1 : ∀ p q r s t u v w : H, q * (r⁻¹ * s * t) = p⁻¹ * u * v * w →
      p * q * r⁻¹ * s = u * (v * w * t⁻¹) := by
    intro p q r s t u v w h
    calc p * q * r⁻¹ * s = p * (q * (r⁻¹ * s * t)) * t⁻¹ := by group
      _ = u * (v * w * t⁻¹) := by rw [h]; group
  have alg2 : ∀ p q r s t w : H, p * (q⁻¹ * 1 * r) = s⁻¹ * 1 * t * w →
      t⁻¹ * (s * p * q⁻¹) * r = w := by
    intro p q r s t w h
    calc t⁻¹ * (s * p * q⁻¹) * r = t⁻¹ * s * (p * (q⁻¹ * 1 * r)) := by group
      _ = w := by rw [h]; group
  have alg3 : ∀ L T K A I DA J T0 : H, T * A = DA * T0 →
      L⁻¹ * T * K * (K⁻¹ * A * I) = L⁻¹ * DA * J * (J⁻¹ * T0 * I) := by
    intro L T K A I DA J T0 h
    calc L⁻¹ * T * K * (K⁻¹ * A * I) = L⁻¹ * (T * A) * I := by group
      _ = L⁻¹ * DA * J * (J⁻¹ * T0 * I) := by rw [h]; group
  have a1 : ∀ E : Bundle G X H, ∀ x, E.a 1 x = 1 := by
    intro E x
    have h := E.act 1 1 x
    rw [one_smul, mul_one] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  refine ⟨fun C => ?_, fun B D => ?_⟩
  · have hkey : ∀ i j g x, x ∈ C.U i → g • x ∈ C.U j →
        (C.c j (g • x) 1 (g • x))⁻¹ * C.c x (g • x) g x * C.c i x 1 x = C.c i j g x := by
      intro i j g x hi hj
      have h1 := C.comp i x (g • x) 1 g x hi (by rw [one_smul]; exact C.mem x)
        (by rw [one_smul]; exact C.mem _)
      rw [one_smul, mul_one] at h1
      have h2 := C.comp i j (g • x) g 1 x hi hj (by rw [one_smul]; exact C.mem _)
      rw [one_mul] at h2
      rw [mul_assoc, h1, ← h2, inv_mul_cancel_left]
    have hact : ∀ h g x, C.c (g • x) (h • g • x) h (g • x) * C.c x (g • x) g x =
        C.c x ((h * g) • x) (h * g) x := by
      intro h g x
      rw [mul_smul]
      exact C.comp x (g • x) (h • g • x) g h x (C.mem x) (C.mem _) (C.mem _)
    let B : Bundle G X H :=
      { toCover := C.toCover
        a := fun g x => C.c x (g • x) g x
        act := hact
        f := fun i x => C.c i x 1 x
        smooth := fun i j => (C.cont i j).congr (fun p hp => hkey i j p.1 p.2 hp.1 hp.2) }
    refine ⟨B, ?_⟩
    unfold OMA.S_mo_40326.gauge
    refine ⟨fun i j x => C.c i j 1 x, fun i j => ?_, fun i j k l g x hi hj hk hl => ?_⟩
    · have hm : Set.MapsTo (fun x : X => ((1 : G), x)) ((coords B).U i ∩ C.U j)
          {p : G × X | p.2 ∈ C.U i ∧ p.1 • p.2 ∈ C.U j} := by
        intro x hx
        show x ∈ C.U i ∧ (1 : G) • x ∈ C.U j
        exact ⟨hx.1, by rw [one_smul]; exact hx.2⟩
      exact (C.cont i j).comp (Continuous.prodMk_right (1 : G)).continuousOn hm
    · have e : (coords B).c i k g x = C.c i k g x := hkey i k g x hi hk
      have h3 := C.comp i k l g 1 x hi hk (by rw [one_smul]; exact hl)
      have h4 := C.comp i j l 1 g x hi (by rw [one_smul]; exact hj) (by rw [one_smul]; exact hl)
      rw [one_smul, mul_one] at h4
      rw [e, h3, h4, one_mul]
  · unfold OMA.S_mo_40326.gauge OMA.S_mo_40326.iso
    constructor
    · rintro ⟨b, hb, he⟩
      refine ⟨fun x => D.f x x * b x x x * (B.f x x)⁻¹, fun g x => ?_, fun i j => ?_⟩
      · exact alg1 _ _ _ _ _ _ _ _ (he x x (g • x) (g • x) g x (B.mem x) (D.mem x) (B.mem _) (D.mem _))
      · refine (hb i j).congr (fun x hx => ?_)
        have h0 : b x x ((1 : G) • x) * ((B.f x ((1 : G) • x))⁻¹ * B.a 1 x * B.f i x) =
            ((D.f x ((1 : G) • x))⁻¹ * D.a 1 x * D.f j x) * b i j x :=
          he i j x x 1 x hx.1 hx.2 (by rw [one_smul]; exact B.mem x) (by rw [one_smul]; exact D.mem x)
        rw [one_smul, a1 B, a1 D] at h0
        exact alg2 _ _ _ _ _ _ h0
    · rintro ⟨t, ht, hc⟩
      refine ⟨fun i j x => (D.f j x)⁻¹ * t x * B.f i x, fun i j => hc i j,
        fun i j k l g x _ _ _ _ => ?_⟩
      exact alg3 _ _ _ _ _ _ _ _ (ht g x)
