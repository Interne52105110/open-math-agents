import OMAStatements.S_arxiv_2104_02766
import Mathlib

/-!
The holonomy of a gauge-transformed colouring along a walk from u to v is g u * hol * (g v)⁻¹
(induction on the walk). Hence closed boundary holonomies stay trivial, and the edge condition
is multiplied on the left by g (src e) on both sides. The action axioms are group identities.
-/

open OMA.S_arxiv_2104_02766 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  have hol : ∀ (g : V → G) (f : E → G) {u v : V} (w : Walk D.src D.dst u v),
      holonomy (fun e => g (D.src e) * f e * (g (D.dst e))⁻¹) w =
        g u * holonomy f w * (g v)⁻¹ := by
    intro g f u v w
    induction w with
    | nil v => simp [holonomy]
    | @forward e v' p ih => simp only [holonomy, ih]; group
    | @backward e v' p ih => simp only [holonomy, ih]; group
  have key : ∀ a h b : G, (a * h * b⁻¹)⁻¹ * a = b * h⁻¹ := by
    intro a h b; group
  have pres : ∀ (g : V → G) (c : (E → G) × (P → X)), FullyFlat D c →
      FullyFlat D (gaugeTransform D g c) := by
    intro g c hc
    obtain ⟨h1, h2⟩ := hc
    simp only [FullyFlat, gaugeTransform]
    refine ⟨fun p => ?_, fun e => ?_⟩
    · rw [hol g c.1, h1 p, mul_one, mul_inv_cancel]
    · rw [hol g c.1, hol g c.1, ← mul_smul, ← mul_smul, key, key, mul_smul, mul_smul, h2 e]
  refine ⟨{ smul := fun g c => ⟨gaugeTransform D g c.val, pres g c.val c.property⟩,
            one_smul := ?one, mul_smul := ?mul }, fun g c => rfl⟩
  case one =>
    rintro ⟨⟨f, x⟩, _⟩
    apply Subtype.ext
    refine Prod.ext (funext fun e => ?_) (funext fun p => ?_)
    · show (1 : V → G) (D.src e) * f e * ((1 : V → G) (D.dst e))⁻¹ = f e
      simp
    · show (1 : V → G) (D.base p) • x p = x p
      simp
  case mul =>
    rintro g h ⟨⟨f, x⟩, _⟩
    apply Subtype.ext
    refine Prod.ext (funext fun e => ?_) (funext fun p => ?_)
    · show (g * h) (D.src e) * f e * ((g * h) (D.dst e))⁻¹ =
        g (D.src e) * (h (D.src e) * f e * (h (D.dst e))⁻¹) * (g (D.dst e))⁻¹
      simp only [Pi.mul_apply]; group
    · show (g * h) (D.base p) • x p = g (D.base p) • h (D.base p) • x p
      rw [Pi.mul_apply, mul_smul]
