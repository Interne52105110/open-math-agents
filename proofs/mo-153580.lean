import OMAStatements.S_mo_153580
import Mathlib

/-!
Two points of the quotient are equal exactly when they are related by the uniform relation.
The Hecke image of a piece is computed by choosing representatives; the second claim follows
from the exactness of the quotient and the equivariance of `mt`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_153580.main := by
  intro Q A X _ _ _ ι K γ a Y Ygen mt H _ hgen hmt
  have hsound : ∀ (x : X) (b : A) (q : Q) (k : A), k ∈ K →
      OMA.S_mo_153580.point ι K (q • x) (ι q * b * k) = OMA.S_mo_153580.point ι K x b := by
    intro x b q k hk
    have h : (OMA.S_mo_153580.uniformSetoid ι K).r (x, b) (q • x, ι q * b * k) :=
      ⟨q, k, hk, rfl, rfl⟩
    exact (Quotient.sound (s := OMA.S_mo_153580.uniformSetoid ι K) h).symm
  have hexact : ∀ (x : X) (b : A) (y : X) (c : A),
      OMA.S_mo_153580.point ι K x b = OMA.S_mo_153580.point ι K y c →
      ∃ q : Q, ∃ k ∈ K, y = q • x ∧ c = ι q * b * k := by
    intro x b y c h
    have h' := Quotient.exact (s := OMA.S_mo_153580.uniformSetoid ι K) (a := (x, b))
      (b := (y, c)) h
    exact h'
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨x, b⟩, rfl⟩ := Quotient.exists_rep w
      obtain ⟨y, hy, hyx⟩ := hw
      obtain ⟨q, k, hk, hx, hb⟩ := hexact y a x b hyx
      rw [Set.mem_iUnion]
      refine ⟨⟨k, hk⟩, ?_⟩
      show ∃ y' ∈ Y, OMA.S_mo_153580.point ι K y' (a * k * γ) = OMA.S_mo_153580.point ι K x (b * γ)
      refine ⟨y, hy, ?_⟩
      rw [hx, hb, ← hsound y (a * k * γ) q 1 K.one_mem]
      simp only [mul_one, mul_assoc]
    · intro hz
      rw [Set.mem_iUnion] at hz
      obtain ⟨⟨k, hk⟩, y, hy, rfl⟩ := hz
      rw [OMA.S_mo_153580.hecke, Set.mem_image]
      refine ⟨OMA.S_mo_153580.point ι (OMA.S_mo_153580.commonLevel K γ) y (a * k), ?_, rfl⟩
      show ∃ y' ∈ Y, OMA.S_mo_153580.point ι K y' a = OMA.S_mo_153580.point ι K y (a * k)
      refine ⟨y, hy, ?_⟩
      have h1 := hsound y a 1 k hk
      rw [one_smul, map_one, one_mul] at h1
      exact h1.symm
  · intro k y hy x b hxb
    obtain ⟨q, l, hl, hx, hb⟩ := hexact y (a * k * γ) x b hxb.symm
    exact ⟨q, ⟨l, hl⟩, hx, hb, by rw [hx, hmt, hgen y hy]⟩
