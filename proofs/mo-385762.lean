import OMAStatements.S_mo_385762
import Mathlib

/-!
Every f in the ball takes values of size at most κR at the net points, so it has a code p : S → Q
with |⟨feature s, f⟩ - p s| ≤ η. For each possible code choose one representative of the ball with
that code (or 0 when there is none); these at most Q.card ^ S.card representatives are the centres.
Two functions of the ball with the same code differ at x by at most 2η plus
|⟨feature x - feature s, f - g⟩| ≤ δ · 2R for a net point s close to x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  intro X H _ _ _ feature _ R κ δ η hR hκ S hS Q hQ
  classical
  have hcode : ∀ f : H, ‖f‖ ≤ R → ∀ s : S, ∃ q ∈ Q,
      |OMA.S_mo_385762.value feature f s - q| ≤ η := by
    intro f hf s
    apply hQ
    show |inner ℝ (feature s) f| ≤ κ * R
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hκ s) hf (norm_nonneg _) ((norm_nonneg _).trans (hκ s)))
  have hrep : ∀ p : S → ℝ, ∃ g : H, ‖g‖ ≤ R ∧
      ((∃ f : H, ‖f‖ ≤ R ∧ ∀ s : S, |OMA.S_mo_385762.value feature f s - p s| ≤ η) →
        ∀ s : S, |OMA.S_mo_385762.value feature g s - p s| ≤ η) := by
    intro p
    by_cases h : ∃ f : H, ‖f‖ ≤ R ∧ ∀ s : S, |OMA.S_mo_385762.value feature f s - p s| ≤ η
    · obtain ⟨f, hf1, hf2⟩ := h
      exact ⟨f, hf1, fun _ => hf2⟩
    · exact ⟨0, by rw [norm_zero]; exact hR, fun h' => absurd h' h⟩
  choose rep hrep1 hrep2 using hrep
  refine ⟨(Fintype.piFinset (fun _ : S => Q)).image rep, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  · intro g hg
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hg
    exact hrep1 p
  · intro f hf
    choose p hpQ hp using hcode f hf
    refine ⟨rep p, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr hpQ), fun x => ?_⟩
    have hg := hrep2 p ⟨f, hf, hp⟩
    have hgR := hrep1 p
    obtain ⟨s, hs, hxs⟩ := hS x
    have a1 : |OMA.S_mo_385762.value feature f s - p ⟨s, hs⟩| ≤ η := hp ⟨s, hs⟩
    have a2 : |OMA.S_mo_385762.value feature (rep p) s - p ⟨s, hs⟩| ≤ η := hg ⟨s, hs⟩
    have key : OMA.S_mo_385762.value feature f x - OMA.S_mo_385762.value feature (rep p) x
        = inner ℝ (feature x - feature s) (f - rep p)
          + (OMA.S_mo_385762.value feature f s - p ⟨s, hs⟩)
          - (OMA.S_mo_385762.value feature (rep p) s - p ⟨s, hs⟩) := by
      simp only [OMA.S_mo_385762.value, inner_sub_left, inner_sub_right]
      ring
    have hfg : ‖f - rep p‖ ≤ 2 * R := (norm_sub_le f (rep p)).trans (by linarith)
    have hb : |inner ℝ (feature x - feature s) (f - rep p)| ≤ δ * (2 * R) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hxs hfg (norm_nonneg _) ((norm_nonneg _).trans hxs))
    have b1 := abs_le.mp a1
    have b2 := abs_le.mp a2
    have b3 := abs_le.mp hb
    rw [key, abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
