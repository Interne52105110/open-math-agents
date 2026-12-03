import OMAStatements.S_arxiv_2309_01893
import Mathlib

/-!
For each x in [x₁, x₂] the value g₂ x lies between g₁ y₁ and g₁ y₂, so the intermediate value
theorem gives y = h x in [y₁, y₂] with g₁ y = g₂ x. The restriction of g₁ to the compact interval
is a continuous injection into a Hausdorff space, hence an embedding, so h is continuous since
g₁ ∘ h = g₂ is. The intermediate value theorem applied to x ↦ f (x, h x) gives the zero, and
injectivity of g₁ and g₂ keeps the point strictly inside both intervals.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ hm₁ hm₂ h1 h2 hneg
  have inj₁ : InjOn g₁ (Icc y₁ y₂) := by
    rcases hm₁ with h | h
    · exact h.injOn
    · exact h.injOn
  have inj₂ : InjOn g₂ (Icc x₁ x₂) := by
    rcases hm₂ with h | h
    · exact h.injOn
    · exact h.injOn
  have hx₁ : x₁ ∈ Icc x₁ x₂ := ⟨le_rfl, hx⟩
  have hx₂ : x₂ ∈ Icc x₁ x₂ := ⟨hx, le_rfl⟩
  have hy₁ : y₁ ∈ Icc y₁ y₂ := ⟨le_rfl, hy⟩
  have hy₂ : y₂ ∈ Icc y₁ y₂ := ⟨hy, le_rfl⟩
  have hex : ∀ x : Icc x₁ x₂, ∃ y : Icc y₁ y₂, g₁ y = g₂ x := by
    intro x
    have hmem : g₂ x ∈ uIcc (g₁ y₁) (g₁ y₂) := by
      rw [h1, h2, mem_uIcc]
      rcases hm₂ with h | h
      · exact Or.inl ⟨h.monotoneOn hx₁ x.2 x.2.1, h.monotoneOn x.2 hx₂ x.2.2⟩
      · exact Or.inr ⟨h.antitoneOn x.2 hx₂ x.2.2, h.antitoneOn hx₁ x.2 x.2.1⟩
    have hc : ContinuousOn g₁ (uIcc y₁ y₂) := by rwa [uIcc_of_le hy]
    obtain ⟨y, hyI, hyv⟩ := intermediate_value_uIcc hc hmem
    rw [uIcc_of_le hy] at hyI
    exact ⟨⟨y, hyI⟩, hyv⟩
  choose h hh using hex
  have hemb : Topology.IsEmbedding ((Icc y₁ y₂).domRestrict g₁) :=
    (hg₁.domRestrict.isClosedEmbedding (fun a b hab => Subtype.ext (inj₁ a.2 b.2 hab))).isEmbedding
  have hcont : Continuous h := by
    rw [hemb.continuous_iff]
    have : (Icc y₁ y₂).domRestrict g₁ ∘ h = (Icc x₁ x₂).domRestrict g₂ := funext hh
    rw [this]
    exact hg₂.domRestrict
  obtain ⟨H, Hc, Hmem, Hg⟩ : ∃ H : ℝ → ℝ, Continuous H ∧ (∀ x, H x ∈ Icc y₁ y₂) ∧
      ∀ x ∈ Icc x₁ x₂, g₁ (H x) = g₂ x :=
    ⟨fun x => (h (projIcc x₁ x₂ hx x) : ℝ), continuous_subtype_val.comp
      (hcont.comp continuous_projIcc), fun x => (h _).2, fun x hxI => by
        show g₁ (h (projIcc x₁ x₂ hx x) : ℝ) = g₂ x
        rw [hh, projIcc_of_mem hx hxI]⟩
  have H1 : H x₁ = y₁ := inj₁ (Hmem x₁) hy₁ (by rw [Hg x₁ hx₁, h1])
  have H2 : H x₂ = y₂ := inj₁ (Hmem x₂) hy₂ (by rw [Hg x₂ hx₂, h2])
  have ψc : ContinuousOn (fun x => f (x, H x)) (Icc x₁ x₂) :=
    (by fun_prop : Continuous fun x => f (x, H x)).continuousOn
  have hz : (0 : ℝ) ∈ (fun x => f (x, H x)) '' Ioo x₁ x₂ := by
    rcases mul_neg_iff.1 hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · apply intermediate_value_Ioo' hx ψc
      show (0 : ℝ) ∈ Ioo (f (x₂, H x₂)) (f (x₁, H x₁))
      rw [H1, H2]
      exact ⟨hb, ha⟩
    · apply intermediate_value_Ioo hx ψc
      show (0 : ℝ) ∈ Ioo (f (x₁, H x₁)) (f (x₂, H x₂))
      rw [H1, H2]
      exact ⟨ha, hb⟩
  obtain ⟨x, hxI, hx0⟩ := hz
  have hxI' : x ∈ Icc x₁ x₂ := Ioo_subset_Icc_self hxI
  refine ⟨x, hxI, H x, ⟨lt_of_le_of_ne (Hmem x).1 ?_, lt_of_le_of_ne (Hmem x).2 ?_⟩, hx0,
    by rw [Hg x hxI', sub_self]⟩
  · intro he
    have : g₂ x₁ = g₂ x := by rw [← h1, he, Hg x hxI']
    exact hxI.1.ne (inj₂ hx₁ hxI' this)
  · intro he
    have : g₂ x = g₂ x₂ := by rw [← h2, ← he, Hg x hxI']
    exact hxI.2.ne (inj₂ hxI' hx₂ this)
