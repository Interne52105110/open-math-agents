import OMAStatements.S_arxiv_2611_23279
import Mathlib

/-!
For each `c`, `∂g/∂s (·, c)` is strictly decreasing (T1), so by (T2) and the intermediate value
theorem it has a unique zero `s_*(c)` in `(s₋, s₊)`; `g (·, c)` increases before it and decreases
after it, so it is the maximiser and `G c = g (s_*(c), c)`. By (T4), `G c < g (s_*(c), c') ≤ G c'`
for `c < c'`. `G` is continuous as the supremum over a compact set of a jointly continuous
function (extended to the whole plane by projecting onto the rectangle). (T3) gives
`G c_L < 0 < G c_R`, hence a unique zero `c_*` by the intermediate value theorem. Finally a point
with `g = ∂g/∂s = 0` must have `s = s_*(c)` and `G c = 0`, so `c = c_*`.
-/

open OMA.S_arxiv_2611_23279 Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23279.main := by
  intro sm sp cL cR hsp hcl g gs gss gc hcont hgs hgss hgc hT1 hT2 hT3 hT4
  have cg : ∀ c ∈ Icc cL cR, ContinuousOn (fun t => g t c) (Icc sm sp) :=
    fun c hc s hs => (hgs s hs c hc).continuousWithinAt
  have cgs : ∀ c ∈ Icc cL cR, ContinuousOn (fun t => gs t c) (Icc sm sp) :=
    fun c hc s hs => (hgss s hs c hc).continuousWithinAt
  have cgc : ∀ s ∈ Icc sm sp, ContinuousOn (fun u => g s u) (Icc cL cR) :=
    fun s hs c hc => (hgc s hs c hc).continuousWithinAt
  have gs_anti : ∀ c ∈ Icc cL cR, StrictAntiOn (fun t => gs t c) (Icc sm sp) := fun c hc =>
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc sm sp) (cgs c hc)
      (fun x hx => (hgss x (interior_subset hx) c hc).mono interior_subset)
      (fun x hx => hT1 x (interior_subset hx) c hc)
  have g_mono : ∀ s ∈ Icc sm sp, StrictMonoOn (fun u => g s u) (Icc cL cR) := fun s hs =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc cL cR) (cgc s hs)
      (fun x hx => (hgc s hs x (interior_subset hx)).mono interior_subset)
      (fun x hx => hT4 s hs x (interior_subset hx))
  have hA : ∀ c ∈ Icc cL cR, ∃ s ∈ Ioo sm sp, gs s c = 0 ∧
      IsMaxOn (fun t => g t c) (Icc sm sp) s ∧ ∀ t ∈ Icc sm sp, gs t c = 0 → t = s := by
    intro c hc
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo' hsp.le (cgs c hc) ⟨(hT2 c hc).2, (hT2 c hc).1⟩
    have hs0' : gs s c = 0 := hs0
    have hsI : s ∈ Icc sm sp := Ioo_subset_Icc_self hs
    refine ⟨s, hs, hs0', ?_, ?_⟩
    · have hsub1 : Icc sm s ⊆ Icc sm sp := Icc_subset_Icc_right hs.2.le
      have hsub2 : Icc s sp ⊆ Icc sm sp := Icc_subset_Icc_left hs.1.le
      have hmono : MonotoneOn (fun t => g t c) (Icc sm s) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc sm s) ((cg c hc).mono hsub1)
          (fun x hx => (hgs x (hsub1 (interior_subset hx)) c hc).mono
            (interior_subset.trans hsub1))
          (fun x hx => by
            rw [interior_Icc] at hx
            have : gs s c < gs x c :=
              gs_anti c hc ⟨hx.1.le, (hx.2.trans hs.2).le⟩ hsI hx.2
            linarith)
      have hanti : AntitoneOn (fun t => g t c) (Icc s sp) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s sp) ((cg c hc).mono hsub2)
          (fun x hx => (hgs x (hsub2 (interior_subset hx)) c hc).mono
            (interior_subset.trans hsub2))
          (fun x hx => by
            rw [interior_Icc] at hx
            have : gs x c < gs s c :=
              gs_anti c hc hsI ⟨(hs.1.trans hx.1).le, hx.2.le⟩ hx.1
            linarith)
      intro t ht
      show g t c ≤ g s c
      rcases le_total t s with h | h
      · exact hmono ⟨ht.1, h⟩ ⟨hs.1.le, le_rfl⟩ h
      · exact hanti ⟨le_rfl, hs.2.le⟩ ⟨h, ht.2⟩ h
    · intro t ht ht0
      exact (gs_anti c hc).injOn ht hsI (ht0.trans hs0'.symm)
  choose! sf hsfI hsf0 hsfmax hsfuniq using hA
  have hG : ∀ c ∈ Icc cL cR, G g sm sp c = g (sf c) c := by
    intro c hc
    unfold G
    refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ (Ioo_subset_Icc_self (hsfI c hc)), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hsfmax c hc ht
  have hGm : StrictMonoOn (G g sm sp) (Icc cL cR) := by
    intro a ha b hb hab
    rw [hG a ha, hG b hb]
    calc g (sf a) a < g (sf a) b := g_mono (sf a) (Ioo_subset_Icc_self (hsfI a ha)) ha hb hab
      _ ≤ g (sf b) b := hsfmax b hb (Ioo_subset_Icc_self (hsfI a ha))
  have hGc : ContinuousOn (G g sm sp) (Icc cL cR) := by
    let g' : ℝ → ℝ → ℝ := fun c s =>
      g (projIcc sm sp hsp.le s : ℝ) (projIcc cL cR hcl.le c : ℝ)
    have hk : Continuous (fun p : ℝ × ℝ =>
        ((projIcc sm sp hsp.le p.2 : ℝ), (projIcc cL cR hcl.le p.1 : ℝ))) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))
    have hg' : Continuous (fun p : ℝ × ℝ => g' p.1 p.2) :=
      hcont.comp_continuous hk (fun p => ⟨Subtype.prop _, Subtype.prop _⟩)
    have := (isCompact_Icc (a := sm) (b := sp)).continuous_sSup (f := g') hg'
    refine this.continuousOn.congr (fun c hc => ?_)
    show G g sm sp c = sSup (g' c '' Icc sm sp)
    unfold G
    congr 1
    refine image_congr (fun s hs => ?_)
    show g s c = g (projIcc sm sp hsp.le s : ℝ) (projIcc cL cR hcl.le c : ℝ)
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ hc]
  have hGL : G g sm sp cL < 0 := by
    rw [hG cL (left_mem_Icc.2 hcl.le)]
    exact hT3.1 _ (Ioo_subset_Icc_self (hsfI _ (left_mem_Icc.2 hcl.le)))
  have hGR : 0 < G g sm sp cR := by
    obtain ⟨s0, hs0, hpos⟩ := hT3.2
    rw [hG cR (right_mem_Icc.2 hcl.le)]
    exact hpos.trans_le (hsfmax cR (right_mem_Icc.2 hcl.le) hs0)
  obtain ⟨cs, hcs, hcs0⟩ := intermediate_value_Ioo hcl.le hGc ⟨hGL, hGR⟩
  have hcsJ : cs ∈ Icc cL cR := Ioo_subset_Icc_self hcs
  have huniqc : ∀ c' ∈ Icc cL cR, G g sm sp c' = 0 → c' = cs :=
    fun c' hc' h => hGm.injOn hc' hcsJ (h.trans hcs0.symm)
  refine ⟨fun c hc => ⟨sf c, hsfI c hc, hsf0 c hc, hsfmax c hc, hsfuniq c hc⟩, hGc, hGm,
    ⟨cs, hcs, hcs0, huniqc⟩, ?_⟩
  refine ⟨sf cs, hsfI cs hcsJ, cs, hcs, hcs0, ?_, hsf0 cs hcsJ,
    hT1 _ (Ioo_subset_Icc_self (hsfI cs hcsJ)) cs hcsJ,
    hT4 _ (Ioo_subset_Icc_self (hsfI cs hcsJ)) cs hcsJ, ?_⟩
  · rw [← hG cs hcsJ]
    exact hcs0
  · intro s' hs' c' hc' hg0 hgs0
    have h1 : s' = sf c' := hsfuniq c' hc' s' hs' hgs0
    have h2 : c' = cs := huniqc c' hc' (by rw [hG c' hc', ← h1]; exact hg0)
    exact ⟨by rw [h1, h2], h2⟩
