import OMAStatements.S_arxiv_2611_19679
import Mathlib

/-!
The capped time to collision equals the first contact time minus the start time whenever a
transversal first contact exists. Restarting the flow at an earlier time `s + k` keeps the same
first contact `c` (cocycle law), the first component stays positive up to `c` by the
intermediate value theorem, and the time to collision drops by `k`.
-/

open OMA.S_arxiv_2611_19679 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hid hflow hcont s x hdom k hk hkt
  have hA : ∀ s x c, firstContact Z T s x c → ttc Z T s x = c - s := by
    intro s x c hc
    unfold firstContact at hc
    obtain ⟨⟨⟨⟨hsc, hcT'⟩, hzero⟩, hleast⟩, hcT, hneg⟩ := hc
    unfold ttc
    have hL : IsLeast (insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}) c := by
      refine ⟨Set.mem_insert_of_mem _ ⟨⟨hsc, hcT'⟩, hzero, hneg⟩, ?_⟩
      intro r hr
      rcases hr with hr | ⟨hr1, hr2, -⟩
      · rw [hr]
        exact hcT.le
      · exact hleast ⟨hr1, hr2⟩
    rw [hL.csInf_eq]
  unfold transversalDomain at hdom
  obtain ⟨hs0, hsT, hx, c, hc⟩ := hdom
  have hc' := hc
  unfold firstContact at hc'
  obtain ⟨⟨⟨⟨_, hcT'⟩, hzero⟩, hleast⟩, hcT, hneg⟩ := hc'
  rw [hA s x c hc] at hkt ⊢
  have hI : ∀ u : ℝ, 0 ≤ u → u ≤ T → u ∈ Set.Icc (0 : ℝ) (T + 1) :=
    fun u h1 h2 => ⟨h1, by linarith⟩
  have hfl : ∀ u : ℝ, 0 ≤ u → u ≤ T → Z (s + k) (Z s x (s + k)) u = Z s x u :=
    fun u h1 h2 => hflow s (hI s hs0 hsT.le) x (s + k) (hI _ (by linarith) (by linarith)) u
      (hI u h1 h2)
  have h1 : firstContact Z T (s + k) (Z s x (s + k)) c := by
    unfold firstContact
    refine ⟨⟨⟨⟨by linarith, hcT'⟩, ?_⟩, ?_⟩, hcT, ?_⟩
    · rw [hfl c (by linarith) hcT']
      exact hzero
    · rintro r ⟨⟨hr1, hr2⟩, hr3⟩
      rw [hfl r (by linarith) hr2] at hr3
      exact hleast ⟨⟨by linarith, hr2⟩, hr3⟩
    · rw [hfl c (by linarith) hcT']
      exact hneg
  have h2 : 0 < (Z s x (s + k)).1 := by
    by_contra hn
    rw [not_lt] at hn
    have hcon : ContinuousOn (fun r => (Z s x r).1) (Set.Icc s (s + k)) :=
      (hcont s (hI s hs0 hsT.le) x).mono (Set.Icc_subset_Icc hs0 (by linarith))
    have hmem : (0 : ℝ) ∈ Set.Icc ((fun r => (Z s x r).1) (s + k)) ((fun r => (Z s x r).1) s) :=
      ⟨hn, by
        show (0 : ℝ) ≤ (Z s x s).1
        rw [hid s (hI s hs0 hsT.le) x]
        exact hx.le⟩
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := intermediate_value_Icc' (by linarith : s ≤ s + k) hcon hmem
    have := hleast ⟨⟨hr1, by linarith⟩, hr3⟩
    linarith
  refine ⟨?_, ?_⟩
  · unfold transversalDomain
    exact ⟨by linarith, by linarith, h2, c, h1⟩
  · rw [hA _ _ c h1]
    ring
