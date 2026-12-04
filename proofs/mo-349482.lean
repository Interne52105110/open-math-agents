import OMAStatements.S_mo_349482
import Mathlib

/-!
For 0 < s < t, a t = F (t - s) (a s) and F t q = F (t - s) (F s q), so by the uniform
Lipschitz bound dist (a t) (F t q) ≤ K * dist (a s) (F s q). As s → 0+, the right side
tends to K * dist q q = 0, hence dist (a t) (F t q) = 0.
-/

open Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_349482.main := by
  intro X _ F a q T _ h0 hsg hL ha hq t ht
  obtain ⟨K, hK⟩ := hL
  have key : ∀ s ∈ Ioo 0 t, dist (a t) (F t q) ≤ K * dist (a s) (F s q) := by
    intro s hs
    have h1 : a t = F (t - s) (a s) := by
      have := ha s (t - s) hs.1 (by linarith [hs.2]) (by linarith [ht.2])
      rwa [show s + (t - s) = t by ring] at this
    have h2 : F t q = F (t - s) (F s q) := by
      have := hsg s (t - s) hs.1 (by linarith [hs.2]) q
      rwa [show s + (t - s) = t by ring] at this
    rw [h1, h2]
    exact (hK (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩).dist_le_mul _ _
  have hlim : Tendsto (fun s => (K : ℝ) * dist (a s) (F s q)) (𝓝[>] 0) (𝓝 0) := by
    have := (hq.dist (h0 q)).const_mul (K : ℝ)
    rwa [dist_self, mul_zero] at this
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (a t) (F t q) ≤ K * dist (a s) (F s q) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT ht.1) key
  exact dist_le_zero.mp (ge_of_tendsto hlim hev)
