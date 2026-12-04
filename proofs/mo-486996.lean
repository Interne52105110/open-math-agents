import OMAStatements.S_mo_486996
import Mathlib

/-!
If such an `f` exists, then `f X = 1`, so `f (act g X) = η g`. This value is a real number in
`[0, 1]` of norm `1`, hence equals `1`. Conversely, if `η` is trivial, the invariant real bump
function `b`, viewed as a complex function, has all the required properties.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_486996.main := by
  intro G E _ _ _ act η X Ω hb
  obtain ⟨b, hbs, hb01, hb1, hbsupp, hbinv⟩ := hb
  constructor
  · rintro ⟨f, -, hf01, hf1, -, hfeq⟩ g
    have hfX : f X = 1 := hf1.self_of_nhds
    have h1 : f (act g X) = (η g : ℂ) := by rw [hfeq, hfX, mul_one]
    obtain ⟨r, ⟨hr0, -⟩, hr⟩ := hf01 (act g X)
    rw [h1] at hr
    have hnorm : ‖(η g : ℂ)‖ = 1 := Circle.norm_coe (η g)
    rw [← hr, Complex.norm_real, Real.norm_of_nonneg hr0] at hnorm
    apply Circle.ext
    rw [← hr, hnorm]
    simp
  · intro hη
    refine ⟨fun Y => (b Y : ℂ), ?_, ?_, ?_, ?_, ?_⟩
    · exact Complex.ofRealCLM.contDiff.comp hbs
    · intro Y
      exact ⟨b Y, hb01 Y, rfl⟩
    · filter_upwards [hb1] with Y hY
      simp [hY]
    · have hsupp : Function.support (fun Y => (b Y : ℂ)) = Function.support b := by
        ext Y
        simp
      unfold tsupport
      rw [hsupp]
      exact hbsupp
    · intro g Y
      rw [hη g]
      simp [hbinv g Y]
