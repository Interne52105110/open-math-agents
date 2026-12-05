import OMAStatements.S_mo_106100
import Mathlib

/-!
Every point of the orbit is real (a quotient of two reals), so a curve staying in the orbit near 0 has
imaginary part eventually 0, hence its velocity v is real and star v = v. So every velocity, and every
element of their complex span, lies in the kernel of fst - snd. But (1, 0) does not.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106100.main) := by
  intro h
  dsimp only at h
  have h1 := h (show ((1 : ℂ), (0 : ℂ)) ∈ {p : ℂ × ℂ | p.2 = 0} from rfl)
  have h2 : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.ker (LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ) := by
    refine Submodule.span_le.mpr ?_ h1
    rintro p ⟨c, v, -, hev, hd, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.fst_apply,
      LinearMap.snd_apply]
    have hz : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds 0] (fun t => (c t).im) := hev.mono fun t ht => by
      obtain ⟨g, -, hg⟩ := ht
      show (0 : ℝ) = (c t).im
      rw [hg, ← Complex.ofReal_div, Complex.ofReal_im]
    have hd' : HasDerivAt (fun t => (c t).im) v.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have hv : v.im = 0 := (hd'.congr_of_eventuallyEq hz).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hs : star v = v := by
      rw [← starRingEnd_apply]
      exact Complex.conj_eq_iff_im.mpr hv
    rw [hs, sub_self]
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    sub_zero] at h2
  exact one_ne_zero h2
