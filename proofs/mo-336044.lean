import OMAStatements.S_mo_336044
import Mathlib

/-!
First part: residues of units are nonzero with inverse residues, so the ratio is one exactly
when both the residues and the residues of the inverses agree; every nonzero constant is a
ratio by the lifting property with the second unit equal to one.
Second part: the standard diagram chase (lift `j x` along `b₁`, correct the lift by a
boundary coming from `C₀` so that it is killed by `q`, then pull it back along `i`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_336044.main := by
  refine ⟨?_, ?_⟩
  · intro R S K _ _ _ u v
    refine ⟨?_, ?_⟩
    · intro x x' y y' hxx hyy
      have hu : u.r x * u.r x' = 1 := by rw [← u.mul, hxx, u.one]
      have hv : v.r y * v.r y' = 1 := by rw [← v.mul, hyy, v.one]
      grind
    · intro t ht
      obtain ⟨x, x', hxx, hrx⟩ := u.lift t ht
      refine ⟨x, x', 1, 1, hxx, ?_, ?_⟩
      · grind
      · rw [v.one, hrx]
        grind
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b₀ _ _ _ _ _ j _ _ q _ hk hr hja hb2 hqc hcq
      hqsub hbsub hbb hp hqi hj hb2ex hc1ex x hx
    obtain ⟨t, ht⟩ := hb2ex (j x) (by rw [hb2, hx, hk])
    obtain ⟨w, hw⟩ := hc1ex (q t) (by rw [hcq, ht, hr])
    obtain ⟨y, hy⟩ := hp w
    obtain ⟨u, hu⟩ := hqi (t - b₀ y) (by rw [hqsub, hqc, hy, hw]; grind)
    refine ⟨u, hj _ _ ?_⟩
    rw [hja, hu, hbsub, hbb, ht]
    grind
