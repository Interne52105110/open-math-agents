import OMAStatements.S_mo_450827
import Mathlib

/-!
The augmentation splits, so its kernel is maximal. Nilpotence places
this kernel inside every prime ideal, hence every maximal ideal equals it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450827.main := by
  intro k A _ _ _ I p hk hn
  have hm : I.IsMaximal := by
    rw [← hk]
    exact RingHom.ker_isMaximal_of_surjective p.toRingHom (fun a =>
      ⟨algebraMap k A a, p.commutes a⟩)
  have hl : IsLocalRing A := by
    apply IsLocalRing.of_unique_max_ideal
    refine ⟨I, hm, fun J hJ => Eq.symm (hm.eq_of_le hJ.ne_top ?_)⟩
    intro x hx
    obtain ⟨n, he⟩ := hn x hx
    exact hJ.isPrime.mem_of_pow_mem n (by rw [he]; exact J.zero_mem)
  exact ⟨hl, (IsLocalRing.eq_maximalIdeal hm).symm⟩
