import OMAStatements.S_mo_32345
import Mathlib

/-!
Part 1: est - x is 2k-sparse, so the lower restricted isometry bound, linearity of sense,
the triangle inequality and the minimality of est give a * dist est x <= 2 * eps.
Part 2: the unit vectors at c and at d are 1-sparse with the same image, so no decoder
can recover both.
-/

open OMA.S_mo_32345 in
theorem OMA.solution : type_of% @OMA.S_mo_32345.main := by
  classical
  intro V F T _ _ C profile
  have hlin : ∀ (pr : Finset V → E F) (u v : E C), sense pr (u - v) = sense pr u - sense pr v := by
    intro pr u v
    unfold sense
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [WithLp.ofLp_sub, Pi.sub_apply, sub_smul]
  have hs : ∀ (pr : Finset V → E F) (e : C), sense pr (PiLp.single 2 e (1 : ℝ)) = pr e.val := by
    intro pr e
    unfold sense
    rw [Finset.sum_eq_single e
      (fun b _ hb => by rw [PiLp.ofLp_single, Pi.single_eq_of_ne hb, zero_smul])
      (fun he => absurd (Finset.mem_univ e) he), PiLp.ofLp_single, Pi.single_eq_same, one_smul]
  have hsp : ∀ e : C, Sparse 1 (PiLp.single 2 e (1 : ℝ)) := fun e =>
    ⟨{e}, (Finset.card_singleton e).le, fun i hi => by
      rw [PiLp.ofLp_single, Pi.single_eq_of_ne (Finset.notMem_singleton.mp hi)]⟩
  refine ⟨fun k a ha hRIP x est data ε hx hest hfit hmin t => ?_, ?_⟩
  · obtain ⟨s₁, h₁, z₁⟩ := hx t
    obtain ⟨s₂, h₂, z₂⟩ := hest t
    have hsp2 : Sparse (2 * k) (est t - x t) :=
      ⟨s₂ ∪ s₁, by have := Finset.card_union_le s₂ s₁; omega, fun i hi => by
        rw [Finset.mem_union, not_or] at hi
        rw [WithLp.ofLp_sub, Pi.sub_apply, z₂ i hi.1, z₁ i hi.2, sub_zero]⟩
    have h1 := hRIP t _ hsp2
    rw [hlin] at h1
    have h3 := hmin t (x t) (hx t)
    have h4 := hfit t
    have h5 := dist_triangle (sense (profile t) (est t)) (data t) (sense (profile t) (x t))
    rw [dist_comm (data t), dist_eq_norm (sense (profile t) (est t))] at h5
    rw [dist_eq_norm, le_div_iff₀ ha]
    linarith
  · rintro t c d hcd hprof ⟨decode, hdec⟩
    have e1 := hdec _ (hsp c)
    have e2 := hdec _ (hsp d)
    rw [hs] at e1 e2
    rw [hprof] at e1
    have h := congrFun (congrArg WithLp.ofLp (e1.symm.trans e2)) c
    rw [PiLp.ofLp_single, PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne hcd] at h
    exact one_ne_zero h
