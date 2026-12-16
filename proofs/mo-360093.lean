import OMAStatements.S_mo_360093
import Mathlib

/-!
Vary the parabola vertically by a linear field. At the origin the
acceleration stays fixed while the slope becomes the variation parameter.
-/

open OMA.S_mo_360093 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360093.main) := by
  intro h
  let γ : ℝ → ℝ × ℝ := fun t => (t, t * t)
  let J : ℝ → ℝ × ℝ := fun t => (0, t)
  have dg (t : ℝ) : HasDerivAt γ (1, t + t) t := by
    have d := hasDerivAt_id' t
    simpa [γ] using d.prodMk (d.mul d)
  have dj (t : ℝ) : HasDerivAt J (0, 1) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t)
  have vg : deriv γ = fun t => (1, t + t) := funext fun t => (dg t).deriv
  have vj : deriv J = fun _ => (0, 1) := funext fun t => (dj t).deriv
  have ag (t : ℝ) : HasDerivAt (deriv γ) (0, 1 + 1) t := by
    rw [vg]
    exact (hasDerivAt_const t (1 : ℝ)).prodMk ((hasDerivAt_id' t).add (hasDerivAt_id' t))
  have aj (t : ℝ) : HasDerivAt (deriv J) 0 t := by
    rw [vj]
    exact hasDerivAt_const t ((0, 1) : ℝ × ℝ)
  obtain ⟨ε, he, hc⟩ := h γ J (by unfold γ; fun_prop) (by unfold J; fun_prop)
    (by intro t; simp [vg]) ⟨0, by rw [(ag 0).deriv]; norm_num⟩ (fun t => (aj t).deriv)
  let s := ε / 2
  have hs : 0 < s := by unfold s; positivity
  have dv : deriv (variation γ J s) = fun t => deriv γ t + s • deriv J t := by
    funext t
    exact ((dg t).add ((dj t).const_smul s)).deriv.trans (by rw [vg, vj])
  have av : deriv (deriv (variation γ J s)) 0 = (0, 1 + 1) := by
    rw [dv]
    exact ((ag 0).add ((aj 0).const_smul s)).deriv.trans (by simp)
  have eq := hc s (by rw [abs_of_pos hs]; unfold s; linarith)
    (by intro t; rw [dv, vg, vj]; exact fun e => by simpa using congrArg Prod.fst e) 0
  unfold curvatureSq at eq
  rw [av, (ag 0).deriv, dv, vg, vj] at eq
  norm_num at eq
  have hp : (1 : ℝ) < (1 + s ^ 2) ^ 3 := one_lt_pow₀ (by nlinarith) (by decide)
  field_simp at eq
  linarith
