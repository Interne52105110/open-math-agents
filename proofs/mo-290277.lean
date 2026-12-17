import OMAStatements.S_mo_290277
import Mathlib

/-!
Compute the action and its derivatives coordinate by coordinate. For the
last implication both gradients vanish in the second pair of coordinates,
so the symplectic pairing reduces to a two by two determinant.
-/

open OMA.S_mo_290277 in
theorem OMA.solution : type_of% @OMA.S_mo_290277.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c d hc z
      simp only [act, Prod.mk.injEq, and_true]
      constructor
      · ring
      · field_simp
    · intro z
      constructor
      · simp [act]
      · ext <;> simp [act, ha]
        field_simp
        ring
    · intro h
      have h0 := congrArg (fun z : Phase => z.1.1) (h ((0,0),0))
      have h1 := congrArg (fun z : Phase => z.1.1) (h ((1,0),0))
      simp [act] at h0 h1
      exact ⟨by linarith,h0⟩
    · intro u v
      simp only [omega, act, add_zero]
      field_simp
    · intro z
      simp [J, act]
      field_simp
  · intro r s z u X
    have d (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t*b) b 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a)
    constructor
    · have h := ((((d 1 r).mul_const z.1.1).add ((hasDerivAt_id' (0 : ℝ)).mul_const s)).prodMk
        ((hasDerivAt_const (0 : ℝ) z.1.2).div (d 1 r) (by simp))).prodMk
          (hasDerivAt_const (0 : ℝ) z.2)
      simpa [act, X, mul_comm] using! h
    · have h := (((d z.1.1 u.1.1).mul (d z.1.2 u.1.2)).const_mul r).add
        ((d z.1.2 u.1.2).const_mul s)
      convert! h using 1
      simp [omega, X]
      ring
  · intro z hz u v
    have hu : u = ((z.1.2,z.1.1),(0,0)) := by
      simp [u, OMA.S_mo_290277.gradient, J, deriv_id'']
    have hv : v = ((0,1),(0,0)) := by simp [v, OMA.S_mo_290277.gradient, J, deriv_id'']
    rw [hu,hv]
    constructor
    · intro r s h
      have a := congrArg (fun p : Phase => p.1.1) h
      have b := congrArg (fun p : Phase => p.1.2) h
      simp [hz] at a
      simp [a] at b
      exact ⟨a,b⟩
    · simp [omega]
  · intro F G z u v h hi
    have hu : u.2 = 0 := by simp [u, OMA.S_mo_290277.gradient, J]
    have hv : v.2 = 0 := by simp [v, OMA.S_mo_290277.gradient, J]
    simp [omega,hu,hv] at h
    have a := hi v.1.1 (-u.1.1) (by
      ext <;> simp [hu,hv] <;> nlinarith)
    have b := hi v.1.2 (-u.1.2) (by
      ext <;> simp [hu,hv] <;> nlinarith)
    exact one_ne_zero (hi 0 1 (by
      ext <;> simp [hv,a.1,b.1])).2

