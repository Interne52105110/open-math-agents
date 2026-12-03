import OMAStatements.S_mo_301548
import Mathlib

/-!
With x = u + v i and J = x j in ℍ[K,a,1,b], one has J² = b N(x) with N(x) = u² + uv - a v²,
and (i, J, i J) is a quaternion basis for the parameters (a, 1, b N). The induced algebra map
is bijective because the 2 × 2 coordinate system has determinant N ≠ 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro K _ _ a b u v _ N hN
  let q : QuaternionAlgebra.Basis (QuaternionAlgebra K a 1 b) a 1 (b * N) :=
    { i := ⟨0, 1, 0, 0⟩
      j := ⟨0, 0, u, v⟩
      k := ⟨0, 0, v * a, u + v⟩
      i_mul_i := by ext <;> simp
      j_mul_j := by ext <;> simp [N] <;> ring
      i_mul_j := by ext <;> simp; ring
      j_mul_i := by ext <;> simp; ring }
  let f := q.liftHom
  have hf : ∀ x : QuaternionAlgebra K a 1 (b * N), f x =
      ⟨x.re, x.imI, x.imJ * u + x.imK * (v * a), x.imJ * v + x.imK * (u + v)⟩ := by
    intro x
    ext <;> simp [f, q, QuaternionAlgebra.Basis.lift]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hf] at hx
    have h1 : x.re = 0 := congrArg QuaternionAlgebra.re hx
    have h2 : x.imI = 0 := congrArg QuaternionAlgebra.imI hx
    have h3 : x.imJ * u + x.imK * (v * a) = 0 := congrArg QuaternionAlgebra.imJ hx
    have h4 : x.imJ * v + x.imK * (u + v) = 0 := congrArg QuaternionAlgebra.imK hx
    have h5 : x.imJ * N = 0 := by
      simp only [N]
      linear_combination (u + v) * h3 - (v * a) * h4
    have h6 : x.imK * N = 0 := by
      simp only [N]
      linear_combination u * h4 - v * h3
    have h7 : x.imJ = 0 := (mul_eq_zero.mp h5).resolve_right hN
    have h8 : x.imK = 0 := (mul_eq_zero.mp h6).resolve_right hN
    ext <;> simp [h1, h2, h7, h8]
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨⟨y.re, y.imI, (y.imJ * (u + v) - y.imK * (v * a)) / N,
      (y.imK * u - y.imJ * v) / N⟩, ?_⟩
    rw [hf]
    ext
    · rfl
    · rfl
    · simp only
      field_simp
      simp only [N]
      ring
    · simp only
      field_simp
      simp only [N]
      ring
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩⟩
