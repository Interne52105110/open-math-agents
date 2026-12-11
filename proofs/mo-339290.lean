import OMAStatements.S_mo_339290
import Mathlib

/-!
For each `R : AssocAlg` we package its operations into a Mathlib `Ring` instance, restate
every goal in ring notation (definitional unfolding) and finish with `noncomm_ring`/`abel`
after expanding the additive maps and the derivation rule `f (x y) = x f y + f x y`.
The identification `Hom_{A^e}(A, A) ≃ Z(A)` is evaluation at `1`, with inverse `z ↦ (x ↦ z x)`.
The witness is `ℤ[x, y]/(x², xy, y²) = ℤ³` with `D₁ = x ∂/∂x`, `D₂ = y ∂/∂x`:
`[D₁, D₂] x = -y ≠ 0`, the algebra is commutative so inner derivations vanish, and `D₁ x = x`.
-/

open OMA.S_mo_339290 in
theorem OMA.solution : type_of% @OMA.S_mo_339290.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    let _ : Ring R.A := @Ring.ofMinimalAxioms R.A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
      R.one_mul R.mul_one R.left_distrib R.right_distrib
    refine ⟨?_, ?_, ?_⟩
    · intro a x y
      change x * (a * y - y * a) - (a * (x * y) - x * y * a) + (a * x - x * a) * y = 0
      noncomm_ring
    · intro f x y z
      change x * (y * f.toFun z - f.toFun (y * z) + f.toFun y * z)
          - (x * y * f.toFun z - f.toFun (x * y * z) + f.toFun (x * y) * z)
          + (x * f.toFun (y * z) - f.toFun (x * (y * z)) + f.toFun x * (y * z))
          - (x * f.toFun y - f.toFun (x * y) + f.toFun x * y) * z = 0
      rw [mul_assoc x y z]
      noncomm_ring
    · intro f x y
      change x * f.toFun y - f.toFun (x * y) + f.toFun x * y =
        -(f.toFun (x * y) - f.toFun x * y - x * f.toFun y)
      abel
  · intro R
    let _ : Ring R.A := @Ring.ofMinimalAxioms R.A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
      R.one_mul R.mul_one R.left_distrib R.right_distrib
    have hcen : ∀ z : R.A, IsCocycle0 R z → ∀ a : R.A, R.mul z a = R.mul a z :=
      fun z hz a => sub_eq_zero.1 (hz a)
    have c1 : ∀ φ : BimodEnd R, IsCocycle0 R (φ.toFun R.one) := by
      intro φ x
      change R.add (R.mul (φ.toFun R.one) x) (R.neg (R.mul x (φ.toFun R.one))) = R.zero
      rw [← φ.map_right, ← φ.map_left, R.one_mul, R.mul_one]
      exact R.add_neg _
    refine ⟨⟨⟨fun φ => ⟨φ.toFun R.one, c1 φ⟩,
      fun z => ⟨fun x => R.mul z.val x, fun a x => ?_, fun x b => ?_⟩, ?_, ?_⟩,
      fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
    · rw [← R.mul_assoc, hcen z.val z.2 a, R.mul_assoc]
    · exact (R.mul_assoc _ _ _).symm
    · intro φ
      rcases φ with ⟨g, hl, hr⟩
      simp only [BimodEnd.mk.injEq]
      funext x
      rw [← hr, R.one_mul]
    · intro z
      exact Subtype.ext (R.mul_one _)
    · intro φ ψ
      have key : φ.toFun (ψ.toFun R.one) = ψ.toFun (φ.toFun R.one) := by
        have e1 : φ.toFun (ψ.toFun R.one) = R.mul (ψ.toFun R.one) (φ.toFun R.one) := by
          rw [← φ.map_left, R.mul_one]
        have e2 : ψ.toFun (φ.toFun R.one) = R.mul (ψ.toFun R.one) (φ.toFun R.one) := by
          rw [← ψ.map_right, R.one_mul]
        rw [e1, e2]
      simp only [compBimodEnd, BimodEnd.mk.injEq]
      funext x
      have a1 : φ.toFun (ψ.toFun x) = R.mul (φ.toFun (ψ.toFun R.one)) x := by
        rw [← φ.map_right, ← ψ.map_right, R.one_mul]
      have a2 : ψ.toFun (φ.toFun x) = R.mul (ψ.toFun (φ.toFun R.one)) x := by
        rw [← ψ.map_right, ← φ.map_right, R.one_mul]
      rw [a1, a2, key]
  · intro R
    let _ : Ring R.A := @Ring.ofMinimalAxioms R.A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
      R.one_mul R.mul_one R.left_distrib R.right_distrib
    have fadd : ∀ (f : Cochain1 R) (x y : R.A), f.toFun (x + y) = f.toFun x + f.toFun y :=
      fun f x y => f.map_add x y
    have fsub : ∀ (f : Cochain1 R) (x y : R.A), f.toFun (x - y) = f.toFun x - f.toFun y := by
      intro f x y
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact (f.map_add x (-y)).trans (congrArg (fun t => f.toFun x + t) (f.map_neg y))
    have der : ∀ f : Cochain1 R, IsCocycle1 R f → ∀ x y : R.A,
        f.toFun (x * y) = x * f.toFun y + f.toFun x * y := by
      intro f hf x y
      have h : x * f.toFun y - f.toFun (x * y) + f.toFun x * y = 0 := hf x y
      have e : f.toFun (x * y) = x * f.toFun y + f.toFun x * y -
          (x * f.toFun y - f.toFun (x * y) + f.toFun x * y) := by abel
      rw [e, h, sub_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf z hz x
      change f.toFun z * x - x * f.toFun z = 0
      have hzc : ∀ a : R.A, z * a = a * z := fun a => sub_eq_zero.1 (hz a)
      have e1 := der f hf z x
      have e2 := der f hf x z
      rw [hzc x, e2, hzc (f.toFun x)] at e1
      have e3 : f.toFun z * x - x * f.toFun z =
          (f.toFun x * z + f.toFun z * x) - (x * f.toFun z + f.toFun x * z) := by abel
      rw [e3, ← e1, sub_self]
    · intro a z hz
      change a * z - z * a = 0
      rw [sub_eq_zero]
      exact (sub_eq_zero.1 (hz a)).symm
    · intro f g hf hg x y
      change x * (f.toFun (g.toFun y) - g.toFun (f.toFun y))
          - (f.toFun (g.toFun (x * y)) - g.toFun (f.toFun (x * y)))
          + (f.toFun (g.toFun x) - g.toFun (f.toFun x)) * y = 0
      rw [der g hg x y, der f hf x y, fadd, fadd, der f hf, der f hf, der g hg, der g hg]
      noncomm_ring
    · intro f hf a x
      change f.toFun (a * x - x * a) - (a * f.toFun x - f.toFun x * a) =
        f.toFun a * x - x * f.toFun a
      rw [fsub, der f hf, der f hf]
      abel
    · intro f g x
      change (f.toFun (g.toFun x) - g.toFun (f.toFun x)) +
        (g.toFun (f.toFun x) - f.toFun (g.toFun x)) = 0
      abel
    · intro f g h x
      change (f.toFun (g.toFun (h.toFun x) - h.toFun (g.toFun x))
            - (g.toFun (h.toFun (f.toFun x)) - h.toFun (g.toFun (f.toFun x))))
          + (g.toFun (h.toFun (f.toFun x) - f.toFun (h.toFun x))
            - (h.toFun (f.toFun (g.toFun x)) - f.toFun (h.toFun (g.toFun x))))
          + (h.toFun (f.toFun (g.toFun x) - g.toFun (f.toFun x))
            - (f.toFun (g.toFun (h.toFun x)) - g.toFun (f.toFun (h.toFun x)))) = 0
      rw [fsub, fsub, fsub]
      abel
    · intro f hf μ hμ x y z
      have madl : ∀ a b c : R.A, μ.toFun (a + b) c = μ.toFun a c + μ.toFun b c :=
        μ.map_add_left
      have madr : ∀ a b c : R.A, μ.toFun a (b + c) = μ.toFun a b + μ.toFun a c :=
        μ.map_add_right
      have hc : ∀ a b c : R.A,
          a * μ.toFun b c - μ.toFun (a * b) c + μ.toFun a (b * c) - μ.toFun a b * c = 0 := hμ
      have E1 : f.toFun (x * μ.toFun y z - μ.toFun (x * y) z + μ.toFun x (y * z)
          - μ.toFun x y * z) = 0 := by
        rw [hc x y z]
        exact f.map_zero
      rw [fsub, fadd, fsub, der f hf, der f hf] at E1
      have E2 := hc (f.toFun x) y z
      have E3 := hc x (f.toFun y) z
      have E4 := hc x y (f.toFun z)
      change x * (f.toFun (μ.toFun y z) - μ.toFun (f.toFun y) z - μ.toFun y (f.toFun z))
          - (f.toFun (μ.toFun (x * y) z) - μ.toFun (f.toFun (x * y)) z
              - μ.toFun (x * y) (f.toFun z))
          + (f.toFun (μ.toFun x (y * z)) - μ.toFun (f.toFun x) (y * z)
              - μ.toFun x (f.toFun (y * z)))
          - (f.toFun (μ.toFun x y) - μ.toFun (f.toFun x) y - μ.toFun x (f.toFun y)) * z = 0
      rw [der f hf x y, der f hf y z, madl, madr]
      calc _ = (x * f.toFun (μ.toFun y z) + f.toFun x * μ.toFun y z
                - f.toFun (μ.toFun (x * y) z) + f.toFun (μ.toFun x (y * z))
                - (μ.toFun x y * f.toFun z + f.toFun (μ.toFun x y) * z))
              - (f.toFun x * μ.toFun y z - μ.toFun (f.toFun x * y) z
                  + μ.toFun (f.toFun x) (y * z) - μ.toFun (f.toFun x) y * z)
              - (x * μ.toFun (f.toFun y) z - μ.toFun (x * f.toFun y) z
                  + μ.toFun x (f.toFun y * z) - μ.toFun x (f.toFun y) * z)
              - (x * μ.toFun y (f.toFun z) - μ.toFun (x * y) (f.toFun z)
                  + μ.toFun x (y * f.toFun z) - μ.toFun x y * f.toFun z) := by
            noncomm_ring
        _ = 0 := by
            rw [E1, E2, E3, E4]
            simp
    · intro f g hf x y
      change f.toFun (x * g.toFun y - g.toFun (x * y) + g.toFun x * y)
          - (f.toFun x * g.toFun y - g.toFun (f.toFun x * y) + g.toFun (f.toFun x) * y)
          - (x * g.toFun (f.toFun y) - g.toFun (x * f.toFun y) + g.toFun x * f.toFun y) =
        x * (f.toFun (g.toFun y) - g.toFun (f.toFun y))
          - (f.toFun (g.toFun (x * y)) - g.toFun (f.toFun (x * y)))
          + (f.toFun (g.toFun x) - g.toFun (f.toFun x)) * y
      rw [fadd, fsub, der f hf, der f hf, der f hf x y, fadd g]
      noncomm_ring
  · refine ⟨{ A := ℤ × ℤ × ℤ
              zero := (0, 0, 0)
              one := (1, 0, 0)
              add := fun u v => (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
              neg := fun u => (-u.1, -u.2.1, -u.2.2)
              mul := fun u v => (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1, u.1 * v.2.2 + u.2.2 * v.1)
              add_assoc := fun u v w => by ext <;> dsimp only <;> ring
              add_comm := fun u v => by ext <;> dsimp only <;> ring
              zero_add := fun u => by ext <;> dsimp only <;> ring
              add_neg := fun u => by ext <;> dsimp only <;> ring
              mul_assoc := fun u v w => by ext <;> dsimp only <;> ring
              one_mul := fun u => by ext <;> dsimp only <;> ring
              mul_one := fun u => by ext <;> dsimp only <;> ring
              left_distrib := fun u v w => by ext <;> dsimp only <;> ring
              right_distrib := fun u v w => by ext <;> dsimp only <;> ring },
            ⟨fun u => (0, u.2.1, 0), rfl, ?_, ?_⟩, ⟨fun u => (0, 0, u.2.1), rfl, ?_, ?_⟩,
            (0, 1, 0), ?_, ?_, ⟨(0, 1, 0), ?_⟩, ?_, ?_, ?_⟩
    · intro u v
      exact Prod.ext (by simp) (Prod.ext rfl (by simp))
    · intro u
      exact Prod.ext (by simp) (Prod.ext rfl (by simp))
    · intro u v
      exact Prod.ext (by simp) (Prod.ext (by simp) rfl)
    · intro u
      exact Prod.ext (by simp) (Prod.ext (by simp) rfl)
    · intro u v
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [delta1Fn, AssocAlg.sub] <;> ring
    · intro u v
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [delta1Fn, AssocAlg.sub] <;> ring
    · intro h
      exact absurd (congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) h) (by decide)
    · rintro ⟨⟨a1, a2, a3⟩, ha⟩
      have h2 : (-1 : ℤ) = a1 * 0 + a3 * 0 + -(0 * a3 + 0 * a1) :=
        congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) (ha (0, 1, 0))
      omega
    · intro u
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [delta0Fn, AssocAlg.sub] <;> ring
    · intro h
      exact absurd (congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h) (by decide)
