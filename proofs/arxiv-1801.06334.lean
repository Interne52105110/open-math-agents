import OMAStatements.S_arxiv_1801_06334
import Mathlib

/-!
The commutator bracket of p is biadditive and alternating; the Jacobi (Leibniz) identity
follows from the pre-Lie identity applied to (x, y, z), (x, z, y) and (y, z, x). The Lie ring
and Lie algebra are built over the given additive group and module structures.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ _ _ p preLie
  let L : LieRing V :=
    { (inferInstance : AddCommGroup V) with
      bracket := fun x y => p x y - p y x
      add_lie := fun x y z => by
        change p (x + y) z - p z (x + y) = (p x z - p z x) + (p y z - p z y)
        rw [map_add, LinearMap.add_apply, map_add]
        abel
      lie_add := fun x y z => by
        change p x (y + z) - p (y + z) x = (p x y - p y x) + (p x z - p z x)
        rw [map_add, map_add, LinearMap.add_apply]
        abel
      lie_self := fun x => sub_self (p x x)
      leibniz_lie := fun x y z => by
        change p x (p y z - p z y) - p (p y z - p z y) x =
          (p (p x y - p y x) z - p z (p x y - p y x)) +
            (p y (p x z - p z x) - p (p x z - p z x) y)
        have h1 := preLie x y z
        have h2 := preLie x z y
        have h3 := preLie y z x
        rw [sub_eq_iff_eq_add] at h1 h2 h3
        simp only [map_sub, LinearMap.sub_apply]
        rw [h1, h2, h3]
        abel }
  let M : @LieAlgebra K V _ L :=
    { (inferInstance : Module K V) with
      lie_smul := fun t x y => by
        change p x (t • y) - p (t • y) x = t • (p x y - p y x)
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_sub] }
  exact ⟨L, M, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
