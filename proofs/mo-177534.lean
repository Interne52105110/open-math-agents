import OMAStatements.S_mo_177534
import Mathlib

/-!
Normality makes the fixed vectors into an invariant submodule. It is
nonzero and thus the whole space, giving the quotient factorization.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177534.main := by
  intro G k V _ N hn _ _ _ ρ hir hv
  let W : Submodule k V :=
    { carrier := {w | ∀ n ∈ N, ρ n w = w}
      zero_mem' := fun n _ => map_zero (ρ n)
      add_mem' := fun {x y} hx hy n h => by rw [map_add, hx n h, hy n h]
      smul_mem' := fun c x hx n h => by rw [map_smul, hx n h] }
  have hw (g : G) (w : V) (h : w ∈ W) : ρ g w ∈ W := by
    intro n hN
    have e : g⁻¹ * n * g ∈ N := by simpa using hn.conj_mem n hN g⁻¹
    calc
      ρ n (ρ g w) = ρ (n * g) w := by rw [map_mul]; rfl
      _ = ρ (g * (g⁻¹ * n * g)) w := by rw [← mul_assoc g, ← mul_assoc g, mul_inv_cancel, one_mul]
      _ = ρ g w := by
        rw [map_mul]
        change ρ g (ρ (g⁻¹ * n * g) w) = _
        rw [h _ e]
  have ht : W = ⊤ := by
    rcases hir W hw with e | e
    · obtain ⟨v, hne, hv⟩ := hv
      have hm : v ∈ W := hv
      rw [e, Submodule.mem_bot] at hm
      exact (hne hm).elim
    · exact e
  have hall (n : G) (h : n ∈ N) (v : V) : ρ n v = v := by
    have hm : v ∈ W := ht.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule k V))
    exact hm n h
  exact ⟨hall, QuotientGroup.lift N ρ (fun n h => LinearMap.ext (hall n h)), fun _ => rfl⟩
