import OMAStatements.S_mo_325252
import Mathlib

/-!
The statement is false. Let the permutations of Fin 2 act on ℤ² = (Fin 2 → ℤ) by permuting the
coordinates. An invariant additive P that is the identity on fixed vectors would satisfy
P e₀ = P e₁ and P e₀ + P e₁ = P (1,1) = (1,1), so 2 (P e₀) 0 = 1 in ℤ, which is impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325252.main) := by
  intro h
  obtain ⟨P, hP1, hP2⟩ := h (Equiv.Perm (Fin 2)) (Fin 2 → ℤ)
    (fun g => { toFun := fun a i => a (g⁻¹ i), map_zero' := rfl, map_add' := fun _ _ => rfl })
    (fun _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → ℤ, e = fun i => if i = 0 then 1 else 0 := ⟨_, rfl⟩
  have h1 := hP1 (Equiv.swap 0 1) e
  have h2 := hP2 (fun _ => 1) (fun _ => rfl)
  have h3 : (e + fun i => e ((Equiv.swap (0 : Fin 2) 1)⁻¹ i)) = fun _ => 1 := by
    funext i
    fin_cases i <;> simp [he]
  have h4 : P (fun _ => 1) = P e + P e := by
    rw [← h3, map_add]
    exact congrArg (fun z => P e + z) h1
  have h5 : (1 : ℤ) = P e 0 + P e 0 := congrFun (h2.symm.trans h4) 0
  omega
