import OMAStatements.S_mo_393704
import Mathlib

/-!
Over the two-element field a pure tensor has finitely many rows.
Addition preserves this property, but the diagonal series has distinct rows.
-/

open OMA.S_mo_393704 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393704.main) := by
  intro h
  let idx (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i,j]
  let row (t : TensorProduct (ZMod 2) (PowerSeries (ZMod 2)) (PowerSeries (ZMod 2)))
      (i j : ℕ) := prodSeriesMap (ZMod 2) t (idx i j)
  have fin : ∀ t, (Set.range (row t)).Finite := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      apply (Set.finite_singleton (fun _ : ℕ => (0 : ZMod 2))).subset
      rintro _ ⟨i, rfl⟩
      simp [row]
      rfl
    | tmul f g =>
      apply (Set.finite_range (fun a : ZMod 2 => fun j : ℕ => a * PowerSeries.coeff j g)).subset
      rintro _ ⟨i, rfl⟩
      exact ⟨PowerSeries.coeff i f, rfl⟩
    | add x y hx hy =>
      apply (hx.image2 (· + ·) hy).subset
      rintro _ ⟨i, rfl⟩
      exact ⟨row x i, ⟨i, rfl⟩, row y i, ⟨i, rfl⟩, by simp [row]; rfl⟩
  obtain ⟨t, ht⟩ := h (ZMod 2) (fun s => if s 0 = s 1 then 1 else 0)
  have inj : Function.Injective (row t) := by
    intro i j hij
    have e := congrFun hij j
    unfold row at e
    rw [ht] at e
    change (if i = j then (1 : ZMod 2) else 0) = (if j = j then 1 else 0) at e
    simpa using e
  exact (Set.infinite_range_of_injective inj) (fin t)
