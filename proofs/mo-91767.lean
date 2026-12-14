import OMAStatements.S_mo_91767
import Mathlib

/-!
Use coordinatewise multiplication with zero differential in dimension one.
Minimality kills unary insertions. The three remaining binary insertions
on the degree-one basis vector all have positive sign.
-/

open OMA.S_mo_91767 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_91767.main) := by
  intro h
  let V := Fin 1 → ℚ
  let D : DGData 1 :=
    { d := 0
      d_sq := by simp
      μ := LinearMap.mul ℚ V
      μ_assoc := fun x y z => mul_assoc x y z
      deg := fun _ => 1
      d_deg := by simp
      leibniz := by simp }
  obtain ⟨o, _, _, _⟩ := h 1 D
  let e : Fin 1 → ℚ := Pi.single 0 1
  have prod : o.mops 2 ![e,e] = e := by
    have hh := o.prod_homotopy 0 0
    obtain ⟨x,hx⟩ := hh
    change (0 : Fin 1 → ℚ) = o.mops 2 ![e,e] - e * e at hx
    rw [sub_eq_zero.mp hx.symm]
    funext i
    fin_cases i
    simp [e]
  have pair (x : Fin 2 → Fin 1 → ℚ) (h0 : x 0 = e) (h1 : x 1 = e) : o.mops 2 x = e := by
    have hx : x = ![e,e] := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
    rw [hx, prod]
  have van (n : ℕ) (x : Fin n → Fin 1 → ℚ) (i : Fin n) (hi : x i = 0) : o.mops n x = 0 := by
    have he : Function.update x i ((0 : ℚ) • x i) = x := by
      rw [zero_smul, ← hi, Function.update_eq_self]
    have hv := o.multilinear_smul n i x 0 (x i)
    rw [he, zero_smul] at hv
    exact hv
  have hh := o.ainf_relations 3 (fun _ => 0)
  let s : Finset (ℕ × ℕ × ℕ × ℕ) := {(0,2,1,0), (1,2,0,0), (1,2,0,1)}
  rw [← Finset.sum_subset (s₁ := s) (by decide) ?_] at hh
  · have eval (a b j : ℕ) (hs : a + 2 + b = 3) (hj : j ≤ a) :
        insertionTerm o.mops D.deg 3 a 2 b j hs hj (fun _ => 0) = e := by
      have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with rfl | rfl
      · obtain rfl : b = 1 := by omega
        obtain rfl : j = 0 := by omega
        unfold insertionTerm
        rw [Finset.range_zero, Finset.sum_empty, if_pos (show Even (0 : ℕ) by decide), one_smul]
        apply pair
        · apply pair <;> rfl
        · rfl
      · obtain rfl : b = 0 := by omega
        have hj' : j = 0 ∨ j = 1 := by omega
        unfold insertionTerm
        have hsign : Even (∑ t ∈ Finset.range j, (if _h : t < 3 then (D.deg (0 : Fin 1)).toNat + 1 else 0)) := by
          rcases hj' with rfl | rfl <;> decide
        rw [if_pos hsign, one_smul]
        apply pair
        · rfl
        · apply pair <;> rfl
    simp [s, eval] at hh
    have ht := congrFun hh 0
    norm_num [e] at ht
  · rintro ⟨a,b,c,j⟩ _ hn
    dsimp only
    split
    next ht =>
      obtain ⟨hs,hb,hj⟩ := ht
      have hcase : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hcase with rfl | rfl | rfl
      · unfold insertionTerm
        rw [o.minimal]
        suffices hz : ∀ x, o.mops (a + (1 + c)) (Fin.append x (Fin.append (fun _ : Fin 1 => (0 : Fin 1 → ℚ)) (fun _ : Fin c => e))) = 0 by
          rw [hz, smul_zero]
        intro x
        apply van _ _ (Fin.natAdd a (Fin.castAdd c (0 : Fin 1)))
        simp
      · simp [s] at hn
        omega
      · obtain rfl : a = 0 := by omega
        obtain rfl : c = 0 := by omega
        unfold insertionTerm
        rw [o.minimal, smul_zero]
    next => rfl
