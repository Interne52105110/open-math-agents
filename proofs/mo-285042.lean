import OMAStatements.S_mo_285042
import Mathlib

/-!
Bezout kills every differential. Its Q term also projects a lift into the kernel of δ.
-/

open OMA.S_mo_285042 in
theorem OMA.solution : type_of% @OMA.S_mo_285042.main := by
  intro K _ i A H B V F L D _ _ _ _ _ _ _ _ _ _ _ _ _ _ j δ edge ev E W d q P Q he hc hp hq hl hs h0 hstep hend hex
  obtain ⟨a,b,hab⟩ := hc
  have pv (v : V) : P • v = 0 := he (by rw [map_smul, hp, map_zero])
  have hd (n : ℕ) (hn : n < i) : d n = 0 := by
    apply LinearMap.ext
    intro x
    have px : P • x = 0 := Subtype.ext (pv x.val)
    have qx : Q • d n x = 0 := by
      obtain ⟨y,hy⟩ := hs n hn (d n x)
      have qy : Q • y = 0 := Subtype.ext (hl n hn y.val)
      rw [← hy, ← map_smul, qy, map_zero]
    calc
      d n x = (a * P + b * Q) • d n x := by rw [hab, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, mul_smul, qx, ← map_smul, px, map_zero, smul_zero, smul_zero, add_zero]
  have sur : Function.Surjective edge := by
    intro v
    apply (hend v).mp
    suffices ∀ n ≤ i, v ∈ E n from this i le_rfl
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      intro hn
      exact (hstep n hn v).mpr ⟨ih (by omega), by rw [hd n hn]; rfl⟩
  refine ⟨hd, sur, ?_⟩
  intro v
  obtain ⟨y,rfl⟩ := sur v
  obtain ⟨x,hx⟩ := (hex (b • Q • y)).mp (by rw [map_smul, map_smul, hq, smul_zero])
  refine ⟨x, ?_⟩
  rw [LinearMap.comp_apply, hx, map_smul, map_smul]
  have h := congrArg (fun r : Polynomial K => r • edge y) hab
  simpa only [add_smul, mul_smul, pv, smul_zero, zero_add, one_smul] using h
