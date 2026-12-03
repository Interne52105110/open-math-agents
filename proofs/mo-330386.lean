import OMAStatements.S_mo_330386
import Mathlib

/-!
Since A has rank three over the rationals, there are a positive integer D and an integer
matrix B with A B = D times the identity (clear denominators of a rational right inverse).
For q larger than D and a primitive residue triple a, the map h to a . (A h) is a
nontrivial character of (Z/q)^n: taking h = B (x b) with a . b = 1 gives the value D x,
and D is nonzero mod q. So each inner sum vanishes and the whole sum is zero.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_330386.main := by
  intro n A hsurj
  classical
  have step1 : ∃ D : ℕ, 0 < D ∧ ∃ B : Matrix (Fin n) (Fin 3) ℤ,
      A * B = (D : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    choose v hv using fun k : Fin 3 => hsurj (Pi.single k 1)
    obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∏ k, ∏ j, (v k j).den := ⟨_, rfl⟩
    have hDpos : 0 < D := by
      rw [hD]
      exact Finset.prod_pos fun k _ => Finset.prod_pos fun j _ => Rat.den_pos (v k j)
    have hz : ∀ k j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * v k j := by
      intro k j
      have hdvd : (v k j).den ∣ D := by
        rw [hD]
        exact (Finset.dvd_prod_of_mem (fun j => (v k j).den) (Finset.mem_univ j)).trans
          (Finset.dvd_prod_of_mem (fun k => ∏ j, (v k j).den) (Finset.mem_univ k))
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c * (v k j).num, ?_⟩
      have h1 := Rat.mul_den_eq_num (v k j)
      rw [hc]
      push_cast
      rw [← h1]
      ring
    choose z hz using hz
    obtain ⟨Bm, hBm⟩ : ∃ Bm : Matrix (Fin n) (Fin 3) ℤ, ∀ j k, Bm j k = z k j :=
      ⟨Matrix.of fun j k => z k j, fun _ _ => rfl⟩
    refine ⟨D, hDpos, Bm, ?_⟩
    ext i k
    apply Int.cast_injective (α := ℚ)
    have e : (((A * Bm) i k : ℤ) : ℚ) = (D : ℚ) * (Pi.single k (1 : ℚ) : Fin 3 → ℚ) i := by
      calc (((A * Bm) i k : ℤ) : ℚ)
          = ∑ j, (A i j : ℚ) * ((D : ℚ) * v k j) := by
            rw [Matrix.mul_apply, Int.cast_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul, hBm, hz]
        _ = (D : ℚ) * ∑ j, (A i j : ℚ) * v k j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = (D : ℚ) * (Pi.single k (1 : ℚ) : Fin 3 → ℚ) i := by
            rw [← hv k]
            rfl
    rw [e]
    by_cases h : i = k
    · subst h
      simp
    · simp [h]
  obtain ⟨D, hDpos, B, hAB⟩ := step1
  refine ⟨D, fun q _ hq => ?_⟩
  unfold OMA.S_mo_330386.completeSum
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_filter] at ha
  obtain ⟨b, hb⟩ := ha.2
  let A' : Matrix (Fin 3) (Fin n) (ZMod q) := A.map fun x => (x : ZMod q)
  let B' : Matrix (Fin n) (Fin 3) (ZMod q) := B.map fun x => (x : ZMod q)
  have hAB' : A' * B' = (D : ZMod q) • (1 : Matrix (Fin 3) (Fin 3) (ZMod q)) := by
    ext i k
    have := congrArg (Int.cast : ℤ → ZMod q) (congrFun (congrFun hAB i) k)
    simpa [A', B', Matrix.mul_apply, Matrix.one_apply] using this
  let φ : (Fin n → ZMod q) →+ ZMod q :=
    { toFun := fun h => a ⬝ᵥ (A' *ᵥ h)
      map_zero' := by simp only [Matrix.mulVec_zero, dotProduct_zero]
      map_add' := fun x y => by simp only [Matrix.mulVec_add, dotProduct_add] }
  have hψ : (ZMod.stdAddChar (N := q)).compAddMonoidHom φ ≠ 1 := by
    intro h1
    have key : ∀ x : ZMod q, ZMod.stdAddChar ((D : ZMod q) * x) = 1 := by
      intro x
      have := DFunLike.congr_fun h1 (B' *ᵥ (x • b))
      rw [AddChar.one_apply, AddChar.compAddMonoidHom_apply] at this
      have e : φ (B' *ᵥ (x • b)) = (D : ZMod q) * x := by
        show a ⬝ᵥ (A' *ᵥ (B' *ᵥ (x • b))) = _
        rw [Matrix.mulVec_mulVec, hAB', Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          dotProduct_smul, hb, smul_eq_mul, smul_eq_mul, mul_one]
      rw [← e]
      exact this
    have hD0 : (D : ZMod q) = 0 := by
      by_contra hne
      apply ZMod.isPrimitive_stdAddChar q hne
      ext x
      rw [AddChar.mulShift_apply, AddChar.one_apply]
      exact key x
    have hdvd : q ∣ D := (ZMod.natCast_eq_zero_iff D q).mp hD0
    exact absurd (Nat.le_of_dvd hDpos hdvd) (not_le.mpr hq)
  exact AddChar.sum_eq_zero_of_ne_one hψ
