import OMAStatements.S_mo_420651
import Mathlib

/-!
The corner map preserves multiplication, identity and adjoint. The range of an intertwiner is invariant, so irreducibility forces surjectivity.
-/

open OMA.S_mo_420651 in
theorem OMA.solution : type_of% @OMA.S_mo_420651.main := by
  constructor
  · have one : cornerEmbed 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cornerEmbed]
    have mul (A B) : cornerEmbed (A * B) = cornerEmbed A * cornerEmbed B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [cornerEmbed, Matrix.mul_apply, Fin.sum_univ_succ]
    have adj (A) : cornerEmbed (star A) = star (cornerEmbed A) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cornerEmbed]
    let φ : Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 3) ℂ :=
      { toFun := fun U => ⟨cornerEmbed U.val, Matrix.mem_unitaryGroup_iff.mpr (by
          rw [← adj, ← mul, Matrix.mem_unitaryGroup_iff.mp U.property, one])⟩
        map_one' := Subtype.ext one
        map_mul' := fun U V => Subtype.ext (mul U.val V.val) }
    refine ⟨φ, fun _ => rfl, ?_⟩
    intro U V h
    have e : cornerEmbed U.val = cornerEmbed V.val := congrArg Subtype.val h
    let i : Fin 2 → Fin 3 := ![0,2]
    have recover (A) (j k : Fin 2) : cornerEmbed A (i j) (i k) = A j k := by
      fin_cases j <;> fin_cases k <;> rfl
    apply Subtype.ext
    ext j k
    rw [← recover U.val, ← recover V.val, e]
  · intro H V W _ _ _ _ _ ρ σ hi T hn ht
    rcases hi (LinearMap.range T) (by
      rintro h _ ⟨v,rfl⟩
      exact ⟨ρ h v,ht h v⟩) with h | h
    · exact (hn (LinearMap.range_eq_bot.mp h)).elim
    · exact LinearMap.range_eq_top.mp h
