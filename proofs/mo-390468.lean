import OMAStatements.S_mo_390468
import Mathlib

/-!
The graph lies in the center and meets each coordinate axis trivially. Coordinate images commute before taking the quotient.
-/

open OMA.S_mo_390468 in
theorem OMA.solution : type_of% @OMA.S_mo_390468.main := by
  intro G H _ _ A B ha hb e N i j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨g, h⟩
    exact Prod.ext ((ha z.2).comm g).symm
      (((Subgroup.center H).inv_mem (hb (e z).2)).comm h).symm
  · intro x y h
    have hh : i (x / y) = 1 := by rw [map_div, h, div_eq_mul_inv, mul_inv_cancel]
    obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff (N := N) (x / y, 1)).mp hh
    have he : e z = 1 := Subtype.ext (by
      have t : (1 : H) = (e z).val⁻¹ := congrArg Prod.snd hz
      simpa using t.symm)
    have h1 := e.injective (he.trans (map_one e).symm)
    subst z
    exact div_eq_one.mp (congrArg Prod.fst hz)
  · intro x y h
    have hh : j (x / y) = 1 := by rw [map_div, h, div_eq_mul_inv, mul_inv_cancel]
    obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff (N := N) (1, x / y)).mp hh
    have h1 : z = 1 := Subtype.ext (congrArg Prod.fst hz).symm
    subst z
    apply div_eq_one.mp
    simpa using congrArg Prod.snd hz
  · intro g h
    change (QuotientGroup.mk' N) (g, 1) * (QuotientGroup.mk' N) (1, h) =
      (QuotientGroup.mk' N) (1, h) * (QuotientGroup.mk' N) (g, 1)
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp
