import OMAStatements.S_mo_299260
import Mathlib

/-!
Key fact: `twist x f = twist y f` iff `y⁻¹ * x` centralizes the range of `f`.
Part 1 is the case `y = 1`. For part 2, `twist g (twist a f) = twist (g * a) f`, so the condition
says `b⁻¹ * (g * a)` lies in the centralizer `C`, i.e. `b = g * a * c` with `c ∈ C`.
-/

open OMA.S_mo_299260 in
theorem OMA.solution : type_of% @OMA.S_mo_299260.main := by
  intro H L _ _ _ G f
  have hkey : ∀ x y : L, twist x f = twist y f ↔ y⁻¹ * x ∈ Subgroup.centralizer (Set.range f) := by
    intro x y
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hxy z hz
      obtain ⟨h, rfl⟩ := hz
      have e : x * f h * x⁻¹ = y * f h * y⁻¹ := DFunLike.congr_fun hxy h
      calc f h * (y⁻¹ * x) = y⁻¹ * (y * f h * y⁻¹) * x := by group
        _ = y⁻¹ * (x * f h * x⁻¹) * x := by rw [e]
        _ = y⁻¹ * x * f h := by group
    · intro hc
      refine MonoidHom.ext fun h => ?_
      have e := hc (f h) ⟨h, rfl⟩
      show x * f h * x⁻¹ = y * f h * y⁻¹
      calc x * f h * x⁻¹ = y * ((y⁻¹ * x) * f h) * x⁻¹ := by group
        _ = y * (f h * (y⁻¹ * x)) * x⁻¹ := by rw [e]
        _ = y * f h * y⁻¹ := by group
  have h1 : twist (1 : L) f = f :=
    MonoidHom.ext fun h => by
      show 1 * f h * 1⁻¹ = f h
      group
  have hcomp : ∀ x y : L, twist x (twist y f) = twist (x * y) f := fun x y =>
    MonoidHom.ext fun h => by
      show x * (y * f h * y⁻¹) * x⁻¹ = x * y * f h * (x * y)⁻¹
      group
  refine ⟨Set.ext fun g => ?_, ?_⟩
  · show twist (g : L) f = f ↔ (g : L) ∈ Subgroup.centralizer (Set.range f)
    constructor
    · intro hg
      have := (hkey g 1).1 (hg.trans h1.symm)
      rwa [inv_one, one_mul] at this
    · intro hg
      exact ((hkey g 1).2 (by rwa [inv_one, one_mul])).trans h1
  · intro a b _ _
    constructor
    · rintro ⟨g, hg⟩
      rw [hcomp] at hg
      have hc := (hkey _ _).1 hg
      refine ⟨g, ⟨_, inv_mem hc⟩, ?_⟩
      show b = g * a * (b⁻¹ * (g * a))⁻¹
      group
    · rintro ⟨g, c, hb⟩
      refine ⟨g, ?_⟩
      rw [hcomp, hkey, hb]
      have e : ((g : L) * a * c)⁻¹ * (g * a) = (c : L)⁻¹ := by group
      rw [e]
      exact inv_mem c.2
