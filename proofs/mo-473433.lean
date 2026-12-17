import OMAStatements.S_mo_473433
import Mathlib

/-!
In a free module the kernel of doubling equals its image.
This passes down a finite resolution, but fails on the kernel of doubling itself.
-/

open OMA.S_mo_473433 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473433.main) := by
  classical
  intro hall
  have free : ∀ (I : Type _) (x : I →₀ ZMod 4), (2 : ZMod 4) • x = 0 →
      ∃ y, (2 : ZMod 4) • y = x := by
    intro I x hx
    refine ⟨x.mapRange (fun a => if a = 0 then 0 else 1) (by simp), ?_⟩
    ext i
    have hi := DFunLike.congr_fun hx i
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hi
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact (by decide : ∀ a : ZMod 4, 2 * a = 0 →
      2 * (if a = 0 then 0 else 1) = a) _ hi
  have prop : ∀ n (M : ModuleCat (ZMod 4)), HasFreeResolution n M →
      ∀ x : M, (2 : ZMod 4) • x = 0 → ∃ y : M, (2 : ZMod 4) • y = x := by
    intro n
    induction n with
    | zero =>
      rintro M ⟨I, ⟨e⟩⟩ x hx
      obtain ⟨y, hy⟩ := free I (e.symm x) (by rw [← map_smul, hx, map_zero])
      exact ⟨e y, by rw [← map_smul, hy, e.apply_symm_apply]⟩
    | succ n ih =>
      rintro M ⟨I, d, hd, hr⟩ x hx
      obtain ⟨z, rfl⟩ := hd x
      let k : d.ker := ⟨(2 : ZMod 4) • z, by rw [LinearMap.mem_ker, map_smul, hx]⟩
      obtain ⟨w, hw⟩ := ih _ hr k (by
        apply Subtype.ext
        change (2 : ZMod 4) • (2 : ZMod 4) • z = 0
        rw [smul_smul, show (2 : ZMod 4) * 2 = 0 by decide, zero_smul])
      change (2 : ZMod 4) • (w : d.ker) = k at hw
      have he : (2 : ZMod 4) • w.val = (2 : ZMod 4) • z := congrArg Subtype.val hw
      obtain ⟨y, hy⟩ := free I (z - w.val) (by rw [smul_sub, he, sub_self])
      exact ⟨d y, by rw [← map_smul, hy, map_sub, LinearMap.mem_ker.mp w.property, sub_zero]⟩
  let N := LinearMap.ker ((2 : ZMod 4) • (LinearMap.id : (PUnit → ZMod 4) →ₗ[ZMod 4] _))
  let x : N := ⟨fun _ => 2, by
    apply LinearMap.mem_ker.mpr
    funext i
    exact (by decide : (2 : ZMod 4) * 2 = 0)⟩
  have hz : ∀ z : N, (2 : ZMod 4) • z = 0 :=
    fun z => Subtype.ext (LinearMap.mem_ker.mp z.property)
  obtain ⟨n, hn⟩ := hall (ModuleCat.of (ZMod 4) N) (inferInstanceAs (Finite N))
  obtain ⟨y, hy⟩ := prop n _ hn x (hz x)
  have he : x = 0 := hy.symm.trans (hz y)
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg (fun z : N => z.val PUnit.unit) he)