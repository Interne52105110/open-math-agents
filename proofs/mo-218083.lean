import OMAStatements.S_mo_218083
import Mathlib

/-!
Pullback is split by pushforward. The residual divisor vanishes on the section and is divisible by every tower power, hence vanishes coordinatewise.
-/

open OMA.S_mo_218083 in
theorem OMA.solution : type_of% @OMA.S_mo_218083.main := by
  intro X Y K A B _ _ l hl dx dy px py s push pull f sx sy kx ky hp hq _ hr hf
  have inv (D) : push (pull D) = D := by ext y; rw [hp,hq]
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro b hb
    obtain ⟨D,rfl⟩ := sy b
    rw [hf] at hb
    obtain ⟨r,h⟩ := (kx _).mp hb
    exact (ky _).mpr ⟨r,by rw [← inv D,h,← hr,inv]⟩
  have lift (a : A) (j : ℕ) (h : l^j • a = 0) : ∃ b, f b = a := by
    obtain ⟨D,rfl⟩ := sx a
    rw [← map_nsmul] at h
    obtain ⟨r,e⟩ := (kx _).mp h
    have eq : l^j • pull (push D) = l^j • D := by
      rw [← map_nsmul,← map_nsmul,e,← hr,inv]
    have ed : pull (push D) = D := by
      ext x
      have ex := DFunLike.congr_fun eq x
      simp only [Finsupp.smul_apply,nsmul_eq_mul] at ex
      exact mul_left_cancel₀ (by positivity) ex
    exact ⟨py (push D),by rw [hf,ed]⟩
  constructor
  · intro u v h
    exact Subtype.ext (funext fun j => inj (congrArg (fun t : Tower l A => t.val j) h))
  · intro u
    choose b hb using fun j => lift (u.val j) j (u.property.1 j)
    refine ⟨⟨b,?_,?_⟩,Subtype.ext (funext hb)⟩
    · intro j
      apply inj
      rw [map_nsmul,hb,u.property.1,map_zero]
    · intro j
      apply inj
      rw [map_nsmul,hb,hb,u.property.2]
