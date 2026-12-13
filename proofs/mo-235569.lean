import OMAStatements.S_mo_235569
import Mathlib

/-!
A left-linear equivalence is right multiplication by its value at one. Balance also reduces the universal factorization to evaluation at one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235569.main := by
  intro A _ α β
  have aux : ∀ s t : A ≃+* A,
      (∃ f : A ≃+ A, (∀ a x, f (a * x) = a * f x) ∧
        ∀ x b, f (x * s b) = f x * t b) ↔
      ∃ u : Aˣ, ∀ b, t b = (↑u⁻¹ : A) * s b * (u : A) := by
    intro s t
    constructor
    · rintro ⟨f,hl,hr⟩
      have hf (x : A) : f x = x * f 1 := by simpa using hl x 1
      obtain ⟨v,hv⟩ := f.surjective 1
      have h1 : v * f 1 = 1 := (hf v).symm.trans hv
      have h2 : f 1 * v = 1 := f.injective (by rw [hl,hv,mul_one])
      refine ⟨⟨f 1,v,h2,h1⟩, fun b => ?_⟩
      change t b = v * s b * f 1
      have hb := hr 1 b
      rw [one_mul, hf (s b)] at hb
      rw [mul_assoc, hb, ← mul_assoc, h1, one_mul]
    · rintro ⟨u,hu⟩
      refine ⟨{ toFun := fun x => x * (u : A)
                invFun := fun x => x * (↑u⁻¹ : A)
                left_inv := fun x => by simp [mul_assoc]
                right_inv := fun x => by simp [mul_assoc]
                map_add' := fun x y => add_mul x y _ }, fun a x => mul_assoc _ _ _, ?_⟩
      intro x b
      change x * s b * (u : A) = x * (u : A) * t b
      rw [hu]
      simp [mul_assoc]
  refine ⟨aux α β, aux (RingEquiv.refl A) α, ?_⟩
  dsimp only
  refine ⟨fun x c y => by rw [map_mul, mul_assoc], fun a x y => mul_assoc _ _ _,
    fun x y b => by rw [map_mul, mul_assoc], ?_⟩
  intro M _ B h
  refine ⟨{ toFun := fun x => B x 1
            map_zero' := by simp
            map_add' := fun x y => by simp }, ?_, ?_⟩
  · intro x y
    simpa using h x y 1
  · intro g hg
    apply AddMonoidHom.ext
    intro x
    change g x = B x 1
    simpa using hg x 1
