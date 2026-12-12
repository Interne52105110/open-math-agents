import OMAStatements.S_mo_370003
import Mathlib

/-!
Multiply and invert normalized cocycles pointwise. For the extension, the cocycle
identity gives associativity, and the left inverse absorbs the extra factor.
-/

open OMA.S_mo_370003 in
theorem OMA.solution : type_of% @OMA.S_mo_370003.main := by
  intro G A _ _
  constructor
  · have ext : ∀ x y : NormCocycle G A, x.toFun = y.toFun → x = y := by
      rintro ⟨x, _, _, _⟩ ⟨y, _, _, _⟩ h
      cases h
      rfl
    let mul : NormCocycle G A → NormCocycle G A → NormCocycle G A := fun x y =>
      ⟨x.toFun * y.toFun, by
        intro g h k
        simp only [Pi.mul_apply]
        rw [mul_mul_mul_comm, x.cocycle, y.cocycle, mul_mul_mul_comm],
        by intro g; simp [x.one_left, y.one_left],
        by intro g; simp [x.one_right, y.one_right]⟩
    let inv : NormCocycle G A → NormCocycle G A := fun x =>
      ⟨x.toFun⁻¹, by
        intro g h k
        simp only [Pi.inv_apply, ← mul_inv, x.cocycle],
        by intro g; simp [x.one_left], by intro g; simp [x.one_right]⟩
    let one : NormCocycle G A := ⟨1, by intros; simp, fun _ => rfl, fun _ => rfl⟩
    refine ⟨{ mul := mul, inv := inv, one := one
              mul_assoc := fun x y z => ext _ _ (mul_assoc x.toFun y.toFun z.toFun)
              one_mul := fun x => ext _ _ (one_mul x.toFun)
              mul_one := fun x => ext _ _ (mul_one x.toFun)
              inv_mul_cancel := fun x => ext _ _ (inv_mul_cancel x.toFun)
              mul_comm := fun x y => ext _ _ (mul_comm x.toFun y.toFun) },
              fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro σ
    let m : A × G → A × G → A × G := fun x y =>
      (x.1 * y.1 * σ.toFun (x.2,y.2), x.2 * y.2)
    let i : A × G → A × G := fun x =>
      ((x.1 * σ.toFun (x.2⁻¹,x.2))⁻¹, x.2⁻¹)
    have assoc : ∀ x y z, m (m x y) z = m x (m y z) := by
      rintro ⟨a,g⟩ ⟨b,h⟩ ⟨c,k⟩
      apply Prod.ext
      · dsimp [m]
        rw [mul_assoc (a * b) (σ.toFun (g,h)) c, mul_comm (σ.toFun (g,h)) c]
        simp only [mul_assoc, σ.cocycle]
      · exact mul_assoc g h k
    have build (T : type_of% (A × G)) (op : T → T → T) (j : T → T) (e : T)
        (ha : ∀ x y z, op (op x y) z = op x (op y z))
        (hl : ∀ x, op e x = x) (hr : ∀ x, op x e = x)
        (hi : ∀ x, op (j x) x = e) :
        ∃ inst : Group T, @One.one T inst.toOne = e ∧ @Mul.mul T inst.toMul = op :=
      ⟨{ mul := op, inv := j, one := e, mul_assoc := ha, one_mul := hl,
         mul_one := hr, inv_mul_cancel := hi }, rfl, rfl⟩
    suffices h : ∃ inst : Group (A × G), @One.one _ inst.toOne = (1,1) ∧
        @Mul.mul _ inst.toMul = m by
      obtain ⟨inst, ho, hm⟩ := h
      exact ⟨inst, ho, fun a b g h => by rw [hm]⟩
    apply build _ m i (1,1) assoc
    · intro x; simp [m, σ.one_left]
    · intro x; simp [m, σ.one_right]
    · rintro ⟨a,g⟩; simp [m, i, mul_assoc]
