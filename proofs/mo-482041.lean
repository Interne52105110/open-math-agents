import OMAStatements.S_mo_482041
import Mathlib

/-!
The trace is countable (a quotient of a countable sigma type of finite function spaces).
The number of fixed points is invariant under cyclic swaps (fixed points of g ∘ f and f ∘ g
correspond via f and g), and the identity of D n has n + 1 fixed points, so the trace is
infinite. A countable infinite type is equivalent to ℕ.
-/

open OMA.S_mo_482041 in
theorem OMA.solution : type_of% @OMA.S_mo_482041.main := by
  have hc : ∀ n, Countable (Hom n n) := fun n => by unfold Hom; infer_instance
  have hE : Countable Endos := inferInstance
  have hT : Countable Trace := inferInstance
  have key : ∀ {a b : ℕ} (f : Hom a b) (g : Hom b a),
      Nat.card {x : D a // (comp g f).val x = x} = Nat.card {y : D b // (comp f g).val y = y} :=
    fun f g => Nat.card_congr
      { toFun := fun x => ⟨f.val x.1, congrArg f.val x.2⟩
        invFun := fun y => ⟨g.val y.1, congrArg g.val y.2⟩
        left_inv := fun x => Subtype.ext x.2
        right_inv := fun y => Subtype.ext y.2 }
  obtain ⟨L, hL⟩ : ∃ L : Trace → ℕ, ∀ e : Endos,
      L (Quot.mk _ e) = Nat.card {x : D e.1 // e.2.val x = x} :=
    ⟨Quot.lift (fun e : Endos => Nat.card {x : D e.1 // e.2.val x = x})
      (fun _ _ h => by
        cases h with
        | swap f g => exact key f g), fun _ => rfl⟩
  have hid : ∀ n : ℕ, L (Quot.mk Cyclic ⟨n, ⟨id, fun _ _ h => h⟩⟩) = n + 1 := fun n => by
    rw [hL]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_fin _))
  have hinj : Function.Injective
      (fun n : ℕ => (Quot.mk Cyclic ⟨n, ⟨id, fun _ _ h => h⟩⟩ : Trace)) :=
    fun m n h => Nat.succ_injective ((hid m).symm.trans ((congrArg L h).trans (hid n)))
  have hI : Infinite Trace := Infinite.of_injective _ hinj
  exact nonempty_equiv_of_countable
