import OMAStatements.S_mo_509933
import Mathlib

/-!
Right multiplication by e gives the constant function scaled by the sum.
Left multiplication then averages the group action. Reindexing this average
shows that its values are invariant.
-/

open OMA.S_mo_509933 in
theorem OMA.solution : type_of% @OMA.S_mo_509933.main := by
  intro k G A _ _ _ _ _ _ _ _ c hc e Corner Inv Φ Ψ
  have total (a : A) : Ψ (Φ a) = a := by
    change (∑ _ : G, c • a) = a
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, mul_comm, hc, one_smul]
  have right (x : G → A) : skewMul x e = Φ (Ψ x) := by
    funext j
    simp [skewMul, e, reynoldsElem, Φ, Ψ,
      show ∀ g : G, g • (c • (1 : A)) = c • (1 : A) from fun g => by rw [smul_comm g c, smul_one],
      Finset.smul_sum]
  have prod (a b : A) (hb : b ∈ Inv) : skewMul (Φ a) (Φ b) = Φ (a*b) := by
    funext j
    change (∑ g : G, (c • a) * (g • (c • b))) = c • (a * b)
    calc
      _ = Ψ (Φ (c • (a*b))) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [smul_comm g c, hb g, mul_smul_comm, smul_mul_assoc]
      _ = _ := total _
  have idem : skewMul e e = e := (right e).trans (congrArg Φ (total 1))
  refine ⟨idem, ?_, ?_, ?_, fun a _ => total a, fun x hx => (right x).symm.trans hx.2,
    ?_, rfl, ?_, ?_, fun a _ b hb => prod a b hb⟩
  · intro a ha
    constructor
    · rw [right]
      have h : Ψ (skewEmbed a : G → A) = a := by simp [Ψ, skewEmbed]
      rw [h]
    · funext j
      rw [skewMul, Finset.sum_eq_single j]
      · simp [skewEmbed, e, reynoldsElem, ha j, Φ]
      · intro g _ h
        simp [skewEmbed, inv_mul_eq_one, h]
      · simp
  · intro a ha
    exact ⟨(prod 1 a ha).trans (by rw [one_mul]), (right _).trans (congrArg Φ (total a))⟩
  · intro x hx j
    have h : Φ (Ψ x) = x := (right x).symm.trans hx.2
    have hleft : skewMul e (Φ (Ψ x)) = Φ (Ψ x) := by rw [h]; exact hx.1
    have avg : (∑ g : G, c • (g • (c • Ψ x))) = c • Ψ x := by
      have hh := congrFun hleft 1
      simpa [skewMul, e, reynoldsElem, Φ, smul_mul_assoc] using hh
    have hj : j • (c • Ψ x) = c • Ψ x := by
      conv_lhs => rw [← avg]
      rw [Finset.smul_sum]
      refine Eq.trans ?_ avg
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft j) (fun g => c • (g • (c • Ψ x))))
      exact Finset.sum_congr rfl fun g _ => by rw [smul_comm j c, smul_smul]; rfl
    calc
      _ = j • Ψ (Φ (Ψ x)) := by rw [total]
      _ = Ψ (Φ (Ψ x)) := by unfold Ψ Φ; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => hj
      _ = _ := total _
  · funext g
    exact smul_zero c
  · intro a b
    funext g
    exact smul_add c a b
  · intro r a
    funext g
    exact smul_comm c r a
