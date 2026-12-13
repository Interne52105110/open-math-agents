import OMAStatements.S_mo_489485
import Mathlib

/-!
Use orbit-stabilizer and the subgroup index tower to count both families.
Conjugation permutes the terms of the character pairing. Orthogonality
then recovers each multiplicity, and the orbit counts the summands.
-/

open OMA.S_mo_489485 MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_489485.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G Ω _ _ _ _ _ o
    have : Nonempty Ω := ⟨o⟩
    refine ⟨fun x => ?_, by rw [index_stabilizer_of_transitive, Nat.card_eq_fintype_card], ?_⟩
    · apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Ω))
      have h (y : Ω) := (stabilizer G y).card_mul_index
      simp only [index_stabilizer_of_transitive] at h
      exact (h x).trans (h o).symm
    · intro m d hm hd
      have const (f : Ω → ℕ) (hf : ∀ (g : G) x, f (g • x) = f x) (x : Ω) : f x = f o := by
        obtain ⟨g, rfl⟩ := exists_smul_eq G o x
        exact hf g o
      refine ⟨const m hm, const d hd, ?_⟩
      simp only [const m hm, const d hd, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        index_stabilizer_of_transitive, Nat.card_eq_fintype_card]
      exact mul_comm _ _
  · intro G Ω _ _ _ _ _ I h o
    have : Nonempty Ω := ⟨o⟩
    have hc (x : Ω) : Nat.card (I x) = Nat.card (I o) := by
      obtain ⟨g, rfl⟩ := exists_smul_eq G o x
      symm
      exact Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g).toEquiv (h.2 g o))
    have ht (x : Ω) : Nat.card (I x) * (I x).relIndex (stabilizer G x) *
        Fintype.card Ω = Fintype.card G := by
      rw [mul_assoc, ← Nat.card_eq_fintype_card, ← index_stabilizer_of_transitive G x,
        Subgroup.relIndex_mul_index (h.1 x), Subgroup.card_mul_index, Nat.card_eq_fintype_card]
    refine ⟨hc, fun x => ?_, ht o⟩
    have he := (ht x).trans (ht o).symm
    rw [hc x] at he
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (Nat.eq_of_mul_eq_mul_right Fintype.card_pos he)
  · intro G K _ _ _ N _ _
    have hi (g : G) (α β : N → K) :
        charInner N (conjFn N g α) (conjFn N g β) = charInner N α β := by
      let e : N ≃ N := {
        toFun := fun x => ⟨g⁻¹ * x.val * g, Subgroup.Normal.conj_mem' ‹N.Normal› _ x.property g⟩
        invFun := fun x => ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› _ x.property g⟩
        left_inv := fun x => Subtype.ext (by simp [mul_assoc])
        right_inv := fun x => Subtype.ext (by simp [mul_assoc]) }
      unfold charInner
      congr 1
      refine Fintype.sum_equiv e _ _ fun n => ?_
      change α (e n) * β (e n⁻¹) = α (e n) * β (e n)⁻¹
      rw [show e n⁻¹ = (e n)⁻¹ from Subtype.ext (by simp [e, mul_assoc])]
    have hone (g : G) (α : N → K) : conjFn N g α 1 = α 1 := by
      unfold conjFn
      apply congrArg α
      apply Subtype.ext
      simp
    refine ⟨hi, hone, ?_⟩
    intro _ χ θ O m hχ hθ hO hort hdec
    let a : N → K := fun n => χ n.val
    let r := charInner N a θ
    have ha (g : G) : conjFn N g a = a := funext fun n => hχ g n.val
    have hin : N ≤ inertiaSubgroup N θ := by
      intro n hn
      exact funext fun x => hθ ⟨n, hn⟩ x
    have inner (b : N → K) : charInner N a b = ∑ t ∈ O, m t * charInner N t b := by
      unfold charInner a
      simp_rw [hdec, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    have hm (t : N → K) (ht : t ∈ O) : m t = r := by
      have ht' : charInner N a t = m t := by
        rw [inner]
        exact (Finset.sum_congr rfl fun u hu => congrArg (m u * ·) (hort u hu t ht)).trans
          (by simp [ht])
      rw [← ht']
      obtain ⟨g, rfl⟩ := (hO t).mp ht
      have he := hi g a θ
      rw [ha] at he
      exact he
    have hc : O.card = (inertiaSubgroup N θ).index := by
      let _ : MulAction G (N → K) := {
        smul := conjFn N
        one_smul := by
          intro f
          change conjFn N 1 f = f
          funext n
          simp [conjFn]
        mul_smul := by
          intro g h f
          change conjFn N (g*h) f = conjFn N g (conjFn N h f)
          funext n
          simp [conjFn, mul_assoc] }
      change O.card = (stabilizer G θ).index
      have he : orbit G θ = (O : Set (N → K)) := by
        ext t
        change (∃ g : G, conjFn N g θ = t) ↔ t ∈ O
        rw [hO]
        exact exists_congr fun _ => eq_comm
      rw [index_stabilizer, he, Set.ncard_coe_finset]
    refine ⟨hin, hm, hc, ?_, ?_, by rw [hc, Subgroup.relIndex_mul_index hin]⟩
    · change χ (1 : N).val = r * θ 1 * _
      rw [hdec, ← hc]
      calc
        _ = ∑ _t ∈ O, r * θ 1 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hm t ht]
          obtain ⟨g, rfl⟩ := (hO t).mp ht
          rw [hone]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · change charInner N a a = _ * r ^ 2
      rw [inner, ← hc]
      calc
        _ = ∑ _t ∈ O, r ^ 2 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hm t ht, sq]
          obtain ⟨g, rfl⟩ := (hO t).mp ht
          have he := hi g θ a
          rw [ha] at he
          rw [he]
          have symm : charInner N θ a = charInner N a θ := by
            unfold charInner
            congr 1
            exact Fintype.sum_equiv (Equiv.inv N) _ _ fun n => by simp [mul_comm]
          rw [symm]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
