import OMAStatements.S_mo_361197
import Mathlib

/-!
The reduced cost of a matching differs from its cost by the constant `∑ p + ∑ q`, because a
matching visits every right vertex once. Reduced costs of allowed matchings are nonnegative and
`M₀` has reduced cost zero, so an allowed matching is optimal exactly when its reduced cost is
zero, i.e. when every one of its (nonnegative) terms vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_361197.main := by
  intro L R _ _ E w p q
  have key : ∀ M : L ≃ R, OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M =
      OMA.S_mo_361197.cost w M - (∑ l, p l) - (∑ r, q r) := by
    intro M
    unfold OMA.S_mo_361197.cost OMA.S_mo_361197.reduced
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp M q]
  refine ⟨key, ?_⟩
  rintro hnn ⟨M₀, hM₀, hzero⟩ M hM
  have hred0 : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M₀ = 0 :=
    Finset.sum_eq_zero fun l _ => hzero l
  have hnonneg : ∀ N : L ≃ R, OMA.S_mo_361197.allowed E N →
      0 ≤ OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) N :=
    fun N hN => Finset.sum_nonneg fun l _ => hnn l (N l) (hN l)
  have h3 := key M₀
  constructor
  · intro hopt l
    have h1 := hopt M₀ hM₀
    have h2 := key M
    have h4 : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M = 0 :=
      le_antisymm (by linarith) (hnonneg M hM)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn l (M l) (hM l))).mp h4
    exact h5 l (Finset.mem_univ l)
  · intro hz N hN
    have h4 : OMA.S_mo_361197.cost (OMA.S_mo_361197.reduced w p q) M = 0 :=
      Finset.sum_eq_zero fun l _ => hz l
    have h2 := key M
    have h6 := key N
    have h5 := hnonneg N hN
    linarith
