import OMAStatements.S_mo_326826
import Mathlib

/-!
Tensor an odd degree input with a vector of ones in another odd degree.
Injectivity recovers the original map. The twists cancel in pairs.
-/

open OMA.S_mo_326826 in
theorem OMA.solution : type_of% @OMA.S_mo_326826.main := by
  have inv (n i : ℕ) (b : Bool) (x : Fin n → ℚ) :
      signTwist b i (signTwist b i x) = x := by
    unfold signTwist
    split <;> simp
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro O Hom e P F d H G K hH hG inj natH natG even odd M N f i x
    obtain ⟨T, m, hm⟩ := odd
    have ev (j : ℕ) (hj : j % 2 = 0) {A B : O} (g : Hom A B) :
        ∀ y, G g j y = H g j y := by
      obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
      exact even g k
    by_cases hi : i % 2 = 0
    · exact ev i hi f x
    let y : Fin (d T (2 * m + 1)) → ℚ := fun _ => 1
    have h := ev (i + (2 * m + 1)) (by omega) (F f (e T))
      (K N T i (2 * m + 1) (pureTensor x y))
    rw [natG, natH, hG, hH] at h
    funext j
    simpa [pureTensor, y] using congrFun (congrFun (inj _ _ _ _ _ _ h) j) ⟨0, hm⟩
  · intro b
    refine ⟨by simp [signTwist], ?_⟩
    intro p q x y
    funext i
    by_cases h : 3 ≤ p + q
    · have hz : torusDim (p + q) = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, p + q = k + 3 := ⟨p + q - 3, by omega⟩
        rw [hk, torusDim]
      exact False.elim (by have := i.isLt; omega)
    have hp : p ≤ 2 := by omega
    have hq : q ≤ 2 := by omega
    interval_cases p <;> interval_cases q <;> cases b <;>
      norm_num [torusCup, signTwist]
  · intro O Hom e comp d H ε he hc
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro M i x
      rw [he, inv]
    · intro M N P g f i x
      rw [hc, inv]
    · intro M N f k x
      simp [signTwist]
  · intro h
    have hh := congrFun h ⟨0, by decide⟩
    norm_num [signTwist, e1Torus] at hh
