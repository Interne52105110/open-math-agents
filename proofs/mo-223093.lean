import OMAStatements.S_mo_223093
import Mathlib

/-!
Solve each finite recursion backwards and use the given compactness principle. Transport compatible families through the resulting bijection.
-/

open OMA.S_mo_223093 in
theorem OMA.solution : type_of% @OMA.S_mo_223093.main := by
  intro A B P H a b f g zero δ set π gf fg comm solve compact surj hi
  have inj := hi (by
    intro z
    apply compact (fun n x y => δ n x y = z n)
    intro k
    have aux (m : ℕ) (u : ∀ j, P j) : ∃ x : ∀ j, P j,
        (∀ n < m, δ n (x n) (x (n+1)) = z n) ∧ ∀ n ≥ m, x n = u n := by
      induction m generalizing u with
      | zero => exact ⟨u,by simp,fun _ _ => rfl⟩
      | succ m ih =>
        obtain ⟨x,hx,he⟩ := ih (Function.update u m (set m (z m) (u (m+1))))
        refine ⟨x,?_,?_⟩
        · intro n hn
          by_cases h : n = m
          · subst n
            rw [he m le_rfl,he (m+1) (by omega),Function.update_self,
              Function.update_of_ne (by omega : m+1 ≠ m),solve]
          · exact hx n (by omega)
        · intro n hn
          rw [he n (by omega),Function.update_of_ne (by omega : n ≠ m)]
    obtain ⟨x,hx,_⟩ := aux k zero
    exact ⟨x,hx⟩)
  let F (x : Limit A a) : Limit B b :=
    ⟨fun n => f n (x.val n),fun n => by rw [← comm,x.property]⟩
  choose s hs using surj
  refine ⟨fun x => s (F x),?_,?_,?_⟩
  · intro x n
    rw [hs]
  · intro x y he
    have h : F x = F y := (hs _).symm.trans ((congrArg π he).trans (hs _))
    apply Subtype.ext
    funext n
    exact (Function.LeftInverse.injective (gf n)) (congrArg (fun t : Limit B b => t.val n) h)
  · intro y
    let x : Limit A a := ⟨fun n => g n ((π y).val n), fun n => by
      apply Function.LeftInverse.injective (gf n)
      rw [comm,fg,fg,(π y).property]⟩
    refine ⟨x,inj _ _ ?_⟩
    rw [hs]
    exact Subtype.ext (funext fun n => fg n _)
