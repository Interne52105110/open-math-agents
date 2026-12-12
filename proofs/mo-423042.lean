import OMAStatements.S_mo_423042
import Mathlib

/-!
Conjugation permutes the summands of each Jucys-Murphy element when
the final index is fixed and the earlier indices are preserved.
The adjacent swap exchanges the final indices and leaves one extra term.
-/

open OMA.S_mo_423042 Equiv MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_423042.main := by
  intro R _ m a b X Y s
  let D := Fin (m+2)
  let E := fun σ : Perm D => MonoidAlgebra.single σ (1 : R)
  let T := fun x y : D => E (swap x y)
  let f := fun i : Fin m => i.castSucc.castSucc
  let g := fun i : Fin (m+1) => i.castSucc
  have move (σ : Perm D) (x y : D) : E σ * T x y = T (σ x) (σ y) * E σ := by
    unfold T E
    rw [single_mul_single,single_mul_single]
    congr 1
    ext t
    simp only [Perm.mul_apply, swap_apply_def, σ.injective.eq_iff]
    split_ifs <;> rfl
  have commute {n : ℕ} (j : Fin n → D) (hj : Function.Injective j)
      (y : D) (σ : Perm D) (hy : σ y = y)
      (hs : ∀ i, ∃ k, σ (j i) = j k) :
      E σ * (∑ i, T (j i) y) = (∑ i, T (j i) y) * E σ := by
    choose p hp using hs
    have inj : Function.Injective p := by
      intro i k h
      exact hj (σ.injective ((hp i).trans ((congrArg j h).trans (hp k).symm)))
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩)
      _ _ (fun i => by rw [move,hy,hp]; rfl)
  have cy (σ : Perm D) (h : σ b = b) : E σ * Y = Y * E σ := by
    apply commute g (Fin.castSucc_injective _) b σ h
    intro i
    have ne : σ (g i) ≠ b := fun e => Fin.castSucc_ne_last i (σ.injective (e.trans h.symm))
    refine ⟨⟨(σ (g i)).val, ?_⟩,rfl⟩
    have hne : (σ (g i)).val ≠ m+1 := fun e => ne (Fin.ext e)
    have hlt : (σ (g i)).val < m+2 := (σ (g i)).isLt
    omega
  have ss : s * s = 1 := by
    unfold s jmS
    rw [single_mul_single,one_mul,Equiv.swap_mul_self]
    rfl
  refine ⟨?_,ss,?_,?_⟩
  · intro σ ha hb e
    refine ⟨?_,cy σ hb,?_⟩
    · apply commute f ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _)) a σ ha
      intro i
      have na : σ (f i) ≠ a := fun h => Fin.castSucc_ne_last i
        (Fin.castSucc_injective _ (σ.injective (h.trans ha.symm)))
      have nb : σ (f i) ≠ b := fun h => Fin.castSucc_ne_last i.castSucc
        (σ.injective (h.trans hb.symm))
      refine ⟨⟨(σ (f i)).val, ?_⟩,rfl⟩
      have hna : (σ (f i)).val ≠ m := fun e => na (Fin.ext e)
      have hnb : (σ (f i)).val ≠ m+1 := fun e => nb (Fin.ext e)
      have hlt : (σ (f i)).val < m+2 := (σ (f i)).isLt
      omega
    · change E σ * T a b = T a b * E σ
      rw [move,ha,hb]
  · have hy : Y = (∑ i, T (f i) b) + s := Fin.sum_univ_castSucc (fun i => T (g i) b)
    rw [hy,mul_add,ss]
    suffices h : s * (∑ i, T (f i) b) = X * s by rw [h,add_sub_cancel_left]
    change E (swap a b) * (∑ i, T (f i) b) = (∑ i, T (f i) a) * E (swap a b)
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [move,swap_apply_right,swap_apply_of_ne_of_ne
      (show f i ≠ a from fun h => Fin.castSucc_ne_last i (Fin.castSucc_injective _ h))
      (Fin.castSucc_ne_last i.castSucc)]
  · change (∑ i, T (f i) a) * Y = Y * (∑ i, T (f i) a)
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact cy (swap (f i) a) (swap_apply_of_ne_of_ne
      (Fin.castSucc_ne_last i.castSucc).symm (Fin.castSucc_ne_last (Fin.last m)).symm)
