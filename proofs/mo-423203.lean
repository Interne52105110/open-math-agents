import OMAStatements.S_mo_423203
import Mathlib

/-!
Adjoin a dead summand to make the final arrow epic and truncate to its kernel.
The preceding differential still composes to zero by monicity of the kernel.
-/

open OMA.S_mo_423203 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_423203.main := by
  intro C D _ _ _ n G Lines direct last
  have weaken (P Q : C → Prop) (h : ∀ X, P X → Q X) {X : C} (p : Row C X) :
      valid P p → valid Q p := by
    induction p with
    | nil => exact id
    | snoc p d ih => exact fun v => ⟨ih v.1,h _ v.2.1,v.2.2⟩
  have aux (m i : ℕ) (e : i+m = n) (X : C) (p : Row C X)
      (hp : length p = m+1) (v : valid (G.V i) p) :
      ∃ K : C, G.V n K ∧ Nonempty (G.R p ≅ G.R (single K)) := by
    induction m generalizing i X with
    | zero =>
      cases p with
      | nil => simp [length] at hp
      | @snoc A _ p d =>
        cases p with
        | nil =>
          have z : d = 0 := (isZero_zero C).eq_of_src _ _
          subst d
          have en : i = n := by omega
          subst i
          exact ⟨X,v.2.1,⟨Iso.refl _⟩⟩
        | snoc => simp [length] at hp
    | succ m ih =>
      cases p with
      | nil => simp [length] at hp
      | @snoc A _ p b =>
        cases p with
        | nil => simp [length] at hp
        | @snoc L _ p d =>
          simp only [length, Nat.add_right_cancel_iff] at hp
          obtain ⟨T,vt,dt,u,hu⟩ := G.coordinates i (by omega) X v.2.1
          let a : L ⟶ A ⊞ T := d ≫ biprod.inl
          let f : A ⊞ T ⟶ X := biprod.desc b u
          have ep : Epi f := by
            have ef : Epi (biprod.inr ≫ f) := by simpa [f] using hu
            exact epi_of_epi (biprod.inr : T ⟶ A ⊞ T) f
          have db : d ≫ b = 0 := v.2.2
          have af : a ≫ f = 0 := by simp [a,f,db]
          let k := kernel.lift f a af
          have eq : k ≫ kernel.ι f = a := kernel.lift_ι _ _ _
          have fit : fits p a ∧ fits p k := by
            cases p with
            | nil => exact ⟨trivial,trivial⟩
            | snoc q g =>
              have gd : g ≫ d = 0 := v.1.2.2
              have ga : g ≫ a = 0 := by rw [show a = d ≫ biprod.inl from rfl,← Category.assoc,gd,zero_comp]
              refine ⟨ga,?_⟩
              change g ≫ k = 0
              rw [← cancel_mono (kernel.ι f),Category.assoc,eq,ga,zero_comp]
          have vp := weaken _ _ (G.next i) p v.1.1
          have vk := G.ker (i+1) _ _ f (G.sum _ _ _ (G.next i _ v.1.2.1) vt)
            (G.next i _ v.2.1) ep
          obtain ⟨K,hK,⟨iso⟩⟩ := ih (i+1) (by omega) _ (p.snoc k)
            (by simp [length,hp]) ⟨vp,vk,fit.2⟩
          obtain ⟨add⟩ := G.add p d b u dt (weaken _ _ (fun _ _ => trivial) _ v)
          obtain ⟨cut⟩ := G.truncate p a f k ep
            ⟨⟨weaken _ _ (fun _ _ => trivial) p vp,trivial,fit.1⟩,trivial,af⟩ eq
          exact ⟨K,hK,⟨add ≪≫ cut ≪≫ iso⟩⟩
  intro X p hp v
  obtain ⟨K,hK,⟨iso⟩⟩ := aux n 0 (by omega) X p hp v
  obtain ⟨l,⟨j⟩⟩ := last K hK
  exact ⟨K,l,hK,⟨iso⟩,⟨iso ≪≫ j⟩⟩
