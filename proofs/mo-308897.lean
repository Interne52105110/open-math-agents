import OMAStatements.S_mo_308897
import Mathlib

/-!
The transposition detects both equality of the first coordinates and symmetry of the third.
Characters are determined by its image. Doubling recovers each adjoint component.
-/

open OMA.S_mo_308897 in
theorem OMA.solution : type_of% @OMA.S_mo_308897.main := by
  have cases₂ : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  have invs (P E : Type) [AddCommGroup P] [Ring E] [StarRing E] :
      Function.Injective (picPullback P E) ∧
      Set.range (picPullback P E) = (s2Invariants P E : Set (P × P × E)) := by
    constructor
    · intro a b h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun x : P × P × E => x.2.2) h
      exact Prod.ext h₁ (Subtype.ext h₂)
    · ext x
      constructor
      · rintro ⟨⟨a,b⟩, rfl⟩ σ
        change s2Act σ (a,a,b.val) = (a,a,b.val)
        have hb : star b.val = b.val := b.property
        simp [s2Act, hb]
      · intro h
        have hx := (show ∀ σ, s2Act σ x = x from h) (Equiv.swap 0 1)
        change (x.2.1, x.1, star x.2.2) = x at hx
        have h₁ := congrArg (fun y : P × P × E => y.2.1) hx
        have h₂ := congrArg (fun y : P × P × E => y.2.2) hx
        refine ⟨(x.1, ⟨x.2.2, h₂⟩), ?_⟩
        exact Prod.ext rfl (Prod.ext h₁ rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P E _ _ _
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · intro σ τ x
      rcases cases₂ σ with rfl | rfl <;> rcases cases₂ τ with rfl | rfl <;>
        simp [s2Act]
    · intro σ x y
      simp only [s2Act]
      split
      · rfl
      · simp
    · let f := (picPullback P E).codRestrict (s2Invariants P E)
        (fun x => show picPullback P E x ∈ (s2Invariants P E : Set _) by
          rw [← (invs P E).2]
          exact ⟨x,rfl⟩)
      refine ⟨(AddEquiv.ofBijective f ⟨fun _ _ h => (invs P E).1 (congrArg Subtype.val h), ?_⟩).symm⟩
      intro y
      obtain ⟨x,hx⟩ := (show y.val ∈ Set.range (picPullback P E) by
        rw [(invs P E).2]
        exact y.property)
      exact ⟨x, Subtype.ext hx⟩
  · intro P E _ _ _
    refine ⟨(invs P E).1, (invs P E).2, ?_, ?_⟩
    · intro y
      exact Prod.ext rfl (Subtype.ext (congrArg (y.2.val + ·)
        (show star y.2.val = y.2.val from y.2.property)))
    · intro x
      exact Prod.ext rfl (Prod.ext (add_comm x.1 x.2.1) rfl)
  · intro k _ hk
    have mk (e : kˣ) (he : e * e = 1) :
        ∃! χ : Equiv.Perm (Fin 2) →* kˣ, χ (Equiv.swap 0 1) * e = 1 := by
      let f : Equiv.Perm (Fin 2) →* kˣ :=
        { toFun := fun σ => if σ 0 = 0 then 1 else e
          map_one' := rfl
          map_mul' := by
            intro σ τ
            rcases cases₂ σ with rfl | rfl <;> rcases cases₂ τ with rfl | rfl <;>
              simp [he] }
      refine ⟨f, he, ?_⟩
      intro g hg
      ext σ
      rcases cases₂ σ with rfl | rfl
      · rw [map_one, map_one]
      · exact congrArg Units.val (show g (Equiv.swap 0 1) = f (Equiv.swap 0 1) from
          mul_right_cancel (hg.trans he.symm))
    refine ⟨?_, mk⟩
    obtain ⟨f,hf,_⟩ := mk (-1) (by simp)
    refine ⟨f,1,fun h => hk ?_⟩
    rw [h] at hf
    have hn : (-1 : k) = 1 := by simpa using congrArg Units.val hf
    linear_combination -hn
  · intro E _ _ _ a
    have cancel (x y : E) (h : x + x = y + y) : x = y :=
      (isUnit_of_invertible (2 : E)).mul_right_cancel (by simpa only [mul_two] using h)
    let b := ⅟(2 : E) * (a + star a)
    have hb : b + b = a + star a := by
      rw [← two_mul, show b = _ from rfl, ← mul_assoc, mul_invOf_self, one_mul]
    have hs : star b = b := cancel _ _ (by rw [← star_add, hb, star_add, star_star, add_comm])
    refine ⟨(⟨b,hs⟩,⟨a-b,?_⟩), show b + (a-b) = a by abel, ?_⟩
    · change star (a-b) = -(a-b)
      rw [star_sub, hs]
      linear_combination (norm := abel) -hb
    · rintro ⟨x,y⟩ h
      change x.val + y.val = a at h
      have hx : star x.val = x.val := x.property
      have hy : star y.val = -y.val := y.property
      have he : x.val = b := cancel _ _ (by rw [hb, ← h, star_add, hx, hy]; abel)
      refine Prod.ext (Subtype.ext he) (Subtype.ext ?_)
      change y.val = a - b
      rw [← h, he]
      abel
