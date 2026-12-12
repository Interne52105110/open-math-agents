import OMAStatements.S_mo_451749
import Mathlib

/-!
Fold the pendant vertex onto the line and translate the root to zero.
A walk length bound excludes the pendant vertex from the chosen ball.
At the attachment point three neighbors cannot inject into two.
-/

open OMA.S_mo_451749 in
theorem OMA.solution : type_of% @OMA.S_mo_451749.main := by
  have edge (a b : ℤ) : pendantLine.Adj (some a) (some b) ↔ a+1=b ∨ b+1=a := by
    simp [pendantLine]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨some 0, ?_⟩
    rintro (_ | z)
    · exact SimpleGraph.Adj.reachable (Or.inr (.inr ⟨rfl, rfl⟩) :
        pendantLine.Adj (some 0) none)
    · induction z using Int.induction_on with
      | zero => exact .rfl
      | succ i ih => exact ih.trans ((edge _ _).mpr (.inl rfl)).reachable
      | pred i ih => exact ih.trans ((edge _ _).mpr (.inr (by omega))).reachable
  · intro v
    let a := v.getD 0
    apply (show ({none, some 0, some (a-1), some (a+1)} : Set (Option ℤ)).Finite by
      simp).subset
    intro w hw
    change pendantLine.Adj v w at hw
    dsimp [a]
    rcases hw with ⟨x,y,rfl,rfl,h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp
      omega
    · simp
    · simp
  · intro r
    let k : ℤ := r + 2
    let f : SimpleGraph.Hom pendantLine lineGraph := {
      toFun := fun x => x.getD 1 - k
      map_rel' := by
        intro x y h
        change x.getD 1 - k + 1 = y.getD 1 - k ∨ y.getD 1 - k + 1 = x.getD 1 - k
        rcases h with ⟨a,b,rfl,rfl,h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega }
    let g : SimpleGraph.Hom lineGraph pendantLine := {
      toFun := fun x => some (x+k)
      map_rel' := by
        intro x y h
        change x+1=y ∨ y+1=x at h
        apply (edge _ _).mpr
        omega }
    have hf : f (some k) = 0 := sub_self k
    have hg : g 0 = some k := congrArg some (zero_add k)
    have bound {x y : ℤ} (p : lineGraph.Walk x y) : x ≤ y + (p.length : ℤ) := by
      induction p with
      | nil => simp
      | cons h p ih =>
        rw [SimpleGraph.Walk.length_cons]
        simp only [lineGraph] at h
        omega
    have forward (x : ball pendantLine (some k) r) : f x.val ∈ ball lineGraph 0 r := by
      obtain ⟨p,hp⟩ := x.property
      rw [← hf]
      exact ⟨p.map f, by simpa using hp⟩
    have back (x : ball lineGraph 0 r) : g x.val ∈ ball pendantLine (some k) r := by
      obtain ⟨p,hp⟩ := x.property
      rw [← hg]
      exact ⟨p.map g, by simpa using hp⟩
    have inv (x : ball pendantLine (some k) r) : g (f x.val) = x.val := by
      have h := forward x
      cases x with
      | mk x hx =>
        cases x with
        | some z => exact congrArg some (sub_add_cancel z k)
        | none =>
          obtain ⟨p,hp⟩ := h
          have ht := bound p
          change 0 ≤ 1 - k + (p.length : ℤ) at ht
          unfold k at ht
          omega
    refine ⟨some k, ⟨fun x => ⟨f x.val, forward x⟩, fun x => ⟨g x.val, back x⟩,
      fun x => Subtype.ext (inv x), fun x => Subtype.ext (show x.val + k - k = x.val by omega)⟩, hf, ?_⟩
    intro x y
    change _ ↔ lineGraph.Adj (f x.val) (f y.val)
    exact ⟨fun h => f.map_rel h, fun h => by
      have hh := g.map_rel h
      rw [inv, inv] at hh
      exact hh⟩
  · rintro v ⟨e, he, hadj⟩
    let root : ball pendantLine (some 0) 1 := ⟨some 0, .nil, Nat.zero_le 1⟩
    have lift (x) (h : pendantLine.Adj (some 0) x) : x ∈ ball pendantLine (some 0) 1 :=
      ⟨.cons h .nil, le_rfl⟩
    let a : ball pendantLine (some 0) 1 := ⟨none, lift _ (.inr (.inr ⟨rfl,rfl⟩))⟩
    let b : ball pendantLine (some 0) 1 := ⟨some 1, lift _ ((edge _ _).mpr (.inl rfl))⟩
    let c : ball pendantLine (some 0) 1 := ⟨some (-1), lift _ ((edge _ _).mpr (.inr (by decide)))⟩
    have two (x : ball pendantLine (some 0) 1) (h : pendantLine.Adj (some 0) x.val) :
        v + 1 = (e x).val ∨ (e x).val + 1 = v := by
      have hh := (hadj root x).mp h
      change (e root).val = v at he
      rw [he] at hh
      exact hh
    have ha := two a (.inr (.inr ⟨rfl,rfl⟩))
    have hb := two b ((edge _ _).mpr (.inl rfl))
    have hc := two c ((edge _ _).mpr (.inr (by decide)))
    have inj := fun x y (h : (e x).val = (e y).val) => congrArg Subtype.val (e.injective (Subtype.ext h))
    have ab : (e a).val ≠ (e b).val := fun h => (by decide : (none : Option ℤ) ≠ some 1) (inj a b h)
    have ac : (e a).val ≠ (e c).val := fun h => (by decide : (none : Option ℤ) ≠ some (-1)) (inj a c h)
    have bc : (e b).val ≠ (e c).val := fun h => (by decide : (1 : ℤ) ≠ -1) (Option.some.inj (inj b c h))
    omega
