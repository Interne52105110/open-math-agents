import OMAStatements.S_mo_48196
import Mathlib

/-!
Cancel the first leg to identify fiber maps. Refine presentations by composition
and use the two-element ordered set for the last site.
-/

open OMA.S_mo_48196 in
theorem OMA.solution : type_of% @OMA.S_mo_48196.main := by
  have mono : ∀ {O : Type} (G : GroupoidData O),
      (∀ x y (a b : DiagTwoFiber G x y) (m n : DiagTwoFiberHom G a b), m.γ = n.γ) ∧
      (∀ x y (a b : DiagTwoFiber G x y), DiagTwoFiberIso G a b ↔ fiberToHom G a = fiberToHom G b) ∧
      (∀ x y (f : G.Hom x y), fiberToHom G (homToFiber G f) = f) ∧
      (∀ x y (t : DiagTwoFiber G x y), DiagTwoFiberIso G (homToFiber G (fiberToHom G t)) t) ∧
      (DiagIsMono G ↔ HasTrivialStabilizers G) := by
    intro O G
    have leg {x y} (a : DiagTwoFiber G x y) : G.comp a.α (fiberToHom G a) = a.β := by
      rw [fiberToHom, ← G.comp_assoc, G.comp_inv, G.id_comp]
    have iso (x y) (a b : DiagTwoFiber G x y) :
        DiagTwoFiberIso G a b ↔ fiberToHom G a = fiberToHom G b := by
      constructor
      · rintro ⟨m⟩
        unfold fiberToHom at leg ⊢
        conv_lhs => rw [← m.comm_β, ← leg b, ← G.comp_assoc m.γ, m.comm_α,
          ← G.comp_assoc, G.inv_comp, G.id_comp]
      · intro h
        exact ⟨⟨G.comp a.α (G.inv b.α), by rw [G.comp_assoc, G.inv_comp, G.comp_id],
          by rw [G.comp_assoc]; change G.comp a.α (fiberToHom G b) = _; rw [← h, leg]⟩⟩
    have back (x y) (f : G.Hom x y) : fiberToHom G (homToFiber G f) = f := by
      have h := leg (homToFiber G f)
      exact (G.id_comp _).symm.trans h
    refine ⟨?_, iso, back, fun x y t => (iso _ _ _ _).mpr (back x y _), ?_⟩
    · intro x y a b m n
      calc
        m.γ = G.comp a.α (G.inv b.α) := by rw [← m.comm_α, G.comp_assoc, G.comp_inv, G.comp_id]
        _ = n.γ := by rw [← n.comm_α, G.comp_assoc, G.comp_inv, G.comp_id]
    · constructor
      · intro h x f
        exact (back x x f).symm.trans (((iso x x _ _).mp
          (h x x (homToFiber G f) (homToFiber G (G.id x)))).trans (back x x _))
      · intro h x y a b
        apply (iso x y a b).mpr
        have e := h x (G.comp (fiberToHom G a) (G.inv (fiberToHom G b)))
        have d := congrArg (fun t => G.comp t (fiberToHom G b)) e
        simpa only [G.comp_assoc, G.inv_comp, G.comp_id, G.id_comp] using d
  refine ⟨mono, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    have e : true = false := (mono classifyingZ2).2.2.2.2.mp h () true
    contradiction
  · intro x h
    change x.num * x.num * 1 = 1 * (x.den * x.den) at h
    have e : (x.num - x.den) * (x.num + x.den) = 0 := by nlinarith
    rcases mul_eq_zero.mp e with h' | h'
    · exact ⟨1, 1, by decide, by decide, by omega⟩
    · exact ⟨-1, 1, by decide, by decide, by omega⟩
  · rintro ⟨a,b,ha,_,e⟩
    change 2 * b = a * 1 at e
    omega
  · intro O S X
    have alg (U) (h : S.IsScheme U) : IsAlgSpace S U := ⟨U,h,S.id U,S.etale_id U⟩
    refine ⟨alg X, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨_,⟨U,h,e,he⟩,p,hp⟩
      exact ⟨U,h,S.comp e p,S.smooth_comp (S.etale_imp_smooth he) hp⟩
    · rintro ⟨U,h,p,hp⟩
      exact ⟨U,alg U h,p,hp⟩
    · rintro ⟨_,⟨U,h,e,he⟩,p,hp⟩
      exact ⟨U,h,S.comp e p,S.etale_comp he hp⟩
    · rintro ⟨U,h,p,hp⟩
      exact ⟨U,alg U h,p,hp⟩
  · intro O S X _ hn
    refine ⟨S.etale_id X, S.etale_imp_smooth (S.etale_id X), ?_⟩
    rintro U hu p ⟨g,h,k⟩
    exact hn (S.scheme_iso_inv p g h k hu)
  · let S : StackSiteData Bool :=
      { Hom := fun a b => PLift (a ≤ b)
        id := fun _ => ⟨le_rfl⟩
        comp := fun f g => ⟨f.down.trans g.down⟩
        id_comp := fun _ => Subsingleton.elim _ _
        comp_id := fun _ => Subsingleton.elim _ _
        IsScheme := fun a => a = false
        IsEtaleSurj := fun _ => True
        IsSmoothSurj := fun _ => True
        etale_id := fun _ => trivial
        etale_comp := fun _ _ => trivial
        etale_imp_smooth := fun _ => trivial
        smooth_comp := fun _ _ => trivial
        scheme_iso_inv := fun f g _ _ h => (le_antisymm g.down f.down).trans h }
    have h : IsAlgSpace S true := ⟨false,rfl,⟨by decide⟩,trivial⟩
    exact ⟨Bool,S,true,h,by intro e; change true = false at e; contradiction,h⟩
