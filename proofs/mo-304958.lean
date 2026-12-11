import OMAStatements.S_mo_304958
import Mathlib

/-!
All six parts are elementary facts about Heyting algebras and Galois connections:
`x ↦ b ⇨ x` is a closure operator, `f y ≤ f x ↔ y ≤ g (f x)` translates every statement
about `g ∘ f` into one about `f`, the cartesian unit condition at `y = ⊤` forces
`g (f x) = x`, and for `f = (b ⊓ ·)` this gives `b = ⊤`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304958.main := by
  intro D _
  have h1 : ∀ b a : D, b ≤ a →
      (OMA.S_mo_304958.IsMonad (OMA.S_mo_304958.polyFunctor b a) ↔ a = ⊤) := by
    intro b a _
    constructor
    · rintro ⟨-, h2, -⟩
      have h : (⊤ : D) ≤ a ⊓ (b ⇨ ⊤) := h2 ⊤
      exact top_le_iff.mp (le_trans h inf_le_left)
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy
        show ⊤ ⊓ (b ⇨ x) ≤ ⊤ ⊓ (b ⇨ y)
        exact inf_le_inf_left _ (himp_le_himp_left hxy)
      · intro x
        show x ≤ ⊤ ⊓ (b ⇨ x)
        rw [top_inf_eq]
        exact le_himp
      · intro x
        have e : (⊤ : D) ⊓ (b ⇨ (⊤ ⊓ (b ⇨ x))) = ⊤ ⊓ (b ⇨ x) := by
          simp only [top_inf_eq, himp_idem]
        exact le_of_eq e
  have h2 : ∀ f g : D → D, (∀ x y, f (x ⊓ y) = f x ⊓ f y) → GaloisConnection f g →
      OMA.S_mo_304958.IsMonad (g ∘ f) ∧ OMA.S_mo_304958.IsPullbackPreserving (g ∘ f) := by
    intro f g hf gc
    have hmono : Monotone (g ∘ f) := gc.monotone_u.comp gc.monotone_l
    refine ⟨⟨hmono, fun x => gc.le_u_l x, fun x => gc.monotone_u (gc.l_u_le (f x))⟩,
      fun x y => ?_⟩
    show g (f (x ⊓ y)) = g (f x) ⊓ g (f y)
    rw [hf, gc.u_inf]
  have h3 : ∀ (f g : D → D) (b : D), GaloisConnection f g →
      ((∀ x, g (f x) = OMA.S_mo_304958.polyFunctor b ⊤ x) ↔
        (∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x)) ∧
      ((∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x) ↔
        ((∀ x, f x = f (x ⊓ b)) ∧ (∀ x y, x ≤ b → y ≤ b → f x ≤ f y → x ≤ y))) := by
    intro f g b gc
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h x y
      have e : g (f x) = ⊤ ⊓ (b ⇨ x) := h x
      rw [gc y (f x), e, top_inf_eq, le_himp_iff]
    · intro h x
      show g (f x) = ⊤ ⊓ (b ⇨ x)
      rw [top_inf_eq]
      apply le_antisymm
      · rw [le_himp_iff]
        exact (h x (g (f x))).1 (gc.l_u_le (f x))
      · exact (gc _ _).1 ((h x (b ⇨ x)).2 himp_inf_le)
    · intro h
      refine ⟨fun x => le_antisymm ?_ (gc.monotone_l inf_le_left), fun x y hx _ hxy => ?_⟩
      · exact (h (x ⊓ b) x).2 le_rfl
      · have h5 : x ⊓ b ≤ y := (h y x).1 hxy
        rwa [inf_eq_left.mpr hx] at h5
    · rintro ⟨k1, k2⟩ x y
      constructor
      · intro hyx
        have h6 : f (y ⊓ b) ≤ f (x ⊓ b) :=
          calc f (y ⊓ b) = f y := (k1 y).symm
            _ ≤ f x := hyx
            _ = f (x ⊓ b) := k1 x
        exact le_trans (k2 _ _ inf_le_right inf_le_right h6) inf_le_left
      · intro hyx
        exact (k1 y).le.trans (gc.monotone_l hyx)
  have h4 : ∀ b : D,
      OMA.S_mo_304958.InFa (fun x => b ⊓ x) ∧
      OMA.S_mo_304958.GeneratesPolyMonad (fun x => b ⊓ x) ∧
      GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) ∧
      (∀ x, (b ⇨ (b ⊓ x)) = OMA.S_mo_304958.polyFunctor b ⊤ x) := by
    intro b
    have hgc : GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) :=
      fun x y => le_himp_iff'.symm
    have hpoly : ∀ x, (b ⇨ (b ⊓ x)) = OMA.S_mo_304958.polyFunctor b ⊤ x := by
      intro x
      show (b ⇨ (b ⊓ x)) = ⊤ ⊓ (b ⇨ x)
      rw [himp_inf_distrib, himp_self]
    exact ⟨⟨fun x y => inf_inf_distrib_left b x y, fun x y => inf_sup_left b x y, _, hgc⟩,
      ⟨_, hgc, b, ⊤, le_top, hpoly⟩, hgc, hpoly⟩
  have h5 : ∀ f g : D → D, GaloisConnection f g →
      (OMA.S_mo_304958.IsCartesianMonad (g ∘ f) ↔ (∀ x, g (f x) = x)) ∧
      ((∀ x, g (f x) = x) ↔ (∀ x y, f x ≤ f y ↔ x ≤ y)) := by
    intro f g gc
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨-, -, k3, -⟩ x
      have e : x = ⊤ ⊓ g (f x) := k3 x ⊤ le_top
      rw [top_inf_eq] at e
      exact e.symm
    · intro h
      have hid : g ∘ f = id := funext h
      rw [hid]
      exact ⟨⟨monotone_id, fun x => le_rfl, fun x => le_rfl⟩, fun x y => rfl,
        fun x y hxy => (inf_eq_right.mpr hxy).symm,
        fun x y hxy => (inf_eq_right.mpr hxy).symm⟩
    · intro h x y
      rw [gc x (f y), h y]
    · intro h x
      exact le_antisymm ((h _ _).1 (gc.l_u_le (f x))) (gc.le_u_l x)
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rintro ⟨b, hb⟩
  refine ⟨fun x => b ⊓ x, (h4 b).1, (h4 b).2.1, fun g gc hc => hb ?_⟩
  obtain ⟨-, -, k3, -⟩ := hc
  have e : b = ⊤ ⊓ g (b ⊓ b) := k3 b ⊤ le_top
  rw [top_inf_eq] at e
  have h7 : (⊤ : D) ≤ g (b ⊓ b) := (gc ⊤ (b ⊓ b)).1 (le_of_eq (by simp))
  exact top_le_iff.mp (h7.trans (le_of_eq e.symm))
