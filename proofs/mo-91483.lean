import OMAStatements.S_mo_91483
import Mathlib

/-!
The graph with edges 01, 12, 23, 34, 25, 35 is rigid. An automorphism preserves edges and is
injective; a finite check (by the kernel, with the search pruned along the edges) shows that
the only such assignment of the six vertices is the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_91483.main := by
  refine ⟨⟨fun x y : Fin 6 => (x.val, y.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)],
    ⟨by decide⟩, ⟨by decide⟩⟩, fun φ => ?_⟩
  have key : ∀ a b : Fin 6, (a.val, b.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)] →
      ∀ c : Fin 6, (b.val, c.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)] → a ≠ c →
      ∀ d : Fin 6, (c.val, d.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)] → a ≠ d → b ≠ d →
      ∀ e : Fin 6, (d.val, e.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)] → a ≠ e → b ≠ e → c ≠ e →
      ∀ g : Fin 6, (c.val, g.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)] → (d.val, g.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)] → a ≠ g → b ≠ g → e ≠ g →
      a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ e = 4 ∧ g = 5 := by
    set_option synthInstance.maxSize 4096 in
    set_option synthInstance.maxHeartbeats 1000000 in
    decide +kernel
  have hM : ∀ x y : Fin 6, (x.val, y.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)] →
      ((φ x).val, (φ y).val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)] := fun x y h => φ.map_adj_iff.mpr h
  have hne : ∀ x y : Fin 6, x ≠ y → φ x ≠ φ y := fun x y h => φ.injective.ne h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := key (φ 0) (φ 1) (hM 0 1 (by decide))
    (φ 2) (hM 1 2 (by decide)) (hne 0 2 (by decide))
    (φ 3) (hM 2 3 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide))
    (φ 4) (hM 3 4 (by decide)) (hne 0 4 (by decide)) (hne 1 4 (by decide)) (hne 2 4 (by decide))
    (φ 5) (hM 2 5 (by decide)) (hM 3 5 (by decide)) (hne 0 5 (by decide)) (hne 1 5 (by decide))
    (hne 4 5 (by decide))
  apply RelIso.ext
  intro v
  fin_cases v
  exacts [h0, h1, h2, h3, h4, h5]
