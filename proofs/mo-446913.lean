import OMAStatements.S_mo_446913
import Mathlib

/-!
The map `q` is itself a based n-loop, and the induced maps send its class to the classes of
`f ∘ q` and `g ∘ q`; so these are homotopic relative to the boundary, by some `H`.
Choose a section `s` of `q`. Then `(t, p) ↦ H (t, s p)` satisfies `H (t, s (q z)) = H (t, z)`,
since two different points with the same image lie on the boundary, where `H` is constant.
It is continuous because `id × q` is a quotient map (the unit interval is locally compact),
and it is a homotopy from `f` to `g`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446913.main := by
  intro X Y _ _ n _ x y q hq hb hfib f g hf hg h
  have hp : (⟦⟨f.comp q, fun z hz => show f (q z) = y by rw [hb z hz, hf]⟩⟧ :
      HomotopyGroup (Fin n) Y y) = ⟦⟨g.comp q, fun z hz => show g (q z) = y by rw [hb z hz, hg]⟩⟧ :=
    congrFun h ⟦⟨q, hb⟩⟧
  obtain ⟨H⟩ := Quotient.exact hp
  let s := Function.surjInv hq.surjective
  have hs : ∀ z, q (s z) = z := Function.surjInv_eq hq.surjective
  have key : ∀ (t : unitInterval) (z : Fin n → unitInterval), H (t, s (q z)) = H (t, z) := by
    intro t z
    rcases hfib (s (q z)) z (hs (q z)) with h1 | ⟨h1, h2⟩
    · rw [h1]
    · rw [H.eq_fst t h1, H.eq_fst t h2]
      exact congrArg f (hs (q z))
  have hcont : Continuous (fun tp : unitInterval × X => H (tp.1, s tp.2)) := by
    apply hq.continuous_lift_prod_right
    simp only [key]
    exact H.continuous.comp (continuous_fst.prodMk continuous_snd)
  refine ⟨
    { toFun := fun tp => H (tp.1, s tp.2)
      continuous_toFun := hcont
      map_zero_left := ?_
      map_one_left := ?_ }⟩
  · intro w
    obtain ⟨z, rfl⟩ := hq.surjective w
    exact (key 0 z).trans (H.apply_zero z)
  · intro w
    obtain ⟨z, rfl⟩ := hq.surjective w
    exact (key 1 z).trans (H.apply_one z)
