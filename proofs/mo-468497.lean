import OMAStatements.S_mo_468497
import Mathlib

/-!
Write `[γ]` for the class in the ambient space of a path of a subset. Then `[γ · δ] = [γ][δ]` and
`[γ⁻¹] = [γ]⁻¹`. If `[c][d] = 1`, take `p = a · c⁻¹` and `q = d⁻¹ · b`: since `[d] = [c]⁻¹`,
`[p][q] = [a][c]⁻¹[d]⁻¹[b] = [a][b]`. Conversely, if `[a][b] = [p][q]`, take `c = p⁻¹ · a` and
`d = b · q⁻¹`: `[c][d] = [p]⁻¹[a][b][q]⁻¹ = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_468497.main := by
  intro M _ P Q x y hx hy hx' hy' a b
  have ht : ∀ (S : Set M) (u v w : M) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (γ : Path (⟨u, hu⟩ : S) ⟨v, hv⟩) (δ : Path (⟨v, hv⟩ : S) ⟨w, hw⟩),
      OMA.S_mo_468497.ambient hu hw (γ.trans δ) =
        (OMA.S_mo_468497.ambient hu hv γ).trans (OMA.S_mo_468497.ambient hv hw δ) := by
    intro S u v w hu hv hw γ δ
    show Path.Homotopic.Quotient.mk ((γ.trans δ).map continuous_subtype_val) = _
    rw [Path.map_trans]
    rfl
  have hs : ∀ (S : Set M) (u v : M) (hu : u ∈ S) (hv : v ∈ S)
      (γ : Path (⟨u, hu⟩ : S) ⟨v, hv⟩),
      OMA.S_mo_468497.ambient hv hu γ.symm = (OMA.S_mo_468497.ambient hu hv γ).symm := by
    intro S u v hu hv γ
    rfl
  have G1 : ∀ (A Cc : Path.Homotopic.Quotient x y) (B Dd : Path.Homotopic.Quotient y x),
      Cc.trans Dd = Path.Homotopic.Quotient.refl x →
      A.trans B = (A.trans Cc.symm).trans (Dd.symm.trans B) := by
    intro A Cc B Dd hcd
    have hD : Dd = Cc.symm := by
      rw [← Path.Homotopic.Quotient.refl_trans Dd, ← Path.Homotopic.Quotient.symm_trans Cc,
        Path.Homotopic.Quotient.trans_assoc, hcd, Path.Homotopic.Quotient.trans_refl]
    rw [hD, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc Cc.symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have G2 : ∀ (A : Path.Homotopic.Quotient x y) (B : Path.Homotopic.Quotient y x)
      (Pp Qq : Path.Homotopic.Quotient x x), A.trans B = Pp.trans Qq →
      (Pp.symm.trans A).trans (B.trans Qq.symm) = Path.Homotopic.Quotient.refl x := by
    intro A B Pp Qq hAB
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc A, hAB,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.symm_trans]
  constructor
  · rintro ⟨c, d, hcd⟩
    refine ⟨a.trans c.symm, d.symm.trans b, ?_⟩
    rw [ht P x y x hx hy hx a c.symm, hs P x y hx hy c, ht Q x y x hx' hy' hx' d.symm b,
      hs Q y x hy' hx' d]
    exact G1 _ _ _ _ hcd
  · rintro ⟨p, q, hpq⟩
    refine ⟨p.symm.trans a, b.trans q.symm, ?_⟩
    rw [ht P x x y hx hx hy p.symm a, hs P x x hx hx p, ht Q y x x hy' hx' hx' b q.symm,
      hs Q x x hx' hx' q]
    exact G2 _ _ _ _ hpq
