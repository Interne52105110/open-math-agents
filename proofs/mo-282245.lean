import OMAStatements.S_mo_282245
import Mathlib

/-!
In the basis `b` the pairing has the block matrix `(0, D; -D, 0)`. If `E` is onto, the coordinate functional
of `b (inl i)` is some `E x`; evaluating it at `b (inl i)` gives `d i ∣ 1`. Conversely, when every `d i = 1`,
`E x` determines the coordinates of `x` (injectivity) and any functional `φ` is `E x` for the `x` with
coordinates `φ (b (inr i))` and `-φ (b (inl i))`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g Λ b r _ E R _ _ _ _ d pos _ lb rb
  constructor
  · rintro ⟨-, hsurj⟩ i
    obtain ⟨x, hx⟩ := hsurj (b.coord (Sum.inl i))
    have h1 : E x (b (Sum.inl i)) = b.coord (Sum.inl i) (b (Sum.inl i)) := by rw [hx]
    rw [lb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    exact Int.eq_one_of_dvd_one (pos i).le ⟨-(b.equivFun x (Sum.inr i)), by rw [mul_neg, h1]⟩
  · intro hd
    constructor
    · refine (injective_iff_map_eq_zero E).2 fun x hx => b.equivFun.injective (funext fun j => ?_)
      rw [map_zero, Pi.zero_apply]
      rcases j with i | i
      · have h := rb x i
        rw [hx, LinearMap.zero_apply, hd, one_mul] at h
        exact h.symm
      · have h := lb x i
        rw [hx, LinearMap.zero_apply, hd, one_mul] at h
        omega
    · intro φ
      refine ⟨b.equivFun.symm (Sum.elim (fun i => φ (b (Sum.inr i))) (fun i => -φ (b (Sum.inl i)))),
        b.ext fun j => ?_⟩
      rcases j with i | i
      · rw [lb, LinearEquiv.apply_symm_apply, hd]
        simp
      · rw [rb, LinearEquiv.apply_symm_apply, hd]
        simp
