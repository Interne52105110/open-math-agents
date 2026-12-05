import OMAStatements.S_arxiv_2407_09881
import Mathlib

/-!
With a = φ μ and l = φ lon (which commute), the map (s, t) ↦ a ^ s * l ^ t is a homomorphism from
ℤ × ℤ whose range is the closure of {a, l}, i.e. the image of closure {μ, lon}. It is injective:
applying χ kills l and shows s = 0, and then l ^ t = 1 with l ≠ 1 in the torsion-free H gives t = 0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_09881.main := by
  intro G H _ _ _ φ χ μ lon hcomm hμ hlon hl
  have hc : Commute (φ μ) (φ lon) := hcomm.map φ
  let ψ : Multiplicative (ℤ × ℤ) →* H :=
    { toFun := fun x => φ μ ^ (Multiplicative.toAdd x).1 * φ lon ^ (Multiplicative.toAdd x).2
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, mul_assoc]
        congr 1
        rw [← mul_assoc, ((hc.zpow_zpow (Multiplicative.toAdd y).1
          (Multiplicative.toAdd x).2)).eq, mul_assoc] }
  have hψ : ∀ x, ψ x = φ μ ^ (Multiplicative.toAdd x).1 * φ lon ^ (Multiplicative.toAdd x).2 :=
    fun _ => rfl
  have hrange : ψ.range = (Subgroup.closure {μ, lon}).map φ := by
    rw [MonoidHom.map_closure, Set.image_pair]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hψ]
      exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
        (zpow_mem (Subgroup.subset_closure (by simp)) _)
    · rw [Subgroup.closure_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨Multiplicative.ofAdd (1, 0), by rw [hψ]; simp⟩
      · exact ⟨Multiplicative.ofAdd (0, 1), by rw [hψ]; simp⟩
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rw [hψ] at hx
    have h1 : χ (φ μ) ^ (Multiplicative.toAdd x).1 = 1 := by
      have := congrArg χ hx
      rw [map_mul, map_zpow, map_zpow, hlon, one_zpow, mul_one, map_one] at this
      exact this
    have h2 : Multiplicative.toAdd (χ (φ μ) ^ (Multiplicative.toAdd x).1) = 0 := by
      rw [h1]; rfl
    rw [toAdd_zpow, smul_eq_mul, mul_eq_zero] at h2
    have hs : (Multiplicative.toAdd x).1 = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd (toAdd_eq_zero.mp h2) hμ
    rw [hs, zpow_zero, one_mul, IsMulTorsionFree.zpow_eq_one_iff_right hl] at hx
    have : Multiplicative.toAdd x = 0 := Prod.ext hs hx
    exact toAdd_eq_zero.mp this
  exact ⟨(MulEquiv.ofBijective ψ.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hinj, ψ.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr hrange)⟩
