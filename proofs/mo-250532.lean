import OMAStatements.S_mo_250532
import Mathlib

/-!
The orbit infimum satisfies the triangle inequality by composing translations. It vanishes on equivalent representatives. Within a fifth of the displacement radius no nonidentity translate improves the distance.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250532.main := by
  intro M G _ _ _ iso sep
  let Q := MulAction.orbitRel.Quotient G M
  let q : M → Q := Quotient.mk (MulAction.orbitRel G M)
  let D (x y : M) := ⨅ g : G, dist x (g • y)
  have bd (x y : M) : BddBelow (Set.range fun g : G => dist x (g • y)) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  have ub (x y : M) (g : G) : D x y ≤ dist x (g • y) := ciInf_le (bd x y) g
  have le (x y : M) : D x y ≤ dist x y := by simpa using ub x y 1
  have nn (x y : M) : 0 ≤ D x y := le_ciInf fun _ => dist_nonneg
  have sym (x y : M) : D x y = D y x := by
    have aux (a b : M) : D a b ≤ D b a := by
      apply le_ciInf
      intro g
      apply (ub a b g⁻¹).trans
      rw [← iso g, smul_inv_smul, dist_comm]
    exact le_antisymm (aux x y) (aux y x)
  have tri (x y z : M) : D x z ≤ D x y + D y z := by
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro g
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply le_ciInf
    intro k
    rw [sub_le_iff_le_add']
    apply (ub x z (g * k)).trans
    rw [mul_smul, ← iso g y (k • z)]
    exact dist_triangle _ _ _
  have van (x y : M) (h : q x = q y) : D x y = 0 := by
    have hr : MulAction.orbitRel G M x y := Quotient.exact h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
    exact le_antisymm ((ub _ _ g).trans (dist_self _).le) (nn _ _)
  let d (u v : Q) := D u.out v.out
  have rep (x y : M) : d (q x) (q y) = D x y := by
    let a := (q x).out
    let b := (q y).out
    have ha : D a x = 0 := van _ _ (Quotient.out_eq _)
    have hb : D b y = 0 := van _ _ (Quotient.out_eq _)
    change D a b = D x y
    linarith [tri a x b, tri x y b, tri x a y, tri a b y, sym a x, sym b y]
  refine ⟨d, fun u => van _ _ rfl, fun _ _ => nn _ _, fun _ _ => sym _ _,
    fun _ _ _ => tri _ _ _, rep, ?_⟩
  intro x
  obtain ⟨r, hr, h⟩ := sep x
  refine ⟨r / 5, by positivity, ?_, ?_⟩
  · intro y hy z hz
    rw [Metric.mem_ball] at hy hz
    rw [rep]
    refine le_antisymm (le _ _) (le_ciInf ?_)
    intro g
    by_cases hg : g = 1
    · simp [hg]
    have h1 := dist_triangle (g • x) (g • z) x
    rw [iso, dist_comm x z] at h1
    linarith [h g hg, dist_triangle (g • z) y x, dist_triangle_right y z x,
      dist_comm y (g • z)]
  · intro w
    obtain ⟨z, rfl⟩ := Quotient.exists_rep w
    constructor
    · rw [rep]
      intro hlt
      obtain ⟨g, hg⟩ := (ciInf_lt_iff (bd x z)).mp hlt
      refine ⟨g • z, by rw [Metric.mem_ball, dist_comm]; exact hg, ?_⟩
      exact @Quotient.sound M (MulAction.orbitRel G M) _ _
        (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
    · rintro ⟨y, hy, he⟩
      rw [← he, rep]
      rw [Metric.mem_ball, dist_comm] at hy
      exact (le x y).trans_lt hy
