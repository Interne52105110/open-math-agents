import OMAStatements.S_mo_110844
import Mathlib

/-!
Testing the Hodge inequality on the perpendicular vector forces one index
and full centralizer. The central involution generates the entire kernel.
-/

open OMA.S_mo_110844 in
theorem OMA.solution : type_of% @OMA.S_mo_110844.main := by
  intro I _ d G _ H s K Y _ q hd hs hp hf hi ho hsq hc hm sur ker
  have pos : ∃ i, 0 < d i := by
    by_contra! h
    exact hs.not_ge (Finset.sum_nonpos fun i _ => h i)
  obtain ⟨i,di⟩ := pos
  have bad (e : ℤ) (he : 0 ≤ e) : ¬ hodge (d i) e := by
    rintro ⟨u,v,hu,hv,h⟩
    have := h v (-u) (by ring)
    exact (show 0 < v^2*d i + (-u)^2*e by positivity).not_ge this
  have uniq (j : I) : i = j := by
    by_contra h
    exact bad _ (hd j) (hp i j h)
  have kt : K i = ⊤ := by
    have fi := hf i di
    by_contra h
    have a := Subgroup.one_lt_index_of_ne_top h
    exact bad _ (mul_nonneg (by omega) di.le) (hi i fi a)
  have sq := hsq i
  have cen (g : G) : g * s i = s i * g := by
    have c (x : G) (hx : x ∈ H) : x * s i = s i * x :=
      hm i ⟨x,hx⟩ (by rw [kt]; trivial)
    rcases hc i g with h|h
    · exact c g h
    · exact mul_right_cancel ((c _ h).trans (mul_assoc _ _ _).symm)
  let N : Subgroup G := {
    carrier := {g | g = 1 ∨ g = s i}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro x y (rfl|rfl) (rfl|rfl) <;> simp [sq]
    inv_mem' := by
      rintro x (rfl|rfl)
      · exact Or.inl (inv_one)
      · exact Or.inr (inv_eq_of_mul_eq_one_right sq) }
  have normal : N.Normal := by
    constructor
    intro x hx g
    rcases hx with rfl|rfl
    · exact Or.inl (by group)
    · exact Or.inr (by rw [cen, mul_assoc, mul_inv_cancel, mul_one])
  have sub : q.ker ≤ N := by
    rw [ker]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    rw [← uniq j]
    exact Or.inr rfl
  have qs : q (s i) = 1 := by
    change s i ∈ q.ker
    rw [ker]
    exact Subgroup.subset_normalClosure ⟨i,rfl⟩
  refine ⟨fun j => (uniq j) ▸ kt, ?_, ?_⟩
  · intro x y h
    change q x.val = q y.val at h
    have m : x.val * y.val⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    rcases sub m with e|e
    · exact Subtype.ext (mul_inv_eq_one.mp e)
    · exact (ho i (e ▸ H.mul_mem x.property (H.inv_mem y.property))).elim
  · intro y
    obtain ⟨g,rfl⟩ := sur y
    rcases hc i g with h|h
    · exact ⟨⟨g,h⟩,rfl⟩
    · exact ⟨⟨g*s i,h⟩,show q (g*s i) = q g by rw [map_mul,qs,mul_one]⟩
