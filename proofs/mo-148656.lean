import OMAStatements.S_mo_148656
import Mathlib

/-!
Injectivity: evaluate the action on the tensors `E_{1,2}` (entries `(1,2)` and `(2,1)`
give `d 0` and `d 1`) and `E_{1,1'}` (entry `(1,1')` gives `d 0 - d 2`).
Cell intertwiner: in characteristic three `6 = 0`, so the identity works.
Weyl intertwiners: the diagonal symplectic matrix `diag(-1,1,1,-1,1,1)` sends the highest
vector `h` to `-h`, so an invariant functional has `f h = -f h`, hence `f h = 0` (as `2`
is invertible), hence `f` vanishes on the whole orbit of `h`, which spans the Weyl module.
-/

open OMA.S_mo_148656 in
theorem OMA.solution : type_of% @OMA.S_mo_148656.main := by
  intro K _ _ _
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  refine ⟨?_, ?_, ?_⟩
  · intro d d' h
    have key : ∀ (e : Fin 3 → K) (X : Tensor K) (i j : Index),
        brauerAction e X i j = e 0 * X i j - e 1 * X j i -
          (e 2 * ∑ a, ∑ b, form K a b * X a b) * form K i j := by
      intro e X i j
      simp [brauerAction]
    have hh : ∀ (X : Tensor K) (i j : Index),
        d 0 * X i j - d 1 * X j i - (d 2 * ∑ a, ∑ b, form K a b * X a b) * form K i j =
        d' 0 * X i j - d' 1 * X j i -
          (d' 2 * ∑ a, ∑ b, form K a b * X a b) * form K i j := by
      intro X i j
      rw [← key, ← key, h]
    obtain ⟨X1, hX1⟩ : ∃ X : Tensor K, X = Matrix.single (Sum.inl 0) (Sum.inl 1) 1 := ⟨_, rfl⟩
    obtain ⟨X2, hX2⟩ : ∃ X : Tensor K, X = Matrix.single (Sum.inl 0) (Sum.inr 0) 1 := ⟨_, rfl⟩
    have b1 : X1 (Sum.inl 0) (Sum.inl 1) = 1 := by
      rw [hX1]
      simp
    have b2 : X1 (Sum.inl 1) (Sum.inl 0) = 0 := by
      rw [hX1]
      simp
    have a1 : X2 (Sum.inl 0) (Sum.inr 0) = 1 := by
      rw [hX2]
      simp
    have a2 : X2 (Sum.inr 0) (Sum.inl 0) = 0 := by
      rw [hX2]
      simp
    have F1 : form K (Sum.inl 0) (Sum.inl 1) = 0 := by
      simp [form, Matrix.J]
    have F2 : form K (Sum.inl 1) (Sum.inl 0) = 0 := by
      simp [form, Matrix.J]
    have F : form K (Sum.inl 0) (Sum.inr 0) = -1 := by
      simp [form, Matrix.J]
    have S2 : ∑ a, ∑ b, form K a b * X2 a b = -1 := by
      rw [hX2]
      simp [Fintype.sum_sum_type, Fin.sum_univ_three, form, Matrix.J, Matrix.single_apply]
    have h01 := hh X1 (Sum.inl 0) (Sum.inl 1)
    rw [b1, b2, F1] at h01
    have h10 := hh X1 (Sum.inl 1) (Sum.inl 0)
    rw [b1, b2, F2] at h10
    have h02 := hh X2 (Sum.inl 0) (Sum.inr 0)
    rw [a1, a2, S2, F] at h02
    have e0 : d 0 = d' 0 := by linear_combination h01
    have e1 : d 1 = d' 1 := by linear_combination -h10
    have e2 : d 2 = d' 2 := by linear_combination e0 - h02
    funext i
    fin_cases i
    exacts [e0, e1, e2]
  · refine ⟨LinearMap.id, ?_, ?_⟩
    · intro h
      exact one_ne_zero (α := K) (by simpa using LinearMap.congr_fun h (1 : K))
    · intro d x
      change (d 0 + d 1) * x = (d 0 + d 1 + (-6 : K) * d 2) * x
      linear_combination (2 * d 2 * x) * h3
  · intro f hf
    obtain ⟨v, hv⟩ : ∃ v : Index → K, v = Sum.elim ![-1, 1, 1] ![-1, 1, 1] := ⟨_, rfl⟩
    have hG : Matrix.diagonal v ∈ Matrix.symplecticGroup (Fin 3) K := by
      rw [SymplecticGroup.mem_iff, Matrix.diagonal_transpose]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hv]
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.J]
    have hneg : cong ⟨Matrix.diagonal v, hG⟩ (highest K) = -highest K := by
      change Matrix.diagonal v * highest K * (Matrix.diagonal v).transpose = -highest K
      rw [Matrix.diagonal_transpose]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hv]
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [highest]
    have hgm : ∀ g : Matrix.symplecticGroup (Fin 3) K, cong g (highest K) ∈ weyl K :=
      fun g => Submodule.subset_span ⟨g, rfl⟩
    have h_mem : highest K ∈ weyl K := by
      have := hgm 1
      simpa [cong] using this
    have h1 : ∀ g : Matrix.symplecticGroup (Fin 3) K,
        f ⟨cong g (highest K), hgm g⟩ = f ⟨highest K, h_mem⟩ := fun g => hf g _ _ rfl
    have h0 : f ⟨highest K, h_mem⟩ = 0 := by
      have e : (⟨cong ⟨Matrix.diagonal v, hG⟩ (highest K), hgm _⟩ : weyl K) =
          -⟨highest K, h_mem⟩ := Subtype.ext hneg
      have h2 := h1 ⟨Matrix.diagonal v, hG⟩
      rw [e, map_neg] at h2
      linear_combination (f ⟨highest K, h_mem⟩) * h3 + h2
    have hle : weyl K ≤ (LinearMap.ker f).map (weyl K).subtype :=
      Submodule.span_le.2 (by
        rintro _ ⟨g, rfl⟩
        exact Submodule.mem_map.2
          ⟨⟨_, hgm g⟩, LinearMap.mem_ker.2 ((h1 g).trans h0), rfl⟩)
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, hy, hyx⟩ := hle x.2
    have hxy : y = x := Subtype.ext hyx
    rw [← hxy]
    exact LinearMap.mem_ker.1 hy
