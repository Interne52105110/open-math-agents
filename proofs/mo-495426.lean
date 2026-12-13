import OMAStatements.S_mo_495426
import Mathlib

/-!
Use two anchors and place all remaining points at the same third vertex.
Each such point has two independent velocity coordinates. Conversely,
translations and infinitesimal rotation lie in the kernel, and surjectivity
on a nonempty family forces at least two distinct positions.
-/

open OMA.S_mo_495426 Module in
theorem OMA.solution : type_of% @OMA.S_mo_495426.main := by
  intro n hn
  classical
  have formula (S : Finset (Fin n × Fin n)) (p v : Fin n → ℝ × ℝ) (s : S) :
      fderiv ℝ (sqDist S) p v s =
        2 * ((p s.val.1).1 - (p s.val.2).1) * ((v s.val.1).1 - (v s.val.2).1) +
        2 * ((p s.val.1).2 - (p s.val.2).2) * ((v s.val.1).2 - (v s.val.2).2) := by
    have h : DifferentiableAt ℝ (sqDist S) p := by
      unfold sqDist
      fun_prop
    have hi := hasFDerivAt_apply (𝕜 := ℝ) s.val.1 p
    have hj := hasFDerivAt_apply (𝕜 := ℝ) s.val.2 p
    have hd := ((hi.fst.sub hj.fst).pow 2).add ((hi.snd.sub hj.snd).pow 2)
    have he := (hasFDerivAt_pi'.mp h.hasFDerivAt s).unique hd
    change (ContinuousLinearMap.proj s |>.comp (fderiv ℝ (sqDist S) p)) v = _
    rw [he]
    simp [two_smul]
    ring
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a < b := Fin.mk_lt_mk.mpr (by decide)
  have ne := hab.ne
  constructor
  · let A := Finset.univ.erase a
    let B := A.erase b
    let S := (A.image fun j => (a,j)) ∪ (B.image fun j => (b,j))
    have mem (i j : Fin n) : (i,j) ∈ S ↔
        (i = a ∧ j ≠ a) ∨ (i = b ∧ j ≠ b ∧ j ≠ a) := by
      simp [S, A, B, eq_comm]
      grind
    let p : Fin n → ℝ × ℝ := fun i =>
      if i = a then (0,0) else if i = b then (1,0) else (0,1)
    refine ⟨S, p, ?_, ?_, ?_⟩
    · rintro ⟨i,j⟩ hij
      rcases (mem i j).mp hij with ⟨rfl, hj⟩ | ⟨rfl, hj, hj'⟩
      · change 0 < j.val
        have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        omega
      · change 1 < j.val
        have h0 : j.val ≠ 0 := fun h => hj' (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
        omega
    · have dis : Disjoint (A.image fun j => (a,j)) (B.image fun j => (b,j)) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, h⟩ := Finset.mem_image.mp hy
        exact ne (congrArg Prod.fst h.symm)
      have hb : b ∈ A := by simp [A, ne.symm]
      unfold S
      rw [Finset.card_union_of_disjoint dis,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      unfold B
      rw [Finset.card_erase_of_mem hb]
      unfold A
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · intro y
      let z (i j : Fin n) := if h : (i,j) ∈ S then y ⟨(i,j),h⟩ else 0
      let v : Fin n → ℝ × ℝ := fun i =>
        if i = a then (0,0) else if i = b then (z a b / 2,0)
        else ((z a b + z a i - z b i) / 2, z a i / 2)
      refine ⟨v, ?_⟩
      funext s
      rw [formula]
      obtain ⟨⟨i,j⟩, hij⟩ := s
      have hz : y ⟨(i,j),hij⟩ = z i j := by simp [z, hij]
      rw [hz]
      rcases (mem i j).mp hij with ⟨rfl, hj⟩ | ⟨rfl, hj, hj'⟩
      · by_cases h : j = b
        · subst j
          simp [p, v, ne.symm]
          ring
        · simp [p, v, hj, h]
          ring
      · simp [p, v, hj, hj', ne.symm]
        ring
  · intro S p _ hS hs
    let L := (fderiv ℝ (sqDist S) p).toLinearMap
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨v, hv⟩ := hs (fun _ => 1)
    have hd := congrFun hv ⟨e, he⟩
    rw [formula] at hd
    change 2 * ((p e.1).1 - (p e.2).1) * ((v e.1).1 - (v e.2).1) +
      2 * ((p e.1).2 - (p e.2).2) * ((v e.1).2 - (v e.2).2) = 1 at hd
    let T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (Fin n → ℝ × ℝ) :=
      { toFun := fun x i => (x.1 - x.2.2 * (p i).2, x.2.1 + x.2.2 * (p i).1)
        map_add' := by intros; ext <;> simp <;> ring
        map_smul' := by intros; ext <;> simp <;> ring }
    have ht (x) : T x ∈ LinearMap.ker L := by
      apply LinearMap.mem_ker.mpr
      funext s
      change fderiv ℝ (sqDist S) p (T x) s = 0
      rw [formula]
      simp [T]
      ring
    have inj : Function.Injective T := by
      apply (injective_iff_map_eq_zero T).mpr
      rintro ⟨x,y,t⟩ h
      have eq (i : Fin n) : x - t * (p i).2 = 0 ∧ y + t * (p i).1 = 0 := by
        simpa [T] using congrFun h i
      have tz : t = 0 := by
        by_contra ht'
        have h1 := mul_left_cancel₀ ht' (show t * (p e.1).1 = t * (p e.2).1 by
          linarith [(eq e.1).2, (eq e.2).2])
        have h2 := mul_left_cancel₀ ht' (show t * (p e.1).2 = t * (p e.2).2 by
          linarith [(eq e.1).1, (eq e.2).1])
        simp [h1, h2] at hd
      subst t
      have hxy := eq a
      simp at hxy
      simp [hxy]
    have hk := LinearMap.finrank_le_finrank_of_injective
      (f := T.codRestrict (LinearMap.ker L) ht)
      (fun _ _ h => inj (congrArg Subtype.val h))
    have hr := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from hs),
      finrank_top, finrank_pi, Fintype.card_coe, finrank_pi_fintype] at hr
    simp at hr hk
    omega
