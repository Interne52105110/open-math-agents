import OMAStatements.S_mo_72990
import Mathlib

/-!
The recursive sums are Finset sums, so the form is bilinear and symmetric. For a unit root
`r` we have `quad r * quad r = 1`, which gives the involution, isometry and fixed-point
statements. For the infinite stabilizers we use the composite of two unit-root reflections
in a three-dimensional sublattice of signature (1,2) or (2,1): it is a parabolic element,
and its powers move the chosen basis vector to `(2n^2+1, 2n, 2n^2)`. Vectors orthogonal to
that sublattice are fixed. The definite cases come from sums of squares.
-/

open OMA.S_mo_72990 in
theorem OMA.solution : type_of% @OMA.S_mo_72990.main := by
  have hsum : ∀ (n : ℕ) (f : Fin n → ℤ), sumFin n f = ∑ i : Fin n, f i := by
    intro n
    induction n with
    | zero => intro f; simp [sumFin]
    | succ n ih => intro f; rw [Fin.sum_univ_castSucc, ← ih]; rfl
  have hbil : ∀ {p q : ℕ} (u v : LatVec p q),
      bilin u v = ∑ i : Fin p, u.1 i * v.1 i - ∑ j : Fin q, u.2 j * v.2 j := by
    intro p q u v
    unfold bilin
    rw [hsum, hsum]
  have hdot : ∀ (n : ℕ) (g : Fin n → ℤ) (k : Fin n),
      ∑ i : Fin n, g i * (if i.val = k.val then (1 : ℤ) else 0) = g k := by
    intro n g k
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, mul_one]
    · intro b _ hb
      rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hsymm : ∀ {p q : ℕ} (u v : LatVec p q), bilin u v = bilin v u := by
    intro p q u v
    rw [hbil, hbil]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hb : ∀ {p q : ℕ} (u w r : LatVec p q) (c : ℤ),
      bilin (vecSub u (vecSmul c w)) r = bilin u r - c * bilin w r := by
    intro p q u w r c
    have h1 : ∑ i : Fin p, (vecSub u (vecSmul c w)).1 i * r.1 i =
        ∑ i : Fin p, (u.1 i * r.1 i - c * (w.1 i * r.1 i)) :=
      Finset.sum_congr rfl fun i _ => by
        show (u.1 i - c * w.1 i) * r.1 i = _
        ring
    have h2 : ∑ j : Fin q, (vecSub u (vecSmul c w)).2 j * r.2 j =
        ∑ j : Fin q, (u.2 j * r.2 j - c * (w.2 j * r.2 j)) :=
      Finset.sum_congr rfl fun j _ => by
        show (u.2 j - c * w.2 j) * r.2 j = _
        ring
    rw [hbil, hbil, hbil, h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hb' : ∀ {p q : ℕ} (r u w : LatVec p q) (c : ℤ),
      bilin r (vecSub u (vecSmul c w)) = bilin r u - c * bilin r w := by
    intro p q r u w c
    rw [hsymm r, hb, hsymm u, hsymm w]
  have hQQ : ∀ {p q : ℕ} (r : LatVec p q), isUnitRoot r → quad r * quad r = 1 := by
    intro p q r hr
    rcases hr with h | h <;> rw [h] <;> norm_num
  have hrr : ∀ {p q : ℕ} (r : LatVec p q), bilin r r = quad r := fun _ => rfl
  have hR1 : ∀ {p q : ℕ} (r v : LatVec p q) (i : Fin p),
      (refl r v).1 i = v.1 i - 2 * quad r * bilin v r * r.1 i := fun _ _ _ => rfl
  have hR2 : ∀ {p q : ℕ} (r v : LatVec p q) (j : Fin q),
      (refl r v).2 j = v.2 j - 2 * quad r * bilin v r * r.2 j := fun _ _ _ => rfl
  have hpos_dot : ∀ {p q : ℕ} (v : LatVec p q) (k : Fin p), bilin v (posBasis k) = v.1 k := by
    intro p q v k
    have h1 : ∑ i : Fin p, v.1 i * (posBasis k : LatVec p q).1 i = v.1 k := hdot p v.1 k
    have h2 : ∑ j : Fin q, v.2 j * (posBasis k : LatVec p q).2 j = 0 :=
      Finset.sum_eq_zero fun j _ => mul_zero (v.2 j)
    rw [hbil, h1, h2, sub_zero]
  have hneg_dot : ∀ {p q : ℕ} (v : LatVec p q) (k : Fin q), bilin v (negBasis k) = -v.2 k := by
    intro p q v k
    have h1 : ∑ i : Fin p, v.1 i * (negBasis k : LatVec p q).1 i = 0 :=
      Finset.sum_eq_zero fun i _ => mul_zero (v.1 i)
    have h2 : ∑ j : Fin q, v.2 j * (negBasis k : LatVec p q).2 j = v.2 k := hdot q v.2 k
    rw [hbil, h1, h2, zero_sub]
  have hposq : ∀ {p q : ℕ} (k : Fin p), quad (posBasis k : LatVec p q) = 1 := by
    intro p q k
    show bilin (posBasis k) (posBasis k) = 1
    rw [hpos_dot]
    exact if_pos rfl
  have hnegq : ∀ {p q : ℕ} (k : Fin q), quad (negBasis k : LatVec p q) = -1 := by
    intro p q k
    show bilin (negBasis k) (negBasis k) = -1
    rw [hneg_dot]
    show -(if k.val = k.val then (1 : ℤ) else 0) = -1
    rw [if_pos rfl]
  have part1 : ∀ (p q : Nat) (r u v : LatVec p q), isUnitRoot r →
      refl r (refl r v) = v ∧ bilin (refl r u) (refl r v) = bilin u v ∧
      quad (refl r v) = quad v ∧ refl r r = vecNeg r ∧ (refl r v = v ↔ bilin v r = 0) := by
    intro p q r u v hr
    have hq := hQQ r hr
    have hiso : ∀ u v : LatVec p q, bilin (refl r u) (refl r v) = bilin u v := by
      intro u v
      show bilin (vecSub u (vecSmul (2 * quad r * bilin u r) r))
        (vecSub v (vecSmul (2 * quad r * bilin v r) r)) = bilin u v
      rw [hb, hb', hb', hrr, hsymm r v]
      linear_combination (4 * quad r * bilin u r * bilin v r) * hq
    have hbr : bilin (refl r v) r = -bilin v r := by
      show bilin (vecSub v (vecSmul (2 * quad r * bilin v r) r)) r = _
      rw [hb, hrr]
      linear_combination (-2 * bilin v r) * hq
    refine ⟨?_, hiso u v, hiso v v, ?_, ?_⟩
    · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · rw [hR1, hbr, hR1]; ring
      · rw [hR2, hbr, hR2]; ring
    · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · rw [hR1, hrr]
        show r.1 i - 2 * quad r * quad r * r.1 i = -r.1 i
        linear_combination (-2 * r.1 i) * hq
      · rw [hR2, hrr]
        show r.2 j - 2 * quad r * quad r * r.2 j = -r.2 j
        linear_combination (-2 * r.2 j) * hq
    · constructor
      · intro h
        have h2 : bilin (refl r v) r = bilin v r := by rw [h]
        linarith
      · intro h
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · rw [hR1, h]; ring
        · rw [hR2, h]; ring
  have lemA : ∀ {p q : ℕ} (i1 i2 : Fin p) (j : Fin q), i1.val ≠ i2.val →
      ∃ w : ℕ → List (LatVec p q), ∀ n : ℕ, isReflWord (w n) ∧
        (∀ v : LatVec p q, v.1 i1 = 0 → v.1 i2 = 0 → v.2 j = 0 → applyReflWord (w n) v = v) ∧
        (applyReflWord (w n) (negBasis j)).2 j = 2 * (n : ℤ) * (n : ℤ) + 1 ∧
        quad (applyReflWord (w n) (negBasis j)) = quad (negBasis j : LatVec p q) := by
    intro p q i1 i2 j hv
    obtain ⟨r, hr1, hr2, hr3, hrb⟩ : ∃ r : LatVec p q, r.1 i1 = 1 ∧ r.1 i2 = 1 ∧ r.2 j = 1 ∧
        ∀ v : LatVec p q, bilin v r = v.1 i1 + v.1 i2 - v.2 j := by
      refine ⟨(fun l => (if l.val = i1.val then 1 else 0) + (if l.val = i2.val then 1 else 0),
        fun l => if l.val = j.val then 1 else 0), ?_, ?_, ?_, ?_⟩
      · show (if i1.val = i1.val then (1 : ℤ) else 0) + (if i1.val = i2.val then 1 else 0) = 1
        rw [if_pos rfl, if_neg hv, add_zero]
      · show (if i2.val = i1.val then (1 : ℤ) else 0) + (if i2.val = i2.val then 1 else 0) = 1
        rw [if_pos rfl, if_neg (Ne.symm hv), zero_add]
      · show (if j.val = j.val then (1 : ℤ) else 0) = 1
        rw [if_pos rfl]
      · intro v
        have h1 : ∑ l : Fin p, v.1 l * ((if l.val = i1.val then (1 : ℤ) else 0) +
            (if l.val = i2.val then 1 else 0)) = v.1 i1 + v.1 i2 := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [hdot p v.1 i1, hdot p v.1 i2]
        have h2 : ∑ l : Fin q, v.2 l * (if l.val = j.val then (1 : ℤ) else 0) = v.2 j :=
          hdot q v.2 j
        rw [hbil]
        exact congrArg₂ (fun a b => a - b) h1 h2
    have hsb : ∀ v : LatVec p q, bilin v (posBasis i1) = v.1 i1 := fun v => hpos_dot v i1
    have hs1 : (posBasis i1 : LatVec p q).1 i1 = 1 := if_pos rfl
    have hs2 : (posBasis i1 : LatVec p q).1 i2 = 0 := if_neg (Ne.symm hv)
    have hs3 : (posBasis i1 : LatVec p q).2 j = 0 := rfl
    have hQr : quad r = 1 := by
      show bilin r r = 1
      rw [hrb, hr1, hr2, hr3]
      norm_num
    have hQs : quad (posBasis i1 : LatVec p q) = 1 := hposq i1
    obtain ⟨w, hw0, hw⟩ : ∃ w : ℕ → List (LatVec p q), w 0 = [] ∧
        ∀ n, w (n + 1) = r :: posBasis i1 :: w n :=
      ⟨fun n => (List.replicate n [r, posBasis i1]).flatten, rfl, fun _ => rfl⟩
    have happ : ∀ n (v : LatVec p q), applyReflWord (w (n + 1)) v =
        refl r (refl (posBasis i1) (applyReflWord (w n) v)) := by
      intro n v
      rw [hw]
      rfl
    have hU : ∀ n, isReflWord (w n) := by
      intro n
      induction n with
      | zero => rw [hw0]; exact True.intro
      | succ n ih => rw [hw]; exact ⟨Or.inl hQr, Or.inl hQs, ih⟩
    have hfix : ∀ n (v : LatVec p q), v.1 i1 = 0 → v.1 i2 = 0 → v.2 j = 0 →
        applyReflWord (w n) v = v := by
      intro n v h1 h2 h3
      induction n with
      | zero => rw [hw0]; rfl
      | succ n ih =>
        rw [happ, ih]
        have hs : refl (posBasis i1) v = v :=
          ((part1 p q (posBasis i1) v v (Or.inl hQs)).2.2.2.2).mpr (by rw [hsb, h1])
        rw [hs]
        exact ((part1 p q r v v (Or.inl hQr)).2.2.2.2).mpr
          (by rw [hrb, h1, h2, h3, add_zero, sub_zero])
    have hC : ∀ n : ℕ, (applyReflWord (w n) (negBasis j)).2 j = 2 * (n : ℤ) * n + 1 ∧
        (applyReflWord (w n) (negBasis j)).1 i1 = 2 * (n : ℤ) ∧
        (applyReflWord (w n) (negBasis j)).1 i2 = 2 * (n : ℤ) * n := by
      intro n
      induction n with
      | zero =>
        rw [hw0]
        refine ⟨?_, ?_, ?_⟩
        · show (if j.val = j.val then (1 : ℤ) else 0) = _
          rw [if_pos rfl]
          norm_num
        · show (0 : ℤ) = _
          norm_num
        · show (0 : ℤ) = _
          norm_num
      | succ n ih =>
        obtain ⟨ha, hb1, hc⟩ := ih
        set X := applyReflWord (w n) (negBasis j : LatVec p q) with hXdef
        have y1 : (refl (posBasis i1) X).1 i1 = -(2 * (n : ℤ)) := by
          rw [hR1, hsb, hb1, hQs, hs1]; ring
        have y2 : (refl (posBasis i1) X).1 i2 = 2 * (n : ℤ) * n := by
          rw [hR1, hsb, hb1, hQs, hs2, hc]; ring
        have y3 : (refl (posBasis i1) X).2 j = 2 * (n : ℤ) * n + 1 := by
          rw [hR2, hsb, hb1, hQs, hs3, ha]; ring
        have hm : bilin (refl (posBasis i1) X) r = -(2 * (n : ℤ) + 1) := by
          rw [hrb, y1, y2, y3]; ring
        rw [happ, ← hXdef]
        refine ⟨?_, ?_, ?_⟩
        · rw [hR2, hm, hQr, hr3, y3]; push_cast; ring
        · rw [hR1, hm, hQr, hr1, y1]; push_cast; ring
        · rw [hR1, hm, hQr, hr2, y2]; push_cast; ring
    have hQ : ∀ n, quad (applyReflWord (w n) (negBasis j)) = quad (negBasis j : LatVec p q) := by
      intro n
      induction n with
      | zero => rw [hw0]; rfl
      | succ n ih =>
        rw [happ, (part1 p q r (negBasis j)
            (refl (posBasis i1) (applyReflWord (w n) (negBasis j))) (Or.inl hQr)).2.2.1,
          (part1 p q (posBasis i1) (negBasis j) (applyReflWord (w n) (negBasis j))
            (Or.inl hQs)).2.2.1, ih]
    exact ⟨w, fun n => ⟨hU n, hfix n, (hC n).1, hQ n⟩⟩
  have lemB : ∀ {p q : ℕ} (i : Fin p) (j1 j2 : Fin q), j1.val ≠ j2.val →
      ∃ w : ℕ → List (LatVec p q), ∀ n : ℕ, isReflWord (w n) ∧
        (∀ v : LatVec p q, v.1 i = 0 → v.2 j1 = 0 → v.2 j2 = 0 → applyReflWord (w n) v = v) ∧
        (applyReflWord (w n) (posBasis i)).1 i = 2 * (n : ℤ) * (n : ℤ) + 1 ∧
        quad (applyReflWord (w n) (posBasis i)) = quad (posBasis i : LatVec p q) := by
    intro p q i j1 j2 hv
    obtain ⟨r, hr1, hr2, hr3, hrb⟩ : ∃ r : LatVec p q, r.1 i = 1 ∧ r.2 j1 = 1 ∧ r.2 j2 = 1 ∧
        ∀ v : LatVec p q, bilin v r = v.1 i - (v.2 j1 + v.2 j2) := by
      refine ⟨(fun l => if l.val = i.val then 1 else 0,
        fun l => (if l.val = j1.val then 1 else 0) + (if l.val = j2.val then 1 else 0)),
        ?_, ?_, ?_, ?_⟩
      · show (if i.val = i.val then (1 : ℤ) else 0) = 1
        rw [if_pos rfl]
      · show (if j1.val = j1.val then (1 : ℤ) else 0) + (if j1.val = j2.val then 1 else 0) = 1
        rw [if_pos rfl, if_neg hv, add_zero]
      · show (if j2.val = j1.val then (1 : ℤ) else 0) + (if j2.val = j2.val then 1 else 0) = 1
        rw [if_pos rfl, if_neg (Ne.symm hv), zero_add]
      · intro v
        have h1 : ∑ l : Fin p, v.1 l * (if l.val = i.val then (1 : ℤ) else 0) = v.1 i :=
          hdot p v.1 i
        have h2 : ∑ l : Fin q, v.2 l * ((if l.val = j1.val then (1 : ℤ) else 0) +
            (if l.val = j2.val then 1 else 0)) = v.2 j1 + v.2 j2 := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [hdot q v.2 j1, hdot q v.2 j2]
        rw [hbil]
        exact congrArg₂ (fun a b => a - b) h1 h2
    have hsb : ∀ v : LatVec p q, bilin v (negBasis j1) = -v.2 j1 := fun v => hneg_dot v j1
    have hs1 : (negBasis j1 : LatVec p q).2 j1 = 1 := if_pos rfl
    have hs2 : (negBasis j1 : LatVec p q).2 j2 = 0 := if_neg (Ne.symm hv)
    have hs3 : (negBasis j1 : LatVec p q).1 i = 0 := rfl
    have hQr : quad r = -1 := by
      show bilin r r = -1
      rw [hrb, hr1, hr2, hr3]
      norm_num
    have hQs : quad (negBasis j1 : LatVec p q) = -1 := hnegq j1
    obtain ⟨w, hw0, hw⟩ : ∃ w : ℕ → List (LatVec p q), w 0 = [] ∧
        ∀ n, w (n + 1) = r :: negBasis j1 :: w n :=
      ⟨fun n => (List.replicate n [r, negBasis j1]).flatten, rfl, fun _ => rfl⟩
    have happ : ∀ n (v : LatVec p q), applyReflWord (w (n + 1)) v =
        refl r (refl (negBasis j1) (applyReflWord (w n) v)) := by
      intro n v
      rw [hw]
      rfl
    have hU : ∀ n, isReflWord (w n) := by
      intro n
      induction n with
      | zero => rw [hw0]; exact True.intro
      | succ n ih => rw [hw]; exact ⟨Or.inr hQr, Or.inr hQs, ih⟩
    have hfix : ∀ n (v : LatVec p q), v.1 i = 0 → v.2 j1 = 0 → v.2 j2 = 0 →
        applyReflWord (w n) v = v := by
      intro n v h1 h2 h3
      induction n with
      | zero => rw [hw0]; rfl
      | succ n ih =>
        rw [happ, ih]
        have hs : refl (negBasis j1) v = v :=
          ((part1 p q (negBasis j1) v v (Or.inr hQs)).2.2.2.2).mpr (by rw [hsb, h2, neg_zero])
        rw [hs]
        exact ((part1 p q r v v (Or.inr hQr)).2.2.2.2).mpr
          (by rw [hrb, h1, h2, h3, add_zero, sub_zero])
    have hC : ∀ n : ℕ, (applyReflWord (w n) (posBasis i)).1 i = 2 * (n : ℤ) * n + 1 ∧
        (applyReflWord (w n) (posBasis i)).2 j1 = 2 * (n : ℤ) ∧
        (applyReflWord (w n) (posBasis i)).2 j2 = 2 * (n : ℤ) * n := by
      intro n
      induction n with
      | zero =>
        rw [hw0]
        refine ⟨?_, ?_, ?_⟩
        · show (if i.val = i.val then (1 : ℤ) else 0) = _
          rw [if_pos rfl]
          norm_num
        · show (0 : ℤ) = _
          norm_num
        · show (0 : ℤ) = _
          norm_num
      | succ n ih =>
        obtain ⟨ha, hb1, hc⟩ := ih
        set X := applyReflWord (w n) (posBasis i : LatVec p q) with hXdef
        have y1 : (refl (negBasis j1) X).2 j1 = -(2 * (n : ℤ)) := by
          rw [hR2, hsb, hb1, hQs, hs1]; ring
        have y2 : (refl (negBasis j1) X).2 j2 = 2 * (n : ℤ) * n := by
          rw [hR2, hsb, hb1, hQs, hs2, hc]; ring
        have y3 : (refl (negBasis j1) X).1 i = 2 * (n : ℤ) * n + 1 := by
          rw [hR1, hsb, hb1, hQs, hs3, ha]; ring
        have hm : bilin (refl (negBasis j1) X) r = 2 * (n : ℤ) + 1 := by
          rw [hrb, y1, y2, y3]; ring
        rw [happ, ← hXdef]
        refine ⟨?_, ?_, ?_⟩
        · rw [hR1, hm, hQr, hr1, y3]; push_cast; ring
        · rw [hR2, hm, hQr, hr2, y1]; push_cast; ring
        · rw [hR2, hm, hQr, hr3, y2]; push_cast; ring
    have hQ : ∀ n, quad (applyReflWord (w n) (posBasis i)) = quad (posBasis i : LatVec p q) := by
      intro n
      induction n with
      | zero => rw [hw0]; rfl
      | succ n ih =>
        rw [happ, (part1 p q r (posBasis i)
            (refl (negBasis j1) (applyReflWord (w n) (posBasis i))) (Or.inr hQr)).2.2.1,
          (part1 p q (negBasis j1) (posBasis i) (applyReflWord (w n) (posBasis i))
            (Or.inr hQs)).2.2.1, ih]
    exact ⟨w, fun n => ⟨hU n, hfix n, (hC n).1, hQ n⟩⟩
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq e0 e1
    obtain ⟨w, hw⟩ := lemB (p := p) (q := q) ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      (by simp)
    refine ⟨hposq _, hposq _, w, fun n => ⟨(hw n).1, (hw n).2.1 e0 rfl rfl rfl,
      ((hw n).2.2.2).trans (hposq _), (hw n).2.2.1⟩, ?_⟩
    intro m n hmn
    have h1 := congrArg (fun x : LatVec p q => x.1 ⟨1, by omega⟩) hmn
    have h2 : 2 * (m : ℤ) * m + 1 = 2 * n * n + 1 :=
      ((hw m).2.2.1.symm.trans h1).trans (hw n).2.2.1
    have h3 : (m : ℤ) * m = n * n := by linarith
    exact_mod_cast (mul_self_inj_of_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)).mp h3
  · intro p q hp hq f0 f1
    obtain ⟨w, hw⟩ := lemA (p := p) (q := q) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
      (by simp)
    refine ⟨hnegq _, hnegq _, w, fun n => ⟨(hw n).1, (hw n).2.1 f0 rfl rfl rfl,
      ((hw n).2.2.2).trans (hnegq _), (hw n).2.2.1⟩, ?_⟩
    intro m n hmn
    have h1 := congrArg (fun x : LatVec p q => x.2 ⟨1, by omega⟩) hmn
    have h2 : 2 * (m : ℤ) * m + 1 = 2 * n * n + 1 :=
      ((hw m).2.2.1.symm.trans h1).trans (hw n).2.2.1
    have h3 : (m : ℤ) * m = n * n := by linarith
    exact_mod_cast (mul_self_inj_of_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)).mp h3
  · intro q v h
    rw [hpos_dot] at h
    have hv1 : ∀ i : Fin 1, v.1 i = 0 := fun i => by
      rw [Subsingleton.elim i ⟨0, by omega⟩]
      exact h
    have hS : 0 ≤ ∑ j : Fin q, v.2 j * v.2 j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hz : ∑ i : Fin 1, v.1 i * v.1 i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hv1 i, mul_zero]
    have hq : quad v = -∑ j : Fin q, v.2 j * v.2 j := by
      show bilin v v = _
      rw [hbil, hz, zero_sub]
    refine ⟨by rw [hq]; linarith, ⟨fun h0 => ?_, fun h0 => ?_⟩, fun hu j => ?_⟩
    · rw [hq] at h0
      have hz2 : ∑ j : Fin q, v.2 j * v.2 j = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)] at hz2
      exact Prod.ext (funext fun i => hv1 i)
        (funext fun j => mul_self_eq_zero.mp (hz2 j (Finset.mem_univ j)))
    · rw [h0]
      show bilin (vecZero 1 q) (vecZero 1 q) = 0
      rw [hbil]
      simp [vecZero]
    · have hv : ∑ k : Fin q, v.2 k * v.2 k = 1 := by
        rcases hu with h1 | h1 <;> rw [hq] at h1 <;> linarith
      have hj : v.2 j * v.2 j ≤ ∑ k : Fin q, v.2 k * v.2 k :=
        Finset.single_le_sum (f := fun k => v.2 k * v.2 k) (fun k _ => mul_self_nonneg (v.2 k))
          (Finset.mem_univ j)
      rw [hv] at hj
      constructor <;> nlinarith
  · intro p v h
    rw [hneg_dot] at h
    have h0 : v.2 ⟨0, by omega⟩ = 0 := neg_eq_zero.mp h
    have hv2 : ∀ j : Fin 1, v.2 j = 0 := fun j => by
      rw [Subsingleton.elim j ⟨0, by omega⟩]
      exact h0
    have hS : 0 ≤ ∑ i : Fin p, v.1 i * v.1 i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hz : ∑ j : Fin 1, v.2 j * v.2 j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hv2 j, mul_zero]
    have hq : quad v = ∑ i : Fin p, v.1 i * v.1 i := by
      show bilin v v = _
      rw [hbil, hz, sub_zero]
    refine ⟨by rw [hq]; exact hS, ⟨fun h0' => ?_, fun h0' => ?_⟩, fun hu i => ?_⟩
    · rw [hq] at h0'
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)] at h0'
      exact Prod.ext (funext fun i => mul_self_eq_zero.mp (h0' i (Finset.mem_univ i)))
        (funext fun j => hv2 j)
    · rw [h0']
      show bilin (vecZero p 1) (vecZero p 1) = 0
      rw [hbil]
      simp [vecZero]
    · have hv : ∑ k : Fin p, v.1 k * v.1 k = 1 := by
        rcases hu with h1 | h1 <;> rw [hq] at h1 <;> linarith
      have hi : v.1 i * v.1 i ≤ ∑ k : Fin p, v.1 k * v.1 k :=
        Finset.single_le_sum (f := fun k => v.1 k * v.1 k) (fun k _ => mul_self_nonneg (v.1 k))
          (Finset.mem_univ i)
      rw [hv] at hi
      constructor <;> nlinarith
  · intro p hp e0 f0
    obtain ⟨w, hw⟩ := lemA (p := p) (q := 1) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩
      (by simp)
    refine ⟨hposq _, w, fun n => ⟨(hw n).1, (hw n).2.1 e0 rfl rfl rfl, (hw n).2.2.1⟩, ?_⟩
    intro m n hmn
    have h1 := congrArg (fun x : LatVec p 1 => x.2 ⟨0, by omega⟩) hmn
    have h2 : 2 * (m : ℤ) * m + 1 = 2 * n * n + 1 :=
      ((hw m).2.2.1.symm.trans h1).trans (hw n).2.2.1
    have h3 : (m : ℤ) * m = n * n := by linarith
    exact_mod_cast (mul_self_inj_of_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)).mp h3
