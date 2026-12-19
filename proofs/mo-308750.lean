import OMAStatements.S_mo_308750
import Mathlib

/-!
The axioms of `OrdField` make its carrier a linearly ordered commutative ring (with inverses of
nonzero elements), so we build the Mathlib instances from the fields and then argue with
`ring`, `linarith` and `nlinarith`. Visibility facts follow from affine identities for `lerp`;
the guard checker is unfolded with `List.all_eq_true` / `List.any_eq_true`; the face counts use
that `L (L + 1)` is even; on the square with a hole the good guards see every point (points
with `x ≤ 1` or `y ≤ 1` from `(0,0)`, the others from `(4,4)`), the bad guards see the eight
vertices, and the point `(2,1)` is hidden from both bad guards (parameter `t = 3/4`).
-/

open OMA.S_mo_308750 in
theorem OMA.solution : type_of% @OMA.S_mo_308750.main := by
  intro F
  have hadd0 : ∀ a, F.add a F.zero = a := fun a => (F.add_comm a F.zero).trans (F.zero_add a)
  have hnegadd : ∀ a, F.add (F.neg a) a = F.zero :=
    fun a => (F.add_comm (F.neg a) a).trans (F.add_neg a)
  have hcancel : ∀ a b c, F.add a b = F.add a c → b = c := by
    intro a b c h
    have h2 := congrArg (F.add (F.neg a)) h
    rwa [← F.add_assoc, ← F.add_assoc, hnegadd, F.zero_add, F.zero_add] at h2
  have hmul0 : ∀ a, F.mul a F.zero = F.zero := by
    intro a
    apply hcancel (F.mul a F.zero)
    rw [← F.left_distrib, F.zero_add, hadd0]
  have hmul0' : ∀ a, F.mul F.zero a = F.zero := fun a => (F.mul_comm F.zero a).trans (hmul0 a)
  have hmul1 : ∀ a, F.mul a F.one = a := fun a => (F.mul_comm a F.one).trans (F.one_mul a)
  have hrd : ∀ a b c, F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
    intro a b c
    rw [F.mul_comm (F.add a b) c, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  let _ : CommRing F.carrier :=
    { add := F.add, zero := F.zero, neg := F.neg, mul := F.mul, one := F.one,
      add_assoc := F.add_assoc, zero_add := F.zero_add, add_zero := hadd0,
      add_comm := F.add_comm, neg_add_cancel := hnegadd, mul_assoc := F.mul_assoc,
      one_mul := F.one_mul, mul_one := hmul1, left_distrib := F.left_distrib,
      right_distrib := hrd, zero_mul := hmul0', mul_zero := hmul0, mul_comm := F.mul_comm,
      nsmul := fun n a => Nat.rec F.zero (fun _ r => F.add r a) n,
      zsmul := fun z a => Int.rec (fun n => Nat.rec F.zero (fun _ r => F.add r a) n)
        (fun n => F.neg (Nat.rec F.zero (fun _ r => F.add r a) (n + 1))) z,
      npow := fun n a => Nat.rec F.one (fun _ r => F.mul r a) n }
  let _ : LinearOrder F.carrier :=
    { le := F.le, le_refl := F.le_refl, le_trans := F.le_trans,
      le_antisymm := F.le_antisymm, le_total := F.le_total,
      toDecidableLE := Classical.decRel _ }
  have _ : IsOrderedAddMonoid F.carrier :=
    { add_le_add_left := fun a b h c => by
        rw [add_comm a c, add_comm b c]
        exact F.add_le_add_left a b c h }
  have _ : ZeroLEOneClass F.carrier :=
    { zero_le_one := by
        rcases F.le_total F.zero F.one with h | h
        · exact h
        · have h1 : (0 : F.carrier) ≤ -1 := by
            have h2 := F.add_le_add_left F.one F.zero (F.neg F.one) h
            rw [hnegadd, hadd0] at h2
            exact h2
          have h3 : (0 : F.carrier) ≤ -1 * -1 := F.mul_nonneg _ _ h1 h1
          rwa [neg_mul_neg, one_mul] at h3 }
  have _ : Nontrivial F.carrier := ⟨⟨F.zero, F.one, F.zero_ne_one⟩⟩
  have _ : IsStrictOrderedRing F.carrier := IsStrictOrderedRing.of_mul_pos (fun a b ha hb => by
    refine lt_of_le_of_ne (F.mul_nonneg _ _ ha.le hb.le) (fun h0 => hb.ne' ?_)
    have hinv : a * F.inv a = 1 := F.mul_inv_cancel a ha.ne'
    calc b = a * F.inv a * b := by rw [hinv, one_mul]
      _ = F.inv a * (a * b) := by ring
      _ = 0 := by rw [← h0, mul_zero])
  have hz : F.zero = 0 := rfl
  have ho : F.one = 1 := rfl
  have hofn : ∀ n : ℕ, F.ofNat n = (n : F.carrier) := by
    intro n
    induction n with
    | zero => exact Nat.cast_zero.symm
    | succ n ih => rw [Nat.cast_succ, ← ih]; rfl
  have hof2 : F.ofNat 2 = 2 := by rw [hofn]; norm_num
  have hof3 : F.ofNat 3 = 3 := by rw [hofn]; norm_num
  have hof4 : F.ofNat 4 = 4 := by rw [hofn]; norm_num
  have htl : ∀ a b : F.carrier, F.lt a b ↔ a < b := fun a b => (lt_iff_le_and_ne (a := a) (b := b)).symm
  have hle : ∀ a b : F.carrier, F.le a b ↔ a ≤ b := fun _ _ => Iff.rfl
  have hlerp : ∀ (p q : Pt F) (t : F.carrier),
      lerp F p q t = ⟨(1 - t) * p.x + t * q.x, (1 - t) * p.y + t * q.y⟩ := fun _ _ _ => rfl
  have hext : ∀ (a b c d : F.carrier), a = c → b = d → (⟨a, b⟩ : Pt F) = ⟨c, d⟩ := by
    rintro a b c d rfl rfl
    rfl
  -- (1a) symmetry
  have hsymm : ∀ (P : Pt F → Prop) (p q : Pt F), Sees F P p q → Sees F P q p := by
    intro P p q h t h0 h1
    have h0' : (0 : F.carrier) ≤ t := h0
    have h1' : t ≤ 1 := h1
    have e : lerp F q p t = lerp F p q (1 - t) := by
      simp only [hlerp]
      exact hext _ _ _ _ (by ring) (by ring)
    rw [e]
    exact h (1 - t) (show (0 : F.carrier) ≤ 1 - t by linarith)
      (show 1 - t ≤ (1 : F.carrier) by linarith)
  -- (1b) star-shapedness
  have hvis : ∀ (P : Pt F → Prop) (g q : Pt F), VisRegion F P g q →
      ∀ t : F.carrier, F.le F.zero t → F.le t F.one → VisRegion F P g (lerp F g q t) := by
    intro P g q h t h0 h1 s hs0 hs1
    have h0' : (0 : F.carrier) ≤ t := h0
    have h1' : t ≤ 1 := h1
    have hs0' : (0 : F.carrier) ≤ s := hs0
    have hs1' : s ≤ 1 := hs1
    have e : lerp F g (lerp F g q t) s = lerp F g q (s * t) := by
      simp only [hlerp]
      exact hext _ _ _ _ (by ring) (by ring)
    rw [e]
    exact h (s * t) (mul_nonneg hs0' h0')
      (show s * t ≤ (1 : F.carrier) by nlinarith [mul_le_mul_of_nonneg_left h1' hs0'])
  -- (1c) convex polygons
  have hconvpoly : ∀ H : List (HalfPlane F), IsConvex F (ConvexPoly F H) ∧
      ∀ g : Pt F, ConvexPoly F H g → IsGuardedBy F (ConvexPoly F H) [g] := by
    intro H
    have hc : IsConvex F (ConvexPoly F H) := by
      intro p q hp hq t h0 h1 hh hmem
      have h0' : (0 : F.carrier) ≤ t := h0
      have h1' : t ≤ 1 := h1
      have hp' : hh.a * p.x + hh.b * p.y ≤ hh.c := hp hh hmem
      have hq' : hh.a * q.x + hh.b * q.y ≤ hh.c := hq hh hmem
      show hh.a * ((1 - t) * p.x + t * q.x) + hh.b * ((1 - t) * p.y + t * q.y) ≤ hh.c
      nlinarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr h1'),
        mul_le_mul_of_nonneg_left hq' h0']
    exact ⟨hc, fun g hg q hq => ⟨g, by simp, fun t h0 h1 => hc g q hg hq t h0 h1⟩⟩
  -- (1d) polygons with holes
  have hholes : ∀ (outer : Pt F → Prop) (holes : List (Pt F → Prop)),
      IsConvex F outer →
      ∀ p q : Pt F,
        Sees F (PolyWithHoles F outer holes) p q ↔
          outer p ∧ outer q ∧
          ∀ H, H ∈ holes → ∀ t : F.carrier, F.le F.zero t → F.le t F.one →
            ¬ H (lerp F p q t) := by
    intro outer holes hconv p q
    obtain ⟨px, py⟩ := p
    obtain ⟨qx, qy⟩ := q
    constructor
    · intro h
      have e0 : lerp F ⟨px, py⟩ ⟨qx, qy⟩ 0 = ⟨px, py⟩ := by
        simp only [hlerp]
        exact hext _ _ _ _ (by ring) (by ring)
      have e1 : lerp F ⟨px, py⟩ ⟨qx, qy⟩ 1 = ⟨qx, qy⟩ := by
        simp only [hlerp]
        exact hext _ _ _ _ (by ring) (by ring)
      refine ⟨?_, ?_, fun H hH t h0 h1 => (h t h0 h1).2 H hH⟩
      · have h2 := (h 0 (le_refl (0 : F.carrier)) (zero_le_one : (0 : F.carrier) ≤ 1)).1
        rwa [e0] at h2
      · have h2 := (h 1 (zero_le_one : (0 : F.carrier) ≤ 1) (le_refl (1 : F.carrier))).1
        rwa [e1] at h2
    · rintro ⟨hp, hq, hh⟩ t h0 h1
      exact ⟨hconv _ _ hp hq t h0 h1, fun H hH => hh H hH t h0 h1⟩
  -- (2) the checker
  have hcheck : ∀ (P : Pt F → Prop) (G : List (Pt F)) (cells : List (Cell F))
      (visOracle : Pt F → Pt F → Bool),
      CoversRegion F P cells →
      IsVisUniform F P G cells →
      (∀ g, g ∈ G → ∀ c, c ∈ cells → (visOracle g c.witness = true ↔ Sees F P g c.witness)) →
      (checkGuarding F G cells visOracle = true ↔ IsGuardedBy F P G) := by
    intro P G cells visOracle hcov huni horacle
    constructor
    · intro hc q hq
      obtain ⟨c, hcm, hcq⟩ := hcov.2 q hq
      obtain ⟨g, hg, hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc c hcm)
      exact ⟨g, hg, huni c hcm g hg ((horacle g hg c hcm).mp hv) q hcq⟩
    · intro hG
      apply List.all_eq_true.mpr
      intro c hcm
      obtain ⟨g, hg, hs⟩ := hG c.witness (hcov.1 c hcm)
      exact List.any_eq_true.mpr ⟨g, hg, (horacle g hg c hcm).mpr hs⟩
  -- face counts
  have key : ∀ m : ℕ, 2 * arrMaxFaces m = m * m + m + 2 := by
    intro m
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self m
    have hd : m * (m + 1) / 2 = r := by rw [hr]; omega
    unfold arrMaxFaces
    rw [hd]
    linarith
  have hrec : ∀ L : Nat, arrMaxFaces (L + 1) = arrMaxFaces L + (L + 1) := by
    intro L
    have h1 := key L
    have h2 := key (L + 1)
    linarith
  have hbound : ∀ k n : Nat,
      2 * arrMaxFaces ((k + 1) * n) = ((k + 1) * n) * ((k + 1) * n) + (k + 1) * n + 2 ∧
      arrMaxFaces ((k + 1) * n) ≤ (k + 1) * (k + 1) * n * n + 1 := by
    intro k n
    refine ⟨key _, ?_⟩
    have h1 := key ((k + 1) * n)
    have h2 := Nat.le_mul_self ((k + 1) * n)
    nlinarith
  -- (3) the square with a hole
  have hHS : ∀ X Y : F.carrier, HoleSquare F ⟨X, Y⟩ ↔
      (0 ≤ X ∧ X ≤ 4 ∧ 0 ≤ Y ∧ Y ≤ 4) ∧ ¬ (1 < X ∧ X < 3 ∧ 1 < Y ∧ Y < 3) := by
    intro X Y
    simp only [HoleSquare, PolyWithHoles, List.mem_singleton, forall_eq, HoleSquareOuter,
      HoleSquareHole, htl, hle, hz, ho, hof3, hof4]
  have hseg : ∀ a b c d : F.carrier,
      (∀ t : F.carrier, 0 ≤ t → t ≤ 1 →
        HoleSquare F ⟨(1 - t) * a + t * c, (1 - t) * b + t * d⟩) →
      Sees F (HoleSquare F) ⟨a, b⟩ ⟨c, d⟩ := fun _ _ _ _ h t h0 h1 => h t h0 h1
  have hgood : goodGuards F = [⟨0, 0⟩, ⟨4, 4⟩] := by simp only [goodGuards, hz, hof4]
  have hbad : badGuards F = [⟨0, 2⟩, ⟨4, 2⟩] := by simp only [badGuards, hz, hof2, hof4]
  have hverts : HoleSquareVertices F =
      [⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨4, 4⟩, ⟨1, 1⟩, ⟨1, 3⟩, ⟨3, 1⟩, ⟨3, 3⟩] := by
    simp only [HoleSquareVertices, hz, ho, hof3, hof4]
  have h3a : IsGuardedBy F (HoleSquare F) (goodGuards F) := by
    rw [hgood]
    intro q hq
    obtain ⟨⟨hx0, hx4, hy0, hy4⟩, hn⟩ := (hHS q.x q.y).mp hq
    by_cases hc : q.x ≤ 1 ∨ q.y ≤ 1
    · refine ⟨⟨0, 0⟩, by simp, hseg 0 0 q.x q.y (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩)⟩
      · nlinarith [mul_nonneg h0 hx0]
      · nlinarith [mul_le_mul_of_nonneg_left hx4 h0]
      · nlinarith [mul_nonneg h0 hy0]
      · nlinarith [mul_le_mul_of_nonneg_left hy4 h0]
      · rintro ⟨a1, -, a3, -⟩
        rcases hc with hc | hc
        · nlinarith [mul_le_mul_of_nonneg_left hc h0]
        · nlinarith [mul_le_mul_of_nonneg_left hc h0]
    · rw [not_or, not_le, not_le] at hc
      have hd : 3 ≤ q.x ∨ 3 ≤ q.y := by
        by_contra hd'
        rw [not_or, not_le, not_le] at hd'
        exact hn ⟨hc.1, hd'.1, hc.2, hd'.2⟩
      refine ⟨⟨4, 4⟩, by simp, hseg 4 4 q.x q.y (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩)⟩
      · nlinarith [mul_nonneg h0 hx0]
      · nlinarith [mul_le_mul_of_nonneg_left hx4 h0]
      · nlinarith [mul_nonneg h0 hy0]
      · nlinarith [mul_le_mul_of_nonneg_left hy4 h0]
      · rintro ⟨-, a2, -, a4⟩
        rcases hd with hd | hd
        · nlinarith [mul_le_mul_of_nonneg_left hd h0]
        · nlinarith [mul_le_mul_of_nonneg_left hd h0]
  have h3b : ∀ v, v ∈ HoleSquareVertices F →
      ∃ g, g ∈ badGuards F ∧ Sees F (HoleSquare F) g v := by
    rw [hverts, hbad]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, 2⟩, by simp, hseg _ _ _ _ (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by rintro ⟨a1, -, -, -⟩; linarith⟩)⟩
    · exact ⟨⟨0, 2⟩, by simp, hseg _ _ _ _ (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by rintro ⟨a1, -, -, -⟩; linarith⟩)⟩
    · exact ⟨⟨4, 2⟩, by simp, hseg _ _ _ _ (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by rintro ⟨-, a2, -, -⟩; linarith⟩)⟩
    · exact ⟨⟨4, 2⟩, by simp, hseg _ _ _ _ (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by rintro ⟨-, a2, -, -⟩; linarith⟩)⟩
    · exact ⟨⟨0, 2⟩, by simp, hseg _ _ _ _ (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by rintro ⟨a1, -, -, -⟩; linarith⟩)⟩
    · exact ⟨⟨0, 2⟩, by simp, hseg _ _ _ _ (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by rintro ⟨a1, -, -, -⟩; linarith⟩)⟩
    · exact ⟨⟨4, 2⟩, by simp, hseg _ _ _ _ (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by rintro ⟨-, a2, -, -⟩; linarith⟩)⟩
    · exact ⟨⟨4, 2⟩, by simp, hseg _ _ _ _ (fun t h0 h1 => (hHS _ _).mpr
        ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by rintro ⟨-, a2, -, -⟩; linarith⟩)⟩
  have h3c : ¬ IsGuardedBy F (HoleSquare F) (badGuards F) := by
    rw [hbad]
    intro hG
    have hq : HoleSquare F ⟨2, 1⟩ := (hHS 2 1).mpr
      ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
        by rintro ⟨-, -, h, -⟩; exact lt_irrefl _ h⟩
    have hi : (4 : F.carrier) * F.inv 4 = 1 := F.mul_inv_cancel 4 (by norm_num : (4 : F.carrier) ≠ 0)
    have ht0 : (0 : F.carrier) ≤ 3 * F.inv 4 := by linarith
    have ht1 : 3 * F.inv 4 ≤ (1 : F.carrier) := by linarith
    obtain ⟨g, hg, hs⟩ := hG ⟨2, 1⟩ hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · have h2 := (hHS ((1 - 3 * F.inv 4) * 0 + 3 * F.inv 4 * 2)
        ((1 - 3 * F.inv 4) * 2 + 3 * F.inv 4 * 1)).mp (hs (3 * F.inv 4) ht0 ht1)
      exact h2.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have h2 := (hHS ((1 - 3 * F.inv 4) * 4 + 3 * F.inv 4 * 2)
        ((1 - 3 * F.inv 4) * 2 + 3 * F.inv 4 * 1)).mp (hs (3 * F.inv 4) ht0 ht1)
      exact h2.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨fun P p q => ⟨hsymm P p q, hsymm P q p⟩, hvis, hconvpoly, hholes, hcheck,
    ⟨hrec, hbound⟩, h3a, h3b, h3c⟩
