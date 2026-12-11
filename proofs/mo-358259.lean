import OMAStatements.S_mo_358259
import Mathlib

/-!
The recursive sum `finIntSum` is the Finset sum over `Fin r`. Pointwise
`lineH0 a - lineH1 a = a + 1`, which gives Riemann-Roch `chi = deg + rank`; every other
item is linear arithmetic from this, plus the fact that a sum of nonnegative integers
is zero iff all terms are, and equals one iff exactly one term is one.
-/

open OMA.S_mo_358259 in
theorem OMA.solution : type_of% @OMA.S_mo_358259.main := by
  unfold Part1 Part2 Part3 Part4
  have hsum : ∀ (r : Nat) (f : Fin r → Int), finIntSum r f = ∑ i, f i := by
    intro r
    induction r with
    | zero => intro f; simp [finIntSum]
    | succ r ih =>
      intro f
      exact (congrArg (· + f ⟨r, Nat.lt_succ_self r⟩) (ih _)).trans
        (Fin.sum_univ_castSucc f).symm
  have hpt : ∀ a : Int, lineH0 a - lineH1 a = a + 1 := by
    intro a
    unfold lineH0 lineH1 OMA.S_mo_358259.posPart
    split_ifs <;> omega
  have hchi : ∀ (r : Nat) (E : P1Bundle r), bundleChi E = detDeg E + (r : Int) := by
    intro r E
    show finIntSum r (fun j => lineH0 (E.splits j)) - finIntSum r (fun j => lineH1 (E.splits j))
      = finIntSum r E.splits + (r : Int)
    rw [hsum, hsum, hsum, ← Finset.sum_sub_distrib]
    simp only [hpt]
    rw [Finset.sum_add_distrib]
    simp
  have hline : ∀ x : Int, detDeg (lineBundle x) = x := by
    intro x
    show finIntSum 1 (fun _ => x) = x
    rw [hsum]
    simp
  have hpos : ∀ z : Int, 0 ≤ z → OMA.S_mo_358259.posPart z = z := fun z h => if_pos h
  have hneg : ∀ z : Int, z ≤ 0 → OMA.S_mo_358259.posPart z = 0 := by
    intro z h
    unfold OMA.S_mo_358259.posPart
    split_ifs <;> omega
  have hl0 : ∀ x : Int, bundleH0 (lineBundle x) = OMA.S_mo_358259.posPart (x + 1) := by
    intro x
    show finIntSum 1 (fun _ => OMA.S_mo_358259.posPart (x + 1)) = OMA.S_mo_358259.posPart (x + 1)
    rw [hsum]
    simp
  have hl1 : ∀ x : Int, bundleH1 (lineBundle x) = OMA.S_mo_358259.posPart (-x - 1) := by
    intro x
    show finIntSum 1 (fun _ => OMA.S_mo_358259.posPart (-x - 1)) = OMA.S_mo_358259.posPart (-x - 1)
    rw [hsum]
    simp
  have hl1nn : ∀ a : Int, 0 ≤ lineH1 a := by
    intro a
    unfold lineH1 OMA.S_mo_358259.posPart
    split_ifs <;> omega
  have hl1z : ∀ a : Int, lineH1 a = 0 ↔ -1 ≤ a := by
    intro a
    unfold lineH1 OMA.S_mo_358259.posPart
    split_ifs <;> omega
  have hH1 : ∀ (r : Nat) (E : P1Bundle r), bundleH1 E = 0 ↔ ∀ j : Fin r, -1 ≤ E.splits j := by
    intro r E
    show finIntSum r (fun j => lineH1 (E.splits j)) = 0 ↔ _
    rw [hsum, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hl1nn _)]
    constructor
    · intro h j
      exact (hl1z _).mp (h j (Finset.mem_univ j))
    · intro h j _
      exact (hl1z _).mpr (h j)
  have hH1t : ∀ (r : Nat) (E : P1Bundle r),
      bundleH1 (bundleTwist E (-1)) = 0 ↔ ∀ j : Fin r, 0 ≤ E.splits j := by
    intro r E
    rw [hH1]
    constructor
    · intro h j
      have h' : -1 ≤ E.splits j + -1 := h j
      omega
    · intro h j
      have h' := h j
      show -1 ≤ E.splits j + -1
      omega
  have hpen : ∀ (g p : Nat) (d : Int) (E : P1Bundle (p + 1)),
      IsPencilPushforward g p d E → detDeg E = d - ((g : Int) + (p : Int)) := by
    intro g p d E hE
    have h := hchi _ E
    have hE' : bundleChi E = d + 1 - (g : Int) := hE
    rw [hE'] at h
    omega
  refine ⟨⟨hchi, ?_, ?_, ?_⟩, ⟨hpen, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro r E m
    have hd : detDeg (bundleTwist E m) = detDeg E + (r : Int) * m := by
      show finIntSum r (fun j => E.splits j + m) = finIntSum r E.splits + (r : Int) * m
      rw [hsum, hsum, Finset.sum_add_distrib]
      simp
    refine ⟨hd, ?_⟩
    rw [hchi, hchi, hd]
    ring
  · intro r E E' h
    rw [hchi, hchi] at h
    omega
  · intro g p E0 Ed d h0 hd
    have a := hpen g p 0 E0 h0
    have b := hpen g p d Ed hd
    omega
  · intro g p E0 R h0 hR
    have a := hpen g p 0 E0 h0
    refine ⟨by omega, by omega, by omega⟩
  · intro g p d R E hE hR
    have a := hpen g p d E hE
    have ed : detDeg (detLineBundle E) = detDeg E := hline (detDeg E)
    rw [ed]
    omega
  · intro r E
    have hk : ∀ a : Int, lineH1 a = lineH0 (-a + -2) := by
      intro a
      unfold lineH1 lineH0
      congr 1
      ring
    exact congrArg (finIntSum r) (funext fun j => hk (E.splits j))
  · intro g p d E hE
    have hx := hpen g p d E hE
    have e0 : bundleH0 (detLineBundle E) = OMA.S_mo_358259.posPart (detDeg E + 1) := hl0 (detDeg E)
    have e1 : bundleH1 (detLineBundle E) = OMA.S_mo_358259.posPart (-detDeg E - 1) := hl1 (detDeg E)
    rw [e0, e1, hx]
    exact ⟨fun h => ⟨(hpos _ (by omega)).trans (by ring), hneg _ (by omega)⟩,
      fun h => ⟨hneg _ (by omega), (hpos _ (by omega)).trans (by ring)⟩⟩
  · intro g p d E hE
    have hx := hpen g p d E hE
    have e0 : bundleH0 (detLineBundle E) = OMA.S_mo_358259.posPart (detDeg E + 1) := hl0 (detDeg E)
    have ed : detDeg (detLineBundle E) = detDeg E := hline (detDeg E)
    rw [e0, ed, hx]
    refine ⟨?_, by omega, by omega⟩
    unfold OMA.S_mo_358259.posPart
    split_ifs <;> omega
  · intro r E
    exact ⟨hH1 r E, hH1t r E⟩
  · intro r E h
    have hall : ∀ j, 0 ≤ E.splits j := (hH1t r E).mp h
    have hH : bundleH1 E = 0 := (hH1 r E).mpr (fun j => by have := hall j; omega)
    have hc' : bundleH0 E - bundleH1 E = detDeg E + (r : Int) := hchi r E
    rw [hH] at hc'
    have hd : 0 ≤ detDeg E := by
      show 0 ≤ finIntSum r E.splits
      rw [hsum]
      exact Finset.sum_nonneg (fun j _ => hall j)
    exact ⟨hd, by omega⟩
  · intro g E hE h0
    have a := hpen g 1 0 E hE
    have hd : detDeg E = E.splits 0 + E.splits 1 := by
      show finIntSum 2 E.splits = _
      rw [hsum, Fin.sum_univ_two]
    have h0' : E.splits 0 = 0 := h0
    show E.splits 1 = -((g : Int) + 1)
    omega
  · intro p E h0 h1
    have hge : ∀ j, -1 ≤ E.splits j := (hH1 _ E).mp h1
    have hs : ∑ j, (E.splits j + 1) = 1 := by
      have h0' : bundleH0 E = ∑ j, lineH0 (E.splits j) := hsum _ _
      have hs' : ∑ j, (E.splits j + 1) = ∑ j, lineH0 (E.splits j) :=
        Finset.sum_congr rfl
          (fun j _ => (hpos (E.splits j + 1) (by have := hge j; omega)).symm)
      exact hs'.trans (h0'.symm.trans h0)
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ E.splits i + 1 := by
      by_contra hne
      have hz : ∀ j, E.splits j + 1 = 0 := fun j => by
        have h1' := hge j
        have h2' : ¬ 1 ≤ E.splits j + 1 := fun h => hne ⟨j, h⟩
        omega
      have hzero : ∑ j, (E.splits j + 1) = 0 := Finset.sum_eq_zero (fun j _ => hz j)
      omega
    refine ⟨i, fun j => ?_⟩
    have hsplit : (E.splits i + 1) + ∑ x ∈ Finset.univ.erase i, (E.splits x + 1)
        = ∑ x, (E.splits x + 1) :=
      Finset.add_sum_erase Finset.univ (fun x => E.splits x + 1) (Finset.mem_univ i)
    have hnn : 0 ≤ ∑ x ∈ Finset.univ.erase i, (E.splits x + 1) :=
      Finset.sum_nonneg (fun x _ => by have := hge x; omega)
    have hrest : ∑ x ∈ Finset.univ.erase i, (E.splits x + 1) = 0 := by omega
    have hi1 : E.splits i + 1 = 1 := by omega
    by_cases hji : j = i
    · rw [if_pos hji, hji]
      omega
    · rw [if_neg hji]
      have hj0 : E.splits j + 1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by have := hge x; omega)).mp hrest j
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      omega
