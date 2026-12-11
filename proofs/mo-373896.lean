import OMAStatements.S_mo_373896
import Mathlib

/-!
ListPerm is List.Perm and listCount is List.count. The components of a product of a list
are a permutation of the concatenation of the components; when the factors are irreducible
(one component each) a matching lemma, by induction on the list to be cancelled, extracts
matching factors from any containing list. Parts 2 and 3 follow by counting lengths and
dimensions; part 4 is the norm computation in Z[sqrt(-5)].
-/

open OMA.S_mo_373896 in
theorem OMA.solution : type_of% @OMA.S_mo_373896.main := by
  unfold Part1 Part2 Part3 Part4
  have hLP : ∀ (α : Type) (xs ys : List α), ListPerm xs ys ↔ List.Perm xs ys := by
    intro α xs ys
    constructor
    · intro h
      induction h with
      | nil => exact List.Perm.nil
      | cons x _ ih => exact List.Perm.cons x ih
      | swap x y l => exact List.Perm.swap x y l
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    · intro h
      induction h with
      | nil => exact ListPerm.nil
      | cons x _ ih => exact ListPerm.cons x ih
      | swap x y l => exact ListPerm.swap x y l
      | trans _ _ ih1 ih2 => exact ListPerm.trans ih1 ih2
  have hcount : ∀ (α : Type) [DecidableEq α] (x : α) (l : List α),
      listCount x l = l.count x := by
    intro α _ x l
    induction l with
    | nil => rfl
    | cons y ys ih =>
      have e1 : listCount x (y :: ys) = (if y = x then 1 else 0) + listCount x ys := rfl
      have e2 : (y :: ys).count x = ys.count x + if y == x then 1 else 0 := List.count_cons
      rw [e1, e2, ih]
      by_cases h : y = x
      · rw [if_pos h, if_pos (beq_iff_eq.mpr h)]
        omega
      · rw [if_neg h, if_neg (fun hb => h (beq_iff_eq.mp hb))]
        omega
  have hprod : ∀ (I : Type) [DecidableEq I] (S : PPAVSystem I) (As : List S.Obj),
      List.Perm (S.comps (ppavProdList S As)) (As.flatMap S.comps) := by
    intro I _ S As
    induction As with
    | nil => exact List.Perm.of_eq S.comps_triv
    | cons A As ih =>
      rw [List.flatMap_cons]
      exact ((hLP _ _ _).mp (S.comps_prod A (ppavProdList S As))).trans
        (List.Perm.append_left _ ih)
  have hlen : ∀ (I : Type) [DecidableEq I] (S : PPAVSystem I) (l : List S.Obj),
      (∀ A ∈ l, (S.comps A).length = 1) → (l.flatMap S.comps).length = l.length := by
    intro I _ S l
    induction l with
    | nil => intro _; simp
    | cons A l ih =>
      intro h
      rw [List.flatMap_cons, List.length_append, List.length_cons,
        ih (fun B hB => h B (List.mem_cons_of_mem _ hB)), h A List.mem_cons_self]
      omega
  have hm2 : ∀ (I : Type) [DecidableEq I] (S : PPAVSystem I) (Ds : List S.Obj),
      (∀ D ∈ Ds, (S.comps D).length = 1) → ∀ (Cs : List S.Obj),
      (∀ C ∈ Cs, (S.comps C).length = 1) → ∀ L : List I,
      List.Perm (L ++ Ds.flatMap S.comps) (Cs.flatMap S.comps) →
      ∃ R C' : List S.Obj, List.Perm Cs (R ++ C') ∧ List.Forall₂ (ppavIso S) Ds C' ∧
        List.Perm L (R.flatMap S.comps) := by
    intro I _ S Ds
    classical
    induction Ds with
    | nil =>
      intro _ Cs _ L h
      rw [List.flatMap_nil, List.append_nil] at h
      exact ⟨Cs, [], List.Perm.of_eq (List.append_nil Cs).symm, List.Forall₂.nil, h⟩
    | cons d ds ih =>
      intro hD Cs hC L h
      obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp (hD d List.mem_cons_self)
      rw [List.flatMap_cons, hi] at h
      have hmem : i ∈ Cs.flatMap S.comps := h.mem_iff.mp (by simp)
      obtain ⟨b, hb, hib⟩ := List.mem_flatMap.mp hmem
      obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (hC b hb)
      have hij : i = j := by
        rw [hj] at hib
        exact List.mem_singleton.mp hib
      subst hij
      have hperm := List.perm_cons_erase hb
      have h2 := h.trans (hperm.flatMap_right S.comps)
      rw [List.flatMap_cons, hj] at h2
      have h3 : List.Perm (i :: (L ++ ds.flatMap S.comps))
          (i :: (Cs.erase b).flatMap S.comps) := List.perm_middle.symm.trans h2
      obtain ⟨R, C'', hR, hF, hL⟩ := ih (fun D hD' => hD D (List.mem_cons_of_mem _ hD'))
        (Cs.erase b) (fun C hC' => hC C (List.mem_of_mem_erase hC')) L h3.cons_inv
      refine ⟨R, b :: C'', ?_, List.Forall₂.cons ?_ hF, hL⟩
      · exact hperm.trans ((List.Perm.cons b hR).trans List.perm_middle.symm)
      · show ListPerm (S.comps d) (S.comps b)
        rw [hi, hj]
        exact (hLP _ _ _).mpr (List.Perm.refl _)
  have core : ∀ (I : Type) [DecidableEq I] (S : PPAVSystem I) (Y : S.Obj)
      (Ds Cs : List S.Obj), (∀ D ∈ Ds, IsIrredPPAV S D) → (∀ C ∈ Cs, IsIrredPPAV S C) →
      ppavIso S (S.prod Y (ppavProdList S Ds)) (ppavProdList S Cs) →
      ∃ R C' : List S.Obj, List.Perm Cs (R ++ C') ∧ List.Forall₂ (ppavIso S) Ds C' ∧
        List.Perm (S.comps Y) (R.flatMap S.comps) ∧ (∀ C ∈ R, C ∈ Cs) ∧
        R.length = (S.comps Y).length ∧ Cs.length = R.length + Ds.length := by
    intro I _ S Y Ds Cs hD hC h
    have h0 : ListPerm (S.comps (S.prod Y (ppavProdList S Ds)))
        (S.comps (ppavProdList S Cs)) := h
    have h1 : List.Perm (S.comps Y ++ Ds.flatMap S.comps) (Cs.flatMap S.comps) :=
      (List.Perm.append_left (S.comps Y) (hprod I S Ds)).symm.trans
        ((((hLP _ _ _).mp (S.comps_prod Y (ppavProdList S Ds))).symm.trans
          ((hLP _ _ _).mp h0)).trans (hprod I S Cs))
    obtain ⟨R, C', hR, hF, hL⟩ := hm2 I S Ds hD Cs hC _ h1
    have hRC : ∀ C ∈ R, C ∈ Cs := fun C hCR => hR.mem_iff.mpr (List.mem_append_left _ hCR)
    have hRl : R.length = (S.comps Y).length := by
      rw [hL.length_eq, hlen I S R (fun C hCR => hC C (hRC C hCR))]
    have hCl : Cs.length = R.length + Ds.length := by
      rw [hR.length_eq, List.length_append, hF.length_eq]
    exact ⟨R, C', hR, hF, hL, hRC, hRl, hCl⟩
  have hns_app : ∀ l1 l2 : List Nat,
      natListSum (l1 ++ l2) = natListSum l1 + natListSum l2 := by
    intro l1 l2
    induction l1 with
    | nil =>
      show natListSum l2 = 0 + natListSum l2
      omega
    | cons x xs ih =>
      show x + natListSum (xs ++ l2) = x + natListSum xs + natListSum l2
      rw [ih]
      omega
  have hns_perm : ∀ l1 l2 : List Nat, List.Perm l1 l2 → natListSum l1 = natListSum l2 := by
    intro l1 l2 h
    induction h with
    | nil => rfl
    | cons x _ ih =>
      show x + _ = x + _
      rw [ih]
    | swap x y l =>
      show y + (x + natListSum l) = x + (y + natListSum l)
      omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hdimL : ∀ (I : Type) [DecidableEq I] (S : PPAVSystem I) (R : List S.Obj),
      natListSum ((R.flatMap S.comps).map S.compDim) = natListSum (R.map (ppavDim S)) := by
    intro I _ S R
    induction R with
    | nil => simp [natListSum]
    | cons C R ih =>
      rw [List.flatMap_cons, List.map_append, hns_app, ih]
      rfl
  have h31 : ∀ dims : List Nat, (∀ g ∈ dims, 1 ≤ g) → natListSum dims = 5 →
      1 ≤ jacSingLowerBound dims := by
    intro dims _ hs
    rcases dims with _ | ⟨a, _ | ⟨b, t⟩⟩
    · have h0 : (0 : Nat) = 5 := hs
      omega
    · have h5 : a + 0 = 5 := hs
      have ha : a = 5 := by omega
      subst ha
      decide
    · show 1 ≤ natListSum (a :: b :: t) - 2
      omega
  have hmul : ∀ x y : ZSqrtNeg5, zsnNorm (zsnMul x y) = zsnNorm x * zsnNorm y := by
    intro x y
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    show (a * c - 5 * b * d) * (a * c - 5 * b * d) + 5 * (a * d + b * c) * (a * d + b * c) =
      (a * a + 5 * b * b) * (c * c + 5 * d * d)
    ring
  have hnn : ∀ x : ZSqrtNeg5, 0 ≤ zsnNorm x := by
    intro x
    obtain ⟨p, q⟩ := x
    show 0 ≤ p * p + 5 * q * q
    nlinarith [mul_self_nonneg p, mul_self_nonneg q]
  have hno : ∀ x : ZSqrtNeg5, zsnNorm x ≠ 2 ∧ zsnNorm x ≠ 3 := by
    intro x
    obtain ⟨a, b⟩ := x
    have hc : 0 ≤ b * b := mul_self_nonneg b
    have key : ∀ c : Int, 0 ≤ c → a * a + 5 * c ≠ 2 ∧ a * a + 5 * c ≠ 3 := by
      intro c hc
      constructor
      · intro h
        have h1 : a < 2 := by nlinarith
        have h2 : -2 < a := by nlinarith
        interval_cases a <;> omega
      · intro h
        have h1 : a < 2 := by nlinarith
        have h2 : -2 < a := by nlinarith
        interval_cases a <;> omega
    have e : a * a + 5 * b * b = a * a + 5 * (b * b) := by ring
    show a * a + 5 * b * b ≠ 2 ∧ a * a + 5 * b * b ≠ 3
    rw [e]
    exact key _ hc
  have hunit : ∀ x : ZSqrtNeg5, zsnIsUnit x ↔ zsnNorm x = 1 := by
    intro x
    constructor
    · rintro ⟨y, hy⟩
      have hm : zsnNorm x * zsnNorm y = 1 := (hmul x y).symm.trans (congrArg zsnNorm hy)
      exact Int.eq_one_of_mul_eq_one_right (hnn x) hm
    · intro h
      obtain ⟨a, b⟩ := x
      have h' : a * a + 5 * b * b = 1 := h
      refine ⟨⟨a, -b⟩, ?_⟩
      have e1 : a * a - 5 * b * (-b) = 1 := by linear_combination h'
      have e2 : a * (-b) + b * a = 0 := by ring
      show (⟨a * a - 5 * b * (-b), a * (-b) + b * a⟩ : ZSqrtNeg5) = ⟨1, 0⟩
      rw [e1, e2]
  have hirr : ∀ x : ZSqrtNeg5, (zsnNorm x = 4 ∨ zsnNorm x = 9 ∨ zsnNorm x = 6) →
      zsnIsIrred x := by
    intro x hx
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h1 := (hunit x).mp hu
      omega
    · have hm : zsnNorm a * zsnNorm b = zsnNorm x := by rw [← hmul, hab]
      have ha0 := hnn a
      have hb0 := hnn b
      have ha2 := hno a
      have hb2 := hno b
      rw [hunit, hunit]
      have hd : zsnNorm a ∣ zsnNorm x := Dvd.intro _ hm
      have hle : zsnNorm a ≤ zsnNorm x := Int.le_of_dvd (by omega) hd
      have h9 : zsnNorm a ≤ 9 := by omega
      generalize zsnNorm a = m at *
      interval_cases m <;> omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨h31, ?_, ?_⟩, ⟨hmul, hunit, hno, ?_⟩⟩
  · intro α _ xs ys
    rw [hLP, List.perm_iff_count]
    simp only [hcount]
  · intro α _ xs ys zs h
    exact (hLP _ _ _).mpr ((List.perm_append_right_iff zs).mp ((hLP _ _ _).mp h))
  · intro I _ S A B C h
    have h0 : ListPerm (S.comps (S.prod A C)) (S.comps (S.prod B C)) := h
    have h1 := ((hLP _ _ _).mp (S.comps_prod A C)).symm.trans
      (((hLP _ _ _).mp h0).trans ((hLP _ _ _).mp (S.comps_prod B C)))
    show ListPerm (S.comps A) (S.comps B)
    exact (hLP _ _ _).mpr ((List.perm_append_right_iff _).mp h1)
  · intro I _ S As Bs hA hB h
    have h0 : ListPerm (S.comps (ppavProdList S As)) (S.comps (ppavProdList S Bs)) := h
    have h1 : List.Perm ([] ++ As.flatMap S.comps) (Bs.flatMap S.comps) := by
      rw [List.nil_append]
      exact ((hprod I S As).symm.trans ((hLP _ _ _).mp h0)).trans (hprod I S Bs)
    obtain ⟨R, C', hR, hF, hL⟩ := hm2 I S As hA Bs hB [] h1
    have hR0 : R = [] := by
      have hRC : ∀ C ∈ R, C ∈ Bs := fun C hCR => hR.mem_iff.mpr (List.mem_append_left _ hCR)
      have e := hlen I S R (fun C hCR => hB C (hRC C hCR))
      have e2 := hL.length_eq
      rw [e] at e2
      exact List.length_eq_zero_iff.mp e2.symm
    subst hR0
    rw [List.nil_append] at hR
    exact ⟨by rw [hF.length_eq, hR.length_eq], C', (hLP _ _ _).mpr hR, hF⟩
  · intro I _ S Y Ds Cs hD hC h
    obtain ⟨R, C', hR, hF, hL, hRC, hRl, hCl⟩ := core I S Y Ds Cs hD hC h
    refine ⟨by omega, ?_, R, C', (hLP _ _ _).mpr hR, by omega, hF, ?_⟩
    · intro hdim
      have hne : (S.comps Y).length ≠ 0 := by
        intro h0
        have h00 := List.length_eq_zero_iff.mp h0
        have hd' : 1 ≤ natListSum ((S.comps Y).map S.compDim) := hdim
        rw [h00] at hd'
        have hd'' : 1 ≤ (0 : Nat) := hd'
        omega
      omega
    · show ListPerm (S.comps Y) (S.comps (ppavProdList S R))
      exact (hLP _ _ _).mpr (hL.trans (hprod I S R).symm)
  · intro I _ S Y Ds Cs hY hD hC h
    obtain ⟨R, C', hR, hF, hL, hRC, hRl, hCl⟩ := core I S Y Ds Cs hD hC h
    have hY' : (S.comps Y).length = 1 := hY
    obtain ⟨C, hCe⟩ := List.length_eq_one_iff.mp (hRl.trans hY')
    subst hCe
    have hl1 : [C].length = 1 := rfl
    refine ⟨by omega, C, hRC C List.mem_cons_self, ?_⟩
    have e : [C].flatMap S.comps = S.comps C := by simp
    rw [e] at hL
    show ListPerm (S.comps Y) (S.comps C)
    exact (hLP _ _ _).mpr hL
  · intro dims _ hl hs
    rcases dims with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hl
    · simp at hl
    · show 3 ≤ natListSum (a :: b :: t) - 2
      omega
  · intro I _ S Y Ds Cs singDim hD hC hY5 hsing hinv hbound h
    obtain ⟨R, C', hR, hF, hL, hRC, hRl, hCl⟩ := core I S Y Ds Cs hD hC h
    have hiso : ppavIso S Y (ppavProdList S R) :=
      (hLP _ _ _).mpr (hL.trans (hprod I S R).symm)
    have hs := hinv _ _ hiso
    have hb := hbound R (fun C hCR => hC C (hRC C hCR))
    have hsum : natListSum (R.map (ppavDim S)) = 5 := by
      rw [← hdimL I S R, ← hns_perm _ _ (hL.map S.compDim)]
      exact hY5
    have hpos : ∀ g ∈ R.map (ppavDim S), 1 ≤ g := by
      intro g hg
      obtain ⟨C, hCR, rfl⟩ := List.mem_map.mp hg
      have hC1 : (S.comps C).length = 1 := hC C (hRC C hCR)
      obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hC1
      show 1 ≤ natListSum ((S.comps C).map S.compDim)
      rw [hi]
      have hp := S.compDim_pos i
      show 1 ≤ S.compDim i + 0
      omega
    have h1 := h31 _ hpos hsum
    omega
  · show zsnMul ⟨2, 0⟩ ⟨3, 0⟩ = zsnMul ⟨1, 1⟩ ⟨1, -1⟩ ∧ zsnIsIrred ⟨2, 0⟩ ∧
      zsnIsIrred ⟨3, 0⟩ ∧ zsnIsIrred ⟨1, 1⟩ ∧ zsnIsIrred ⟨1, -1⟩ ∧
      ¬ zsnAssoc ⟨2, 0⟩ ⟨1, 1⟩ ∧ ¬ zsnAssoc ⟨2, 0⟩ ⟨1, -1⟩
    refine ⟨by simp [zsnMul], hirr _ (Or.inl (by decide)),
      hirr _ (Or.inr (Or.inl (by decide))), hirr _ (Or.inr (Or.inr (by decide))),
      hirr _ (Or.inr (Or.inr (by decide))), ?_, ?_⟩
    · rintro ⟨⟨p, q⟩, _, h⟩
      have h1 : p * 2 - 5 * q * 0 = 1 := congrArg ZSqrtNeg5.re h
      omega
    · rintro ⟨⟨p, q⟩, _, h⟩
      have h1 : p * 2 - 5 * q * 0 = 1 := congrArg ZSqrtNeg5.re h
      omega
