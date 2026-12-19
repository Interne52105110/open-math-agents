import OMAStatements.S_mo_353169
import Mathlib

/-!
Every part is elementary. (1) `flipAt` is analysed by induction on the depth: it is an
involution, keeps lengths, valid vertices and parent/child pairs. (2) The fixed-point
equations say that the binary quadratic form `c x² + (d - a) x y - b y²` vanishes at three
pairwise independent points; Cramer's rule with the Vandermonde determinant
`∏ (xᵢ yⱼ - xⱼ yᵢ) ≠ 0` kills its coefficients. (3) Induction on the radius, and factorial
estimates. (4a) Ring homomorphisms out of `ℚ` are unique. (4b) All congruences are checked
in `ZMod p`, after rewriting the fold as a `Finset` sum.
-/

open OMA.S_mo_353169 in
theorem OMA.solution : type_of% @OMA.S_mo_353169.main := by
  have hflat : ∀ q : ℕ, ∀ l : List (List ℕ),
      (l.flatMap (fun v => (List.range q).map (fun c => v ++ [c]))).length = l.length * q := by
    intro q l
    induction l with
    | nil => simp
    | cons x xs ihl =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ihl,
        List.length_cons]
      ring
  have hlen : ∀ q R : ℕ, (sphereVerts q (R + 1)).length = (q + 1) * q ^ R := by
    intro q R
    induction R with
    | zero => simp [sphereVerts]
    | succ R ih =>
      show ((sphereVerts q (R + 1)).flatMap
        (fun v => (List.range q).map (fun c => v ++ [c]))).length = (q + 1) * q ^ (R + 1)
      rw [hflat, ih]
      ring
  have hfact : ∀ n, natFact n = n.factorial := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part (1)
    intro q R hq hR
    obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
    have hnil : ∀ j, flipAt j [] = [] := by intro j; cases j <;> rfl
    have hinv : ∀ j v, flipAt j (flipAt j v) = v := by
      intro j
      induction j with
      | zero =>
        intro v
        cases v with
        | nil => rfl
        | cons a r => rcases a with _ | _ | n <;> rfl
      | succ j ih =>
        intro v
        cases v with
        | nil => rfl
        | cons a r =>
          rcases a with _ | n
          · exact congrArg (List.cons 0) (ih r)
          · rfl
    have hlen' : ∀ j v, (flipAt j v).length = v.length := by
      intro j
      induction j with
      | zero =>
        intro v
        cases v with
        | nil => rfl
        | cons a r => rcases a with _ | _ | n <;> rfl
      | succ j ih =>
        intro v
        cases v with
        | nil => rfl
        | cons a r =>
          rcases a with _ | n
          · exact congrArg (· + 1) (ih r)
          · rfl
    have hlt : ∀ j r, (∀ x ∈ r, x < q) → ∀ x ∈ flipAt j r, x < q := by
      intro j
      induction j with
      | zero =>
        intro r hr x hx
        cases r with
        | nil => cases hx
        | cons a r' =>
          rcases a with _ | _ | n
          · change x ∈ 1 :: r' at hx
            rcases List.mem_cons.mp hx with rfl | h
            · omega
            · exact hr x (List.mem_cons_of_mem _ h)
          · change x ∈ 0 :: r' at hx
            rcases List.mem_cons.mp hx with rfl | h
            · omega
            · exact hr x (List.mem_cons_of_mem _ h)
          · exact hr x hx
      | succ j ih =>
        intro r hr x hx
        cases r with
        | nil => cases hx
        | cons a r' =>
          rcases a with _ | n
          · change x ∈ 0 :: flipAt j r' at hx
            rcases List.mem_cons.mp hx with rfl | h
            · omega
            · exact ih r' (fun y hy => hr y (List.mem_cons_of_mem _ hy)) x h
          · exact hr x hx
    have htv : ∀ v, IsTreeVertex q v → IsTreeVertex q (flipAt (k + 1) v) := by
      intro v hv
      cases v with
      | nil => exact hv
      | cons a r =>
        rcases a with _ | n
        · exact ⟨hv.1, hlt k r hv.2⟩
        · exact hv
    have happ : ∀ j u c, ∃ c', flipAt j (u ++ [c]) = flipAt j u ++ [c'] := by
      intro j
      induction j with
      | zero =>
        intro u c
        cases u with
        | nil => rcases c with _ | _ | n <;> exact ⟨_, rfl⟩
        | cons a r => rcases a with _ | _ | n <;> exact ⟨c, rfl⟩
      | succ j ih =>
        intro u c
        cases u with
        | nil =>
          refine ⟨c, ?_⟩
          rcases c with _ | n
          · exact congrArg (List.cons 0) (hnil j)
          · rfl
        | cons a r =>
          rcases a with _ | n
          · obtain ⟨c', hc'⟩ := ih r c
            refine ⟨c', ?_⟩
            show 0 :: flipAt j (r ++ [c]) = 0 :: (flipAt j r ++ [c'])
            rw [hc']
          · exact ⟨c, rfl⟩
    have hchild : ∀ u v, IsChild q u v → IsChild q (flipAt (k + 1) u) (flipAt (k + 1) v) := by
      rintro u v ⟨hu, hv, c, rfl⟩
      obtain ⟨c', hc'⟩ := happ (k + 1) u c
      exact ⟨htv u hu, htv _ hv, c', hc'⟩
    have hfixed : ∀ j v, v.length ≤ j → flipAt j v = v := by
      intro j
      induction j with
      | zero =>
        intro v hv
        cases v with
        | nil => rfl
        | cons a r => simp at hv
      | succ j ih =>
        intro v hv
        cases v with
        | nil => rfl
        | cons a r =>
          rcases a with _ | n
          · exact congrArg (List.cons 0) (ih r (Nat.le_of_succ_le_succ hv))
          · rfl
    have hrep : ∀ j, flipAt j (List.replicate j 0 ++ [0]) = List.replicate j 0 ++ [1] := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg (List.cons 0) ih
    have hz0 : ∀ j (ξ : ℕ → ℕ), allZeroBefore (j + 1) ξ = true → ξ 0 = 0 := by
      intro j
      induction j with
      | zero =>
        intro ξ h
        rw [allZeroBefore, Bool.and_eq_true] at h
        exact of_decide_eq_true h.1
      | succ j ih =>
        intro ξ h
        rw [allZeroBefore, Bool.and_eq_true] at h
        exact ih ξ h.2
    have hall : ∀ j, allZeroBefore j (fun _ => 0) = true := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        exact (congrArg (fun b => decide ((0 : ℕ) = 0) && b) ih).trans rfl
    have hfix : ∀ ξ : ℕ → ℕ, ξ 0 ≠ 0 → flipEnd (k + 1) ξ = ξ :=
      fun ξ h0 => funext fun i => if_neg (fun hc => h0 (hz0 k ξ hc.2))
    have h1 : flipEnd (k + 1) (fun _ => 0) (k + 1) = 1 :=
      (if_pos (show k + 1 = k + 1 ∧ allZeroBefore (k + 1) (fun _ => 0) = true from
        ⟨rfl, hall (k + 1)⟩)).trans (if_pos (show (fun _ : ℕ => (0 : ℕ)) (k + 1) = 0 from rfl))
    refine ⟨hinv (k + 1), fun v => ?_, htv, fun u v => ?_, fun v hv => hfixed (k + 1) v hv,
      ⟨?_, ?_⟩, ?_⟩
    · unfold vertexType
      rw [hlen']
    · constructor
      · rintro (h | h)
        · exact Or.inl (hchild _ _ h)
        · exact Or.inr (hchild _ _ h)
      · rintro (h | h)
        · have := hchild _ _ h
          rw [hinv, hinv] at this
          exact Or.inl this
        · have := hchild _ _ h
          rw [hinv, hinv] at this
          exact Or.inr this
    · show 0 < q + 1 ∧ ∀ x ∈ List.replicate k 0 ++ [0], x < q
      refine ⟨by omega, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with h | h
      · rw [(List.mem_replicate.mp h).2]
        omega
      · rw [List.mem_singleton.mp h]
        omega
    · rw [hrep]
      intro h
      have := List.append_cancel_left h
      simp at this
    · refine ⟨fun _ => 1, fun i => if i = 0 then 2 else 0, fun i => if i = 0 then 1 else 0,
        fun _ => 0, ⟨show 1 < q + 1 by omega, fun i _ => show 1 < q by omega⟩,
        ⟨show 2 < q + 1 by omega,
          fun i hi => (if_neg (show i ≠ 0 by omega)).trans_lt (show 0 < q by omega)⟩,
        ⟨show 1 < q + 1 by omega,
          fun i hi => (if_neg (show i ≠ 0 by omega)).trans_lt (show 0 < q by omega)⟩,
        ⟨show 0 < q + 1 by omega, fun i _ => show 0 < q by omega⟩,
        fun h => absurd (congrFun h 0) (by decide),
        fun h => absurd (congrFun h 1) (by decide),
        fun h => absurd (congrFun h 0) (by decide),
        hfix _ (by decide), hfix _ (by decide), hfix _ (by decide), fun h => ?_⟩
      have := congrFun h (k + 1)
      rw [h1] at this
      exact one_ne_zero this
  · -- Part (2)
    rintro ⟨a, b, c, d⟩ hdet ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨x3, y3⟩ h12 h13 h23 e1 e2 e3
    simp only [P1Eq, pgl2Act, intMat2Det] at *
    have hD : (x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13))
        (sub_ne_zero.mpr h23)
    have hc : c * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
      linear_combination (-(y2 * y3 * (x2 * y3 - x3 * y2))) * e1 +
        (y1 * y3 * (x1 * y3 - x3 * y1)) * e2 + (-(y1 * y2 * (x1 * y2 - x2 * y1))) * e3
    have hda : (d - a) * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
      linear_combination (x2 ^ 2 * y3 ^ 2 - y2 ^ 2 * x3 ^ 2) * e1 +
        (-(x1 ^ 2 * y3 ^ 2 - y1 ^ 2 * x3 ^ 2)) * e2 + (x1 ^ 2 * y2 ^ 2 - y1 ^ 2 * x2 ^ 2) * e3
    have hb : b * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
      linear_combination (x2 * x3 * (x2 * y3 - x3 * y2)) * e1 +
        (-(x1 * x3 * (x1 * y3 - x3 * y1))) * e2 + (x1 * x2 * (x1 * y2 - x2 * y1)) * e3
    have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right hD
    have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right hD
    have hd : d = a := by
      have := (mul_eq_zero.mp hda).resolve_right hD
      linarith
    refine ⟨⟨hb0, hc0, hd.symm, ?_⟩, fun P => ?_⟩
    · intro ha
      apply hdet
      rw [ha, hb0, hc0]
      ring
    · rw [hb0, hc0, hd]
      ring
  · -- Part (3a)
    intro q R
    induction R with
    | zero =>
      intro v
      constructor
      · intro h
        rw [List.mem_singleton.mp h]
        exact ⟨trivial, rfl⟩
      · rintro ⟨-, h⟩
        rw [List.eq_nil_of_length_eq_zero h]
        exact List.mem_singleton_self _
    | succ R ih =>
      cases R with
      | zero =>
        intro v
        show v ∈ (List.range (q + 1)).map (fun a => [a]) ↔ _
        constructor
        · intro h
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
          exact ⟨⟨List.mem_range.mp ha, fun x hx => by cases hx⟩, rfl⟩
        · rintro ⟨hv, hl⟩
          cases v with
          | nil => exact absurd hl (by simp)
          | cons a r =>
            cases r with
            | nil => exact List.mem_map.mpr ⟨a, List.mem_range.mpr hv.1, rfl⟩
            | cons b r => exact absurd hl (by simp)
      | succ R =>
        have hTV : ∀ a rest c, IsTreeVertex q ((a :: rest) ++ [c]) ↔
            IsTreeVertex q (a :: rest) ∧ c < q := by
          intro a rest c
          show (a < q + 1 ∧ ∀ x ∈ rest ++ [c], x < q) ↔ (a < q + 1 ∧ ∀ x ∈ rest, x < q) ∧ c < q
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, fun x hx => h2 x (List.mem_append_left _ hx)⟩,
              h2 c (List.mem_append_right _ (List.mem_singleton_self c))⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, fun x hx => ?_⟩
            rcases List.mem_append.mp hx with hx | hx
            · exact h2 x hx
            · rw [List.mem_singleton.mp hx]
              exact h3
        intro v
        show v ∈ (sphereVerts q (R + 1)).flatMap
          (fun v => (List.range q).map (fun c => v ++ [c])) ↔ _
        rw [List.mem_flatMap]
        simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨u, hu, c, hc, rfl⟩
          obtain ⟨hut, hul⟩ := (ih u).mp hu
          cases u with
          | nil => exact absurd hul (Nat.succ_ne_zero R).symm
          | cons a rest =>
            exact ⟨(hTV a rest c).mpr ⟨hut, hc⟩, by rw [List.length_append, hul]; rfl⟩
        · rintro ⟨hv, hl⟩
          have hne : v ≠ [] := by
            rintro rfl
            simp at hl
          obtain ⟨u, c, rfl⟩ : ∃ u c, v = u ++ [c] :=
            ⟨v.dropLast, v.getLast hne, (List.dropLast_append_getLast hne).symm⟩
          have hul : u.length = R + 1 := by
            rw [List.length_append, List.length_singleton] at hl
            omega
          cases u with
          | nil => exact absurd hul (Nat.succ_ne_zero R).symm
          | cons a rest =>
            obtain ⟨h1, h2⟩ := (hTV a rest c).mp hv
            exact ⟨a :: rest, (ih (a :: rest)).mpr ⟨h1, hul⟩, c, h2, rfl⟩
  · -- Part (3b)
    intro q R hR
    obtain ⟨R, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact hlen q R
  · -- Part (3c)
    intro p R hp hR
    obtain ⟨R, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
    rw [hlen p R]
    have hpow : p ^ 1 ≤ p ^ R := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hpow
    have h3 : 3 < (p + 1) * p ^ R := by nlinarith
    calc p ^ 3 < p ^ ((p + 1) * p ^ R) := Nat.pow_lt_pow_right (by omega) h3
      _ ≤ (natFact p) ^ ((p + 1) * p ^ R) :=
        Nat.pow_le_pow_left (by rw [hfact]; exact Nat.self_le_factorial p) _
  · -- Part (3d)
    intro p hp
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 5 := ⟨p - 5, by omega⟩
    have e : natFact (n + 5 + 1) = (n + 6) * ((n + 5) * natFact (n + 4)) := rfl
    have hs : (n + 5) * (n + 5) - 1 = (n + 4) * (n + 6) := Nat.sub_eq_of_eq_add (by ring)
    have h := Nat.lt_factorial_self (by omega : 3 ≤ n + 4)
    rw [e, hs, hfact]
    calc (n + 5) * ((n + 4) * (n + 6)) = (n + 6) * ((n + 5) * (n + 4)) := by ring
      _ < (n + 6) * ((n + 5) * (n + 4).factorial) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h (by omega)) (by omega)
  · -- Part (4a)
    intro σ h0 h1 hadd hmul x
    let f : ℚ →+* ℚ :=
      { toFun := σ, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd }
    exact RingHom.congr_fun (RingHom.ext_rat f (RingHom.id ℚ)) x
  · -- Part (4b)
    intro p k hp hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hfold : ∀ (n : ℕ) (F : ℕ → ℤ),
        (List.range n).foldl (fun acc i => acc + F i) 0 = ∑ i ∈ Finset.range n, F i := by
      intro n F
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
        rfl
    have hmul : ∀ (f g : ℕ → ℤ) (n : ℕ), ((seriesMul p f g n : ℤ) : ZMod p) =
        ∑ i ∈ Finset.range (n + 1), (f i : ZMod p) * (g (n - i) : ZMod p) := by
      intro f g n
      rw [seriesMul, hfold, ZMod.intCast_mod, Int.cast_sum]
      simp only [Int.cast_mul]
    have hadd : ∀ (f g : ℕ → ℤ) (n : ℕ), ((seriesAdd p f g n : ℤ) : ZMod p) =
        (f n : ZMod p) + (g n : ZMod p) := by
      intro f g n
      rw [seriesAdd, ZMod.intCast_mod, Int.cast_add]
    have hfk : ∀ (c : ℤ) (F : ℕ → ℤ), ((seriesSubst p (m + 2) c F (m + 2) : ℤ) : ZMod p) =
        (F (m + 2) : ZMod p) + (c : ZMod p) * (F 1 : ZMod p) := by
      intro c F
      rw [seriesSubst, if_pos rfl, ZMod.intCast_mod, Int.cast_add, Int.cast_mul]
    have hfne : ∀ (c : ℤ) (F : ℕ → ℤ) (i : ℕ), i ≠ m + 2 →
        ((seriesSubst p (m + 2) c F i : ℤ) : ZMod p) = (F i : ZMod p) := by
      intro c F i hi
      rw [seriesSubst, if_neg hi, ZMod.intCast_mod]
    have split : ∀ F : ℕ → ZMod p, ∑ i ∈ Finset.range (m + 2 + 1), F i =
        F 0 + ∑ i ∈ Finset.range (m + 1), F (i + 1) + F (m + 2) := by
      intro F
      rw [Finset.sum_range_succ' F (m + 2), Finset.sum_range_succ (fun i => F (i + 1)) (m + 1),
        show m + 1 + 1 = m + 2 from rfl]
      ring
    refine ⟨fun f g n _ => ?_, fun f g n hn => ?_, fun f => ⟨fun n _ => ?_, fun n _ => ?_⟩,
      fun f n hn => ?_, fun h => ?_⟩
    · rw [← ZMod.intCast_eq_intCast_iff', hadd]
      by_cases hnk : n = m + 2
      · rw [hnk, hfk, hfk, hfk, hadd, hadd]
        ring
      · rw [hfne _ _ n hnk, hfne _ _ n hnk, hfne _ _ n hnk, hadd]
    · rw [← ZMod.intCast_eq_intCast_iff', hmul]
      by_cases hnk : n = m + 2
      · rw [hnk, hfk, hmul, hmul, split, split, Finset.sum_range_succ _ 1, Finset.sum_range_one]
        have hmid : ∑ i ∈ Finset.range (m + 1),
            ((seriesSubst p (m + 2) 1 f (i + 1) : ℤ) : ZMod p) *
              ((seriesSubst p (m + 2) 1 g (m + 2 - (i + 1)) : ℤ) : ZMod p) =
            ∑ i ∈ Finset.range (m + 1), (f (i + 1) : ZMod p) * (g (m + 2 - (i + 1)) : ZMod p) :=
          Finset.sum_congr rfl (fun i hi => by
            have := Finset.mem_range.mp hi
            rw [hfne 1 f (i + 1) (by omega), hfne 1 g (m + 2 - (i + 1)) (by omega)])
        rw [hmid]
        simp only [Nat.sub_zero, Nat.sub_self]
        rw [hfne 1 f 0 (by omega), hfk 1 g, hfk 1 f, hfne 1 g 0 (by omega)]
        ring
      · rw [hfne _ _ n hnk, hmul]
        apply Finset.sum_congr rfl
        intro i hi
        have := Finset.mem_range.mp hi
        rw [hfne 1 f i (by omega), hfne 1 g (n - i) (by omega)]
    · rw [← ZMod.intCast_eq_intCast_iff']
      by_cases hnk : n = m + 2
      · rw [hnk, hfk, hfk, hfne 1 f 1 (by omega), Int.cast_neg, Int.cast_one]
        ring
      · rw [hfne _ _ n hnk, hfne _ _ n hnk]
    · rw [← ZMod.intCast_eq_intCast_iff']
      by_cases hnk : n = m + 2
      · rw [hnk, hfk, hfk, hfne (-1) f 1 (by omega), Int.cast_neg, Int.cast_one]
        ring
      · rw [hfne _ _ n hnk, hfne _ _ n hnk]
    · rw [← ZMod.intCast_eq_intCast_iff', hfne _ _ n (by omega)]
    · have h2 := h (m + 2) (by omega)
      have hk1 : m + 2 ≠ 1 := by omega
      have e1 : seriesSubst p (m + 2) 1 seriesT (m + 2) = 1 % (p : ℤ) := by
        rw [seriesSubst, if_pos rfl]
        simp [seriesT, hk1]
      have e2 : seriesT (m + 2) = 0 := if_neg hk1
      rw [e1, e2, Int.emod_emod, Int.zero_emod, Int.emod_eq_of_lt (by norm_num) (by omega)] at h2
      exact one_ne_zero h2
