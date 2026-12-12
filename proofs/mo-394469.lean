import OMAStatements.S_mo_394469
import Mathlib

/-!
Part 1: evaluate the polynomial identity at `t = 1` and cancel `Q 1`.
Part 2: componentwise Euclidean division; `w * a ≡ w * (a % d)` modulo `m` because `m ∣ d * w`.
The kernel count reduces (via `m ∣ r * w_i` for all `i` iff `m ∣ r * gcd`) to a one-variable
count of solutions of a linear congruence.
Part 3: generalised fibre count `(m / g) * #{r | m ∣ Σ w_i r_i + c} = [g ∣ c] * Π d_i`, proved by
induction on the list of degrees, with a one-variable lemma: over a range whose length is a
multiple of the period `k = h / gcd(w, h)`, the congruence `h ∣ c + w r` has exactly one
solution per period when `gcd(w, h) ∣ c` (using an inverse in `ZMod k`).
Part 4: kernel evaluation.
-/

open OMA.S_mo_394469 in
theorem OMA.solution : type_of% @OMA.S_mo_394469.main := by
  -- one-variable counting lemma
  have hL : ∀ h w c d : ℕ, 0 < h → h / Nat.gcd w h ∣ d →
      h / Nat.gcd w h * ((List.range d).filter (fun r => decide (h ∣ c + w * r))).length =
        if Nat.gcd w h ∣ c then d else 0 := by
    intro h w c d hh hkd
    obtain ⟨e, he⟩ : ∃ e, e = Nat.gcd w h := ⟨_, rfl⟩
    rw [← he] at hkd ⊢
    have he0 : 0 < e := he ▸ Nat.gcd_pos_of_pos_right w hh
    have heh : e ∣ h := he ▸ Nat.gcd_dvd_right w h
    have hew : e ∣ w := he ▸ Nat.gcd_dvd_left w h
    obtain ⟨k, hk⟩ : ∃ k, k = h / e := ⟨_, rfl⟩
    rw [← hk] at hkd ⊢
    have hek : h = k * e := by rw [hk, Nat.div_mul_cancel heh]
    have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hek; omega)
    obtain ⟨w', hw'⟩ := hew
    have hcop : Nat.Coprime w' k := by
      have := Nat.coprime_div_gcd_div_gcd (m := w) (n := h) (he ▸ he0)
      rw [← he, ← hk, hw', Nat.mul_div_cancel_left _ he0] at this
      exact this
    by_cases hc : e ∣ c
    · rw [if_pos hc]
      obtain ⟨c', hc'⟩ := hc
      obtain ⟨t, ht⟩ := hkd
      have hcond : ∀ r, (h ∣ c + w * r) ↔ k ∣ c' + w' * r := by
        intro r
        rw [hek, hc', hw', show e * c' + e * w' * r = (c' + w' * r) * e by ring]
        exact Nat.mul_dvd_mul_iff_right he0
      have hf : ∀ n, (List.range n).filter (fun r => decide (h ∣ c + w * r)) =
          (List.range n).filter (fun r => decide (k ∣ c' + w' * r)) :=
        fun n => List.filter_congr fun r _ => decide_eq_decide.mpr (hcond r)
      rw [hf, ht]
      have hper : ∀ s r, (k ∣ c' + w' * (k * s + r)) ↔ k ∣ c' + w' * r := by
        intro s r
        rw [show c' + w' * (k * s + r) = (c' + w' * r) + k * (w' * s) by ring]
        exact Nat.dvd_add_left (dvd_mul_right k _)
      have hone : ((List.range k).filter (fun r => decide (k ∣ c' + w' * r))).length = 1 := by
        have hk' : NeZero k := ⟨hk0.ne'⟩
        obtain ⟨x, hxd⟩ : ∃ x : ZMod k, x = -(c' : ZMod k) * (w' : ZMod k)⁻¹ := ⟨_, rfl⟩
        have hinv : (w' : ZMod k) * (w' : ZMod k)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one w' hcop
        have key : ∀ r, r < k → (k ∣ c' + w' * r ↔ r = x.val) := by
          intro r hr
          constructor
          · intro hd
            have h0 := (ZMod.natCast_eq_zero_iff (c' + w' * r) k).mpr hd
            push_cast at h0
            have hx : (r : ZMod k) = x := by
              linear_combination (w' : ZMod k)⁻¹ * h0 - (r : ZMod k) * hinv - hxd
            rw [← hx, ZMod.val_natCast, Nat.mod_eq_of_lt hr]
          · intro hrx
            apply (ZMod.natCast_eq_zero_iff (c' + w' * r) k).mp
            push_cast
            rw [hrx, ZMod.natCast_zmod_val]
            linear_combination (w' : ZMod k) * hxd - (c' : ZMod k) * hinv
        have hfx : (List.range k).filter (fun r => decide (k ∣ c' + w' * r)) =
            (List.range k).filter (· = x.val) :=
          List.filter_congr fun r hr => decide_eq_decide.mpr (key r (List.mem_range.mp hr))
        rw [hfx, List.filter_eq, List.length_replicate]
        exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (ZMod.val_lt x))
      suffices hs : ∀ t, ((List.range (k * t)).filter
          (fun r => decide (k ∣ c' + w' * r))).length = t by rw [hs]
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hfil : (List.range k).filter
            ((fun r => decide (k ∣ c' + w' * r)) ∘ (fun x => k * t + x)) =
            (List.range k).filter (fun r => decide (k ∣ c' + w' * r)) :=
          List.filter_congr fun r _ => decide_eq_decide.mpr (hper t r)
        rw [Nat.mul_succ, List.range_add, List.filter_append, List.length_append, ih,
          List.filter_map, List.length_map, hfil, hone]
    · rw [if_neg hc]
      have hnil : (List.range d).filter (fun r => decide (h ∣ c + w * r)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r _ hd
        apply hc
        have h1 : e ∣ c + w * r := heh.trans (of_decide_eq_true hd)
        have h2 : e ∣ w * r := Dvd.dvd.mul_right ⟨w', hw'⟩ r
        exact (Nat.dvd_add_left h2).mp h1
      rw [hnil, List.length_nil, mul_zero]
  have hgdiv : ∀ m ws, listGcd m ws ∣ m := by
    intro m ws
    induction ws with
    | nil => exact dvd_refl m
    | cons w ws ih => exact (Nat.gcd_dvd_right w _).trans ih
  have hsumite : ∀ (l : List ℕ) (q : ℕ → Prop) [DecidablePred q] (P : ℕ),
      (l.map fun r => if q r then P else 0).sum = P * (l.filter fun r => decide (q r)).length := by
    intro l q _ P
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : q a
      · rw [List.map_cons, List.sum_cons, if_pos ha, ih,
          List.filter_cons_of_pos (by simpa using ha), List.length_cons]
        ring
      · rw [List.map_cons, List.sum_cons, if_neg ha, ih,
          List.filter_cons_of_neg (by simpa using ha), zero_add]
  -- fibre count
  have G : ∀ m, 0 < m → ∀ ds ws, ValidPrimaryDegs m ws ds → ∀ c,
      m / listGcd m ws * ((allTuples ds).filter fun rs => decide (m ∣ weightSum ws rs + c)).length =
        if listGcd m ws ∣ c then listProd ds else 0 := by
    intro m hm ds
    induction ds with
    | nil =>
      intro ws hv c
      cases ws with
      | cons w ws => exact False.elim hv
      | nil =>
        show m / m * (([[]] : List (List ℕ)).filter
          fun rs => decide (m ∣ weightSum [] rs + c)).length = if m ∣ c then 1 else 0
        rw [Nat.div_self hm, one_mul]
        by_cases h : m ∣ c
        · rw [if_pos h, List.filter_cons_of_pos (by simpa [weightSum] using h)]
          rfl
        · rw [if_neg h, List.filter_cons_of_neg (by simpa [weightSum] using h)]
          rfl
    | cons d ds ih =>
      intro ws hv c
      cases ws with
      | nil => exact False.elim hv
      | cons w ws =>
        obtain ⟨hd, hdw, hv'⟩ := hv
        have hg'm := hgdiv m ws
        have hg'0 : 0 < listGcd m ws := Nat.pos_of_dvd_of_pos hg'm hm
        have hcnt : ((allTuples (d :: ds)).filter
            fun rs => decide (m ∣ weightSum (w :: ws) rs + c)).length =
            ((List.range d).map fun r => ((allTuples ds).filter
              fun rs => decide (m ∣ weightSum ws rs + (c + w * r))).length).sum := by
          show (((List.range d).flatMap fun r => (allTuples ds).map fun rs => r :: rs).filter
            _).length = _
          rw [List.filter_flatMap, List.length_flatMap]
          congr 1
          apply List.map_congr_left
          intro r _
          rw [List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro rs _
          show decide (m ∣ w * r + weightSum ws rs + c) =
            decide (m ∣ weightSum ws rs + (c + w * r))
          rw [show w * r + weightSum ws rs + c = weightSum ws rs + (c + w * r) by ring]
        have hsum : m / listGcd m ws * ((List.range d).map fun r => ((allTuples ds).filter
              fun rs => decide (m ∣ weightSum ws rs + (c + w * r))).length).sum =
            listProd ds * ((List.range d).filter
              fun r => decide (listGcd m ws ∣ c + w * r)).length := by
          rw [← List.sum_map_mul_left, ← hsumite]
          congr 1
          apply List.map_congr_left
          intro r _
          exact ih ws hv' (c + w * r)
        obtain ⟨e, he⟩ : ∃ e, e = Nat.gcd w (listGcd m ws) := ⟨_, rfl⟩
        have he0 : 0 < e := he ▸ Nat.gcd_pos_of_pos_right w hg'0
        have heg : e ∣ listGcd m ws := he ▸ Nat.gcd_dvd_right w _
        obtain ⟨a, ha⟩ : e ∣ w := he ▸ Nat.gcd_dvd_left w _
        obtain ⟨b, hb⟩ := heg
        have hb' : listGcd m ws / e = b := by rw [hb, Nat.mul_div_cancel_left _ he0]
        have hcop : Nat.Coprime a b := by
          have := Nat.coprime_div_gcd_div_gcd (m := w) (n := listGcd m ws) (he ▸ he0)
          rw [← he, hb', show w / e = a by rw [ha, Nat.mul_div_cancel_left _ he0]] at this
          exact this
        have hLd : listGcd m ws / e ∣ d := by
          have h1 : listGcd m ws ∣ d * w := hg'm.trans hdw
          have h2 : e * b ∣ e * (d * a) := by
            rw [← hb, show e * (d * a) = d * (e * a) by ring, ← ha]
            exact h1
          have h3 : b ∣ d * a := Nat.dvd_of_mul_dvd_mul_left he0 h2
          rw [hb']
          exact hcop.symm.dvd_of_dvd_mul_right h3
        have hLc := hL (listGcd m ws) w c d hg'0 (he ▸ hLd)
        rw [← he] at hLc
        have hme : m / e = m / listGcd m ws * (listGcd m ws / e) :=
          Nat.div_eq_of_eq_mul_left he0 (by
            rw [mul_assoc, Nat.div_mul_cancel ⟨b, hb⟩, Nat.div_mul_cancel hg'm])
        show m / Nat.gcd w (listGcd m ws) * _ = if Nat.gcd w (listGcd m ws) ∣ c then d * listProd ds else 0
        rw [← he, hcnt, hme, mul_comm (m / listGcd m ws), mul_assoc, hsum, mul_left_comm, hLc]
        by_cases hc : e ∣ c
        · rw [if_pos hc, if_pos hc, mul_comm]
        · rw [if_neg hc, if_neg hc, mul_zero]
  -- Part 2 (a)
  have hdec : ∀ (d : ℕ) (ds : List ℕ) (x : ℕ) (a' : List ℕ), decompTuple (d :: ds) (x :: a') =
      (x / d :: (decompTuple ds a').1, x % d :: (decompTuple ds a').2) := fun _ _ _ _ => rfl
  have P2a : ∀ m, 0 < m → ∀ ds ws, ValidPrimaryDegs m ws ds → ∀ a : List ℕ,
      a.length = ds.length →
      TupleBounded ds (decompTuple ds a).2 ∧
      recombTuple ds (decompTuple ds a).1 (decompTuple ds a).2 = a ∧
      weightSum ws a % m = weightSum ws (decompTuple ds a).2 % m ∧
      ∀ q' r' : List ℕ, q'.length = ds.length → TupleBounded ds r' →
        recombTuple ds q' r' = a → q' = (decompTuple ds a).1 ∧ r' = (decompTuple ds a).2 := by
    intro m hm ds
    induction ds with
    | nil =>
      intro ws hv a ha
      cases ws with
      | cons w ws => exact False.elim hv
      | nil =>
        have ha0 : a = [] := List.eq_nil_of_length_eq_zero ha
        subst ha0
        refine ⟨trivial, rfl, rfl, fun q' r' hq hr _ => ⟨List.eq_nil_of_length_eq_zero hq, ?_⟩⟩
        cases r' with
        | nil => rfl
        | cons r rs => exact False.elim hr
    | cons d ds ih =>
      intro ws hv a ha
      cases ws with
      | nil => exact False.elim hv
      | cons w ws =>
        obtain ⟨hd, hdw, hv'⟩ := hv
        cases a with
        | nil => exact absurd ha (by simp)
        | cons x a' =>
          have ha' : a'.length = ds.length := by simpa using ha
          obtain ⟨hb, hr, hw, hu⟩ := ih ws hv' a' ha'
          rw [hdec]
          refine ⟨⟨Nat.mod_lt x hd, hb⟩, ?_, ?_, ?_⟩
          · show (x / d * d + x % d) :: recombTuple ds _ _ = x :: a'
            rw [Nat.div_add_mod', hr]
          · show (w * x + weightSum ws a') % m = (w * (x % d) + weightSum ws (decompTuple ds a').2) % m
            have hx : w * x % m = w * (x % d) % m := by
              obtain ⟨j, hj⟩ := hdw
              have h1 : w * x = w * (x % d) + m * (j * (x / d)) := by
                have := Nat.mod_add_div x d
                calc w * x = w * (x % d + d * (x / d)) := by rw [this]
                  _ = w * (x % d) + (d * w) * (x / d) := by ring
                  _ = w * (x % d) + m * (j * (x / d)) := by rw [hj]; ring
              rw [h1, Nat.add_mul_mod_self_left]
            exact Nat.ModEq.add hx hw
          · intro q' r' hq hrb hrec
            cases q' with
            | nil => exact absurd hq (by simp)
            | cons q0 q'' =>
              cases r' with
              | nil => exact False.elim hrb
              | cons r0 r'' =>
                obtain ⟨hr0, hrb'⟩ := hrb
                have hrec' : (q0 * d + r0) :: recombTuple ds q'' r'' = x :: a' := hrec
                obtain ⟨h1, h2⟩ := List.cons.inj hrec'
                obtain ⟨hq2, hr2⟩ := hu q'' r'' (by simpa using hq) hrb' h2
                have hq0 : q0 = x / d := by
                  rw [← h1, show q0 * d + r0 = r0 + d * q0 by ring, Nat.add_mul_div_left _ _ hd,
                    Nat.div_eq_of_lt hr0, zero_add]
                have hr0' : r0 = x % d := by
                  rw [← h1, show q0 * d + r0 = r0 + d * q0 by ring, Nat.add_mul_mod_self_left,
                    Nat.mod_eq_of_lt hr0]
                exact ⟨by rw [hq0, hq2], by rw [hr0', hr2]⟩
  -- Part 2 (c)
  have kc : ∀ m, 0 < m → ∀ ws, kernelCount m ws = listGcd m ws := by
    intro m hm ws
    have hall : ∀ (ws' : List ℕ) (r : ℕ),
        (ws'.all fun w => decide (r * w % m = 0)) = true ↔ m ∣ r * listGcd m ws' := by
      intro ws' r
      induction ws' with
      | nil => simp [listGcd]
      | cons w ws' ih =>
        rw [List.all_cons, Bool.and_eq_true, ih, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero]
        show m ∣ r * w ∧ m ∣ r * listGcd m ws' ↔ m ∣ r * Nat.gcd w (listGcd m ws')
        rw [← Nat.gcd_mul_left, Nat.dvd_gcd_iff]
    have hg := hgdiv m ws
    have hg0 : 0 < listGcd m ws := Nat.pos_of_dvd_of_pos hg hm
    have h1 := hL m (listGcd m ws) 0 m hm (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ m))
    rw [Nat.gcd_eq_left hg, if_pos (dvd_zero _)] at h1
    unfold kernelCount
    have hf : (List.range m).filter (fun r => ws.all fun w => decide (r * w % m = 0)) =
        (List.range m).filter (fun r => decide (m ∣ 0 + listGcd m ws * r)) :=
      List.filter_congr fun r _ => by
        rw [Bool.eq_iff_iff, hall, decide_eq_true_eq, zero_add, mul_comm]
    rw [hf]
    have hpos : 0 < m / listGcd m ws := Nat.div_pos (Nat.le_of_dvd hm hg) hg0
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [h1]
    exact (Nat.div_mul_cancel hg).symm
  -- Part 3 pieces
  have P3a : ∀ (m : ℕ) (ws ds : List ℕ), 0 < m → ValidPrimaryDegs m ws ds →
      (m / listGcd m ws) * secondaryCount m ws ds = listProd ds := by
    intro m ws ds hm hv
    have h := G m hm ds ws hv 0
    rw [if_pos (dvd_zero _)] at h
    rw [← h]
    congr 1
    unfold secondaryCount
    congr 1
    apply List.filter_congr
    intro rs _
    rw [add_zero]
    exact decide_eq_decide.mpr Nat.dvd_iff_mod_eq_zero.symm
  have P3b : ∀ (m : ℕ) (ws : List ℕ), 0 < m → ValidPrimaryDegs m ws (minPrimaryDegs m ws) := by
    intro m ws hm
    induction ws with
    | nil => trivial
    | cons w ws ih =>
      show 0 < m / Nat.gcd m w ∧ m ∣ m / Nat.gcd m w * w ∧
        ValidPrimaryDegs m ws (minPrimaryDegs m ws)
      refine ⟨Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m w))
        (Nat.gcd_pos_of_pos_left w hm), ?_, ih⟩
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_right m w
      refine ⟨b, ?_⟩
      calc m / Nat.gcd m w * w = m / Nat.gcd m w * (Nat.gcd m w * b) := by rw [← hb]
        _ = m * b := by rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left m w)]
  have hprodle : ∀ (m : ℕ) (ws : List ℕ), listProd (minPrimaryDegs m ws) ≤ m ^ ws.length := by
    intro m ws
    induction ws with
    | nil => simp [minPrimaryDegs, listProd]
    | cons w ws ih =>
      show m / Nat.gcd m w * listProd (minPrimaryDegs m ws) ≤ m ^ (ws.length + 1)
      rw [pow_succ']
      exact Nat.mul_le_mul (Nat.div_le_self _ _) ih
  have hprodeq : ∀ (m : ℕ) (ws : List ℕ), (∀ w ∈ ws, Nat.gcd m w = 1) →
      listProd (minPrimaryDegs m ws) = m ^ ws.length := by
    intro m ws
    induction ws with
    | nil => intro _; simp [minPrimaryDegs, listProd]
    | cons w ws ih =>
      intro hall
      show m / Nat.gcd m w * listProd (minPrimaryDegs m ws) = m ^ (ws.length + 1)
      rw [hall w (by simp), Nat.div_one, ih (fun x hx => hall x (by simp [hx])), pow_succ']
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Part1
    intro gOrd ds es Q R hQ hid
    have hphi : ∀ d : ℕ, phiEval d 1 = (d : ℤ) := by
      intro d
      induction d with
      | zero => simp [phiEval]
      | succ d ih => rw [phiEval, ih, one_pow, Nat.cast_succ]
    have hprod : ∀ ds, prodPhiEval ds 1 = (listProd ds : ℤ) := by
      intro ds
      induction ds with
      | nil => simp [prodPhiEval, listProd]
      | cons d ds ih => simp [prodPhiEval, listProd, hphi, ih]
    have hsec : ∀ es, secNumEval es 1 = (es.length : ℤ) := by
      intro es
      induction es with
      | nil => simp [secNumEval]
      | cons e es ih => rw [secNumEval, ih, one_pow, List.length_cons]; push_cast; ring
    have h1 := hid 1
    rw [hsec, hprod] at h1
    have h2 : ((gOrd : ℤ) * es.length) * Q 1 = (listProd ds : ℤ) * Q 1 := by
      rw [h1]
      ring
    have h3 := mul_right_cancel₀ hQ h2
    exact_mod_cast h3
  · unfold Part2
    intro m ws ds hm hv
    refine ⟨fun a ha => ?_, kc m hm ws⟩
    obtain ⟨hb, hr, hw, hu⟩ := P2a m hm ds ws hv a ha
    intro p
    exact ⟨hb, hr, Iff.of_eq (congrArg (· = 0) hw), hu⟩
  · unfold Part3
    refine ⟨P3a, P3b, ?_⟩
    intro m ws hm hlen hg1
    have ha := P3a m ws (minPrimaryDegs m ws) hm (P3b m ws hm)
    rw [hg1, Nat.div_one] at ha
    obtain ⟨n', hn'⟩ : ∃ n', ws.length = n' + 1 := ⟨ws.length - 1, by omega⟩
    rw [hn', Nat.add_sub_cancel]
    refine ⟨?_, fun hall => ?_⟩
    · have hle := hprodle m ws
      rw [hn', pow_succ', ← ha] at hle
      exact Nat.le_of_mul_le_mul_left hle hm
    · have heq := hprodeq m ws hall
      rw [hn', pow_succ', ← ha] at heq
      exact Nat.eq_of_mul_eq_mul_left hm heq
  · unfold Part4
    decide +kernel
