import OMAStatements.S_mo_273536
import Mathlib

/-!
Parts 1 and 2 are bilinear algebra on `blockForm`: it only sees the restrictions of its
arguments, and it is homogeneous. For part 2 the vector `z = C x` on `s`, `-(t A) y` off `s`
has pencil value `t A (t² A B - C²)`; conversely a nonzero `z` with nonpositive pencil has
both block variances positive and `(2C)² ≥ t² (A + B)² ≥ 4 t² A B`.
For part 3 the Gram matrix of the design is `2 (diag w + w wᵀ)` because the squares of the
base-four digit entries of a row block sum to `w i`. Then the block forms are explicit, the
weighted Cauchy-Schwarz inequality gives the canonical correlation `ab / ((1+a)(1+b))`, and
`ab (2+a+b)² - (a+b)² (1+a)(1+b) = -(a-b)² (1+a+b)`. Part 4 is an induction on the list.
-/

open OMA.S_mo_273536 in
theorem OMA.solution : type_of% @OMA.S_mo_273536.main := by
  have L23 : ∀ {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y x' y' : Col n) (a b : ℝ),
      (∀ i ∈ s, x' i = a * x i) → (∀ j ∈ t, y' j = b * y j) →
      blockForm G s t x' y' = a * b * blockForm G s t x y := by
    intro n G s t x y x' y' a b hx hy
    unfold blockForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hx i hi, hy j hj]
    ring
  have Lind : ∀ {n : ℕ} (s : Finset (Fin n)) (F : Fin n → ℝ),
      ∑ i, (if i ∈ s then F i else 0) = ∑ i ∈ s, F i := by
    intro n s F
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have L1 : ∀ {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y : Col n),
      blockForm G Finset.univ Finset.univ (fun i => if i ∈ s then x i else 0)
        (fun j => if j ∈ t then y j else 0) = blockForm G s t x y := by
    intro n G s t x y
    unfold blockForm
    calc ∑ i, ∑ j, (if i ∈ s then x i else 0) * G i j * (if j ∈ t then y j else 0)
        = ∑ i, (if i ∈ s then ∑ j ∈ t, x i * G i j * y j else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ s
          · rw [if_pos hi, if_pos hi, ← Lind t]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∈ t
            · rw [if_pos hj, if_pos hj]
            · rw [if_neg hj, if_neg hj, mul_zero]
          · rw [if_neg hi, if_neg hi]
            simp
      _ = ∑ i ∈ s, ∑ j ∈ t, x i * G i j * y j := Lind s _
  have P1 : ∀ {n : ℕ} (G : Gram n) (r : ℝ), (∃ s, reaches G s r) ↔
      ∃ x y : Col n, (∀ i, x i * y i = 0) ∧
        0 < blockForm G Finset.univ Finset.univ x x ∧
        0 < blockForm G Finset.univ Finset.univ y y ∧
        r * (blockForm G Finset.univ Finset.univ x x * blockForm G Finset.univ Finset.univ y y)
          ≤ (blockForm G Finset.univ Finset.univ x y) ^ 2 := by
    intro n G r
    unfold reaches
    constructor
    · rintro ⟨s, x, y, hx, hy, hr⟩
      refine ⟨fun i => if i ∈ s then x i else 0, fun i => if i ∈ sᶜ then y i else 0,
        ?_, ?_, ?_, ?_⟩
      · intro i
        show (if i ∈ s then x i else 0) * (if i ∈ sᶜ then y i else 0) = 0
        by_cases hi : i ∈ s
        · rw [if_neg (fun h => Finset.mem_compl.mp h hi), mul_zero]
        · rw [if_neg hi, zero_mul]
      · rw [L1]
        exact hx
      · rw [L1]
        exact hy
      · rw [L1, L1, L1]
        exact hr
    · rintro ⟨x, y, hxy, hx, hy, hr⟩
      classical
      obtain ⟨s, hs⟩ : ∃ s : Finset (Fin n), s = Finset.univ.filter (fun i => x i ≠ 0) :=
        ⟨_, rfl⟩
      have hmem : ∀ i, i ∈ s ↔ x i ≠ 0 := fun i => by
        rw [hs, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
      have hx' : (fun i => if i ∈ s then x i else 0) = x := by
        funext i
        by_cases hi : i ∈ s
        · rw [if_pos hi]
        · rw [if_neg hi]
          by_contra h0
          exact hi ((hmem i).mpr fun h => h0 h.symm)
      have hy' : (fun i => if i ∈ sᶜ then y i else 0) = y := by
        funext i
        by_cases hi : i ∈ s
        · rw [if_neg (fun h => Finset.mem_compl.mp h hi)]
          exact ((mul_eq_zero.mp (hxy i)).resolve_left ((hmem i).mp hi)).symm
        · rw [if_pos (Finset.mem_compl.mpr hi)]
      have e1 := L1 G s s x x
      have e2 := L1 G sᶜ sᶜ y y
      have e3 := L1 G s sᶜ x y
      rw [hx'] at e1 e3
      rw [hy'] at e2 e3
      refine ⟨s, x, y, ?_, ?_, ?_⟩
      · rw [← e1]
        exact hx
      · rw [← e2]
        exact hy
      · rw [← e1, ← e2, ← e3]
        exact hr
  have P2 : ∀ {n : ℕ} (G : Gram n),
      (∀ z : Col n, z ≠ 0 → 0 < blockForm G Finset.univ Finset.univ z z) →
      ∀ (s : Finset (Fin n)) (t : ℝ), 0 < t →
        (reaches G s (t ^ 2) ↔ ∃ z : Col n, z ≠ 0 ∧ pencil G s t z ≤ 0) := by
    intro n G hpd s t ht
    unfold reaches
    constructor
    · rintro ⟨x, y, hA, hB, hr⟩
      obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = blockForm G s s x x := ⟨_, rfl⟩
      obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = blockForm G sᶜ sᶜ y y := ⟨_, rfl⟩
      obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = blockForm G s sᶜ x y := ⟨_, rfl⟩
      rw [← hAdef] at hA hr
      rw [← hBdef] at hB hr
      rw [← hCdef] at hr
      have hAB : 0 < t ^ 2 * (A * B) := by positivity
      have hC : C ≠ 0 := by
        rintro rfl
        nlinarith [hr, hAB]
      obtain ⟨z, hz⟩ : ∃ z : Col n,
          ∀ i, z i = if i ∈ s then C * x i else (-(t * A)) * y i := ⟨_, fun _ => rfl⟩
      have hzs : ∀ i ∈ s, z i = C * x i := fun i hi => by rw [hz, if_pos hi]
      have hzc : ∀ j ∈ sᶜ, z j = (-(t * A)) * y j := fun j hj => by
        rw [hz, if_neg (Finset.mem_compl.mp hj)]
      have z1 : blockForm G s s z z = C * C * A := by
        have h := L23 G s s x x z z C C hzs hzs
        rw [← hAdef] at h
        exact h
      have z2 : blockForm G sᶜ sᶜ z z = (-(t * A)) * (-(t * A)) * B := by
        have h := L23 G sᶜ sᶜ y y z z (-(t * A)) (-(t * A)) hzc hzc
        rw [← hBdef] at h
        exact h
      have z3 : blockForm G s sᶜ z z = C * (-(t * A)) * C := by
        have h := L23 G s sᶜ x y z z C (-(t * A)) hzs hzc
        rw [← hCdef] at h
        exact h
      refine ⟨z, ?_, ?_⟩
      · rintro rfl
        have h0 := L23 G s s x x (0 : Col n) (0 : Col n) 0 0 (fun i _ => by simp)
          (fun i _ => by simp)
        rw [z1] at h0
        have hpos : 0 < C * C * A := mul_pos (mul_self_pos.mpr hC) hA
        nlinarith [h0, hpos]
      · unfold pencil
        rw [z1, z2, z3]
        nlinarith [mul_nonneg (mul_pos ht hA).le (sub_nonneg.mpr hr)]
    · rintro ⟨z, hz, hp⟩
      unfold pencil at hp
      have nn : ∀ u : Finset (Fin n), 0 ≤ blockForm G u u z z ∧
          (blockForm G u u z z = 0 → ∀ i ∈ u, z i = 0) := by
        intro u
        by_cases h0 : (fun i => if i ∈ u then z i else 0) = (0 : Col n)
        · have hzu : ∀ i ∈ u, z i = 0 := fun i hi => by
            have h1 := congrFun h0 i
            simp only [if_pos hi, Pi.zero_apply] at h1
            exact h1
          have hb : blockForm G u u z z = 0 := by
            have h9 := L23 G u u z z z z 0 0 (fun i hi => by rw [hzu i hi, zero_mul])
              (fun i hi => by rw [hzu i hi, zero_mul])
            rw [h9]
            ring
          exact ⟨hb.ge, fun _ => hzu⟩
        · have hpos := hpd _ h0
          rw [L1] at hpos
          exact ⟨hpos.le, fun h => absurd h hpos.ne'⟩
      obtain ⟨hA0, hA1⟩ := nn s
      obtain ⟨hB0, hB1⟩ := nn sᶜ
      have hzero : (∀ i ∈ s, z i = 0) → (∀ i ∈ sᶜ, z i = 0) → False := fun h1 h2 =>
        hz (funext fun i => by
          by_cases hi : i ∈ s
          · exact h1 i hi
          · exact h2 i (Finset.mem_compl.mpr hi))
      have hApos : 0 < blockForm G s s z z := by
        rcases hA0.eq_or_lt with h | h
        · exfalso
          have hs0 := hA1 h.symm
          have hC0 : blockForm G s sᶜ z z = 0 := by
            have h9 := L23 G s sᶜ z z z z 0 1 (fun i hi => by rw [hs0 i hi, zero_mul])
              (fun j _ => (one_mul _).symm)
            rw [h9]
            ring
          rw [← h, hC0] at hp
          have hBle : blockForm G sᶜ sᶜ z z ≤ 0 := le_of_mul_le_mul_left (by linarith) ht
          exact hzero hs0 (hB1 (le_antisymm hBle hB0))
        · exact h
      have hBpos : 0 < blockForm G sᶜ sᶜ z z := by
        rcases hB0.eq_or_lt with h | h
        · exfalso
          have hc0 := hB1 h.symm
          have hC0 : blockForm G s sᶜ z z = 0 := by
            have h9 := L23 G s sᶜ z z z z 1 0 (fun i _ => (one_mul _).symm)
              (fun j hj => by rw [hc0 j hj, mul_zero])
            rw [h9]
            ring
          rw [← h, hC0] at hp
          have hAle : blockForm G s s z z ≤ 0 := le_of_mul_le_mul_left (by linarith) ht
          exact hzero (hA1 (le_antisymm hAle hA0)) hc0
        · exact h
      refine ⟨z, z, hApos, hBpos, ?_⟩
      generalize blockForm G s s z z = A at hp hA0 ⊢
      generalize blockForm G sᶜ sᶜ z z = B at hp hB0 ⊢
      generalize blockForm G s sᶜ z z = C at hp ⊢
      have h1 : 0 ≤ t * (A + B) := mul_nonneg ht.le (add_nonneg hA0 hB0)
      have h2 := mul_self_le_mul_self h1 (show t * (A + B) ≤ -(2 * C) by linarith)
      nlinarith [h2, mul_nonneg (sq_nonneg t) (sq_nonneg (A - B))]
  have P4gen : ∀ {n : ℕ} (w : Fin n → ℕ) (l : List (Fin n)), l.Nodup → ∀ a : ℕ,
      (a ∈ sumTable w l ↔ ∃ s : Finset (Fin n), (∀ i ∈ s, i ∈ l) ∧ mass w s = a) := by
    intro n w l
    induction l with
    | nil =>
      intro _ a
      show a ∈ ({0} : Finset ℕ) ↔ _
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨∅, by simp, by simp [mass]⟩
      · rintro ⟨s, hs, rfl⟩
        have hse : s = ∅ :=
          Finset.eq_empty_of_forall_notMem (fun i hi => by simpa using hs i hi)
        rw [hse]
        simp [mass]
    | cons i is ih =>
      intro hnd a
      have hnd' := List.nodup_cons.mp hnd
      show a ∈ sumTable w is ∪ (sumTable w is).image (fun b => w i + b) ↔ _
      rw [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | ⟨b, hb, rfl⟩)
        · obtain ⟨s, hs, hsa⟩ := (ih hnd'.2 a).mp h
          exact ⟨s, fun j hj => List.mem_cons.mpr (Or.inr (hs j hj)), hsa⟩
        · obtain ⟨s, hs, hsb⟩ := (ih hnd'.2 b).mp hb
          have his : i ∉ s := fun h => hnd'.1 (hs i h)
          refine ⟨insert i s, fun j hj => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hj with rfl | hj
            · exact List.mem_cons.mpr (Or.inl rfl)
            · exact List.mem_cons.mpr (Or.inr (hs j hj))
          · unfold mass at hsb ⊢
            rw [Finset.sum_insert his, hsb]
      · rintro ⟨s, hs, rfl⟩
        by_cases his : i ∈ s
        · right
          refine ⟨mass w (s.erase i), (ih hnd'.2 _).mpr ⟨s.erase i, fun j hj => ?_, rfl⟩, ?_⟩
          · have hj' := Finset.mem_erase.mp hj
            exact (List.mem_cons.mp (hs j hj'.2)).resolve_left hj'.1
          · unfold mass
            exact Finset.add_sum_erase s w his
        · left
          refine (ih hnd'.2 _).mpr ⟨s, fun j hj => ?_, rfl⟩
          exact (List.mem_cons.mp (hs j hj)).resolve_left (fun h => his (h ▸ hj))
  have P4 : ∀ {n : ℕ} (w : Fin n → ℕ) (a : ℕ),
      a ∈ totals w ↔ ∃ s : Finset (Fin n), mass w s = a := by
    intro n w a
    unfold totals
    rw [P4gen w _ (List.nodup_finRange n) a]
    exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, fun i _ => List.mem_finRange i, h⟩⟩
  have SQ : ∀ (L w : ℕ), w < 4 ^ L →
      ∑ k : Fin L, ∑ r : Fin 3, (squareDigit L w k r) ^ 2 = w := by
    intro L
    induction L with
    | zero =>
      intro w hw
      have hw0 : w = 0 := by simpa using hw
      subst hw0
      simp
    | succ L ih =>
      intro w hw
      rw [Fin.sum_univ_succ]
      have h1 : ∑ r : Fin 3, (squareDigit (L + 1) w 0 r) ^ 2 = w % 4 := by
        have hd : ∀ d : ℕ, d < 4 →
            ∑ r : Fin 3, (if r.val < d then 1 else 0) ^ 2 = d := by decide
        simp only [squareDigit, Fin.cases_zero]
        exact hd (w % 4) (Nat.mod_lt w (by norm_num))
      have h2 : ∑ k : Fin L, ∑ r : Fin 3, (squareDigit (L + 1) w k.succ r) ^ 2
          = 4 * (w / 4) := by
        have h3 := ih (w / 4) (Nat.div_lt_of_lt_mul (by
          rw [pow_succ, mul_comm] at hw
          exact hw))
        rw [← h3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [squareDigit, Fin.cases_succ]
        ring
      rw [h1, h2]
      exact Nat.mod_add_div w 4
  refine ⟨@P1, @P2, ?_, @P4⟩
  intro n L w hw0 hwL
  have hW : ∀ i, 0 < (w i : ℝ) := fun i => Nat.cast_pos.mpr (hw0 i)
  have KG : ∀ i j : Fin n, inputGram (design w L) i j
      = 2 * ((if i = j then (w i : ℝ) else 0) + (w i : ℝ) * (w j : ℝ)) := by
    intro i j
    have hsign : ∀ (b : Bool) (t : Option (Private n L)),
        design w L (b, t) i * design w L (b, t) j
          = (unsignedEntry w L t i : ℝ) * (unsignedEntry w L t j : ℝ) := by
      intro b t
      cases b <;> simp [design, integerEntry]
    have hnone : ((unsignedEntry w L none i : ℤ) : ℝ) * ((unsignedEntry w L none j : ℤ) : ℝ)
        = (w i : ℝ) * (w j : ℝ) := by
      simp [unsignedEntry]
    have hsome : ∑ p : Private n L,
        ((unsignedEntry w L (some p) i : ℤ) : ℝ) * ((unsignedEntry w L (some p) j : ℤ) : ℝ)
        = if i = j then (w i : ℝ) else 0 := by
      simp only [Fintype.sum_prod_type, unsignedEntry]
      rcases eq_or_ne i j with rfl | hij
      · rw [if_pos rfl, Finset.sum_eq_single i]
        · have h := congrArg (Nat.cast : ℕ → ℝ) (SQ L (w i) (hwL i))
          push_cast at h
          simpa [pow_two] using h
        · intro x _ hx
          simp [hx]
        · intro h
          exact absurd (Finset.mem_univ i) h
      · rw [if_neg hij]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun r _ => ?_
        by_cases hx : x = i
        · have hxj : ¬ x = j := fun h => hij (hx.symm.trans h)
          simp [hxj]
        · simp [hx]
    have hopt : ∑ t : Option (Private n L),
        ((unsignedEntry w L t i : ℤ) : ℝ) * ((unsignedEntry w L t j : ℤ) : ℝ)
        = (if i = j then (w i : ℝ) else 0) + (w i : ℝ) * (w j : ℝ) := by
      rw [Fintype.sum_option, hnone, hsome]
      ring
    unfold inputGram
    rw [Fintype.sum_prod_type]
    simp only [hsign]
    rw [Fintype.sum_bool, hopt]
    ring
  have BF : ∀ (s t : Finset (Fin n)) (x y : Col n),
      blockForm (inputGram (design w L)) s t x y
        = 2 * (∑ i ∈ s ∩ t, (w i : ℝ) * x i * y i
          + (∑ i ∈ s, (w i : ℝ) * x i) * (∑ j ∈ t, (w j : ℝ) * y j)) := by
    intro s t x y
    have hdiag : ∑ i ∈ s, ∑ j ∈ t, (if i = j then (w i : ℝ) * x i * y i else 0)
        = ∑ i ∈ s ∩ t, (w i : ℝ) * x i * y i := by
      rw [← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_ite_eq t i (fun _ => (w i : ℝ) * x i * y i)
    have hprod : ∑ i ∈ s, ∑ j ∈ t, ((w i : ℝ) * x i) * ((w j : ℝ) * y j)
        = (∑ i ∈ s, (w i : ℝ) * x i) * (∑ j ∈ t, (w j : ℝ) * y j) :=
      (Finset.sum_mul_sum s t _ _).symm
    unfold blockForm
    calc ∑ i ∈ s, ∑ j ∈ t, x i * inputGram (design w L) i j * y j
        = ∑ i ∈ s, ∑ j ∈ t, (2 * (if i = j then (w i : ℝ) * x i * y i else 0)
            + 2 * (((w i : ℝ) * x i) * ((w j : ℝ) * y j))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [KG]
          by_cases h : i = j
          · subst h
            rw [if_pos rfl, if_pos rfl]
            ring
          · rw [if_neg h, if_neg h]
            ring
      _ = 2 * ∑ i ∈ s, ∑ j ∈ t, (if i = j then (w i : ℝ) * x i * y i else 0)
            + 2 * ∑ i ∈ s, ∑ j ∈ t, ((w i : ℝ) * x i) * ((w j : ℝ) * y j) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (∑ i ∈ s ∩ t, (w i : ℝ) * x i * y i
          + (∑ i ∈ s, (w i : ℝ) * x i) * (∑ j ∈ t, (w j : ℝ) * y j)) := by
          rw [hdiag, hprod]
          ring
  have Bss : ∀ (s : Finset (Fin n)) (x : Col n),
      blockForm (inputGram (design w L)) s s x x
        = 2 * (∑ i ∈ s, (w i : ℝ) * x i * x i + (∑ i ∈ s, (w i : ℝ) * x i) ^ 2) := by
    intro s x
    rw [BF, Finset.inter_self]
    ring
  have Bsc : ∀ (s : Finset (Fin n)) (x y : Col n),
      blockForm (inputGram (design w L)) s sᶜ x y
        = 2 * ((∑ i ∈ s, (w i : ℝ) * x i) * (∑ j ∈ sᶜ, (w j : ℝ) * y j)) := by
    intro s x y
    rw [BF, Finset.inter_compl, Finset.sum_empty, zero_add]
  have hmass : ∀ s : Finset (Fin n), ((mass w s : ℕ) : ℝ) = ∑ i ∈ s, (w i : ℝ) := by
    intro s
    unfold mass
    exact Nat.cast_sum s w
  have hmpos : ∀ s : Finset (Fin n), s.Nonempty → 0 < ((mass w s : ℕ) : ℝ) := by
    intro s hs
    rw [hmass]
    exact Finset.sum_pos (fun i _ => hW i) hs
  have htot : ∀ s : Finset (Fin n), mass w Finset.univ = mass w s + mass w sᶜ := by
    intro s
    unfold mass
    exact (Finset.sum_add_sum_compl s w).symm
  have H1 : ∀ s : Finset (Fin n),
      blockForm (inputGram (design w L)) s s (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        = 2 * (((mass w s : ℕ) : ℝ) + ((mass w s : ℕ) : ℝ) ^ 2) := by
    intro s
    rw [Bss]
    simp only [mul_one]
    rw [← hmass]
  have H2 : ∀ s : Finset (Fin n),
      blockForm (inputGram (design w L)) s sᶜ (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
        = 2 * (((mass w s : ℕ) : ℝ) * ((mass w sᶜ : ℕ) : ℝ)) := by
    intro s
    rw [Bsc]
    simp only [mul_one]
    rw [← hmass, ← hmass]
  have CS : ∀ (s : Finset (Fin n)) (x : Col n), 0 < ∑ i ∈ s, (w i : ℝ) →
      (∑ i ∈ s, (w i : ℝ) * x i) ^ 2
        ≤ (∑ i ∈ s, (w i : ℝ)) * ∑ i ∈ s, (w i : ℝ) * x i * x i := by
    intro s x ha
    obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = ∑ i ∈ s, (w i : ℝ) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ∑ i ∈ s, (w i : ℝ) * x i := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ∑ i ∈ s, (w i : ℝ) * x i * x i := ⟨_, rfl⟩
    have e1 : ∑ i ∈ s, (w i : ℝ) * (a * x i - u) ^ 2
        = ∑ i ∈ s, (a ^ 2 * ((w i : ℝ) * x i * x i) - 2 * a * u * ((w i : ℝ) * x i)
            + u ^ 2 * (w i : ℝ)) :=
      Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ s, (a ^ 2 * ((w i : ℝ) * x i * x i) - 2 * a * u * ((w i : ℝ) * x i)
            + u ^ 2 * (w i : ℝ)) = a ^ 2 * U - 2 * a * u * u + u ^ 2 * a := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, ← hU, ← hu, ← ha_def]
    have hnn : 0 ≤ ∑ i ∈ s, (w i : ℝ) * (a * x i - u) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hW i).le (sq_nonneg _)
    rw [e1, e2] at hnn
    rw [← ha_def] at ha ⊢
    rw [← hu, ← hU]
    exact le_of_mul_le_mul_left (by nlinarith [hnn]) ha
  have A3 : centered (design w L) := by
    intro i
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [design, integerEntry]
  have B3 : nonsingularData (design w L) := by
    intro x hx
    rw [Bss]
    obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have h1 : 0 < ∑ i, (w i : ℝ) * x i * x i :=
      Finset.sum_pos' (fun i _ => by
        rw [mul_assoc]
        exact mul_nonneg (hW i).le (mul_self_nonneg _))
        ⟨i0, Finset.mem_univ i0, by
          rw [mul_assoc]
          exact mul_pos (hW i0) (mul_self_pos.mpr hi0)⟩
    nlinarith [h1, sq_nonneg (∑ i, (w i : ℝ) * x i)]
  have C3 : Fintype.card (Row n L) = 2 * (1 + n * (L * 3)) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, add_comm]
  have D3 : ∀ s : Finset (Fin n), s.Nonempty → sᶜ.Nonempty → ∀ r : ℝ,
      reaches (inputGram (design w L)) s r ↔ r ≤ splitScore (mass w s) (mass w sᶜ) := by
    intro s hs hc r
    have ha := hmpos s hs
    have hb := hmpos sᶜ hc
    unfold splitScore reaches
    rw [le_div_iff₀ (mul_pos (add_pos one_pos ha) (add_pos one_pos hb))]
    constructor
    · rintro ⟨x, y, hx, hy, hr⟩
      rw [Bss] at hx hy
      rw [Bss, Bss, Bsc] at hr
      have cs1 := CS s x (by rw [← hmass]; exact ha)
      have cs2 := CS sᶜ y (by rw [← hmass]; exact hb)
      rw [← hmass] at cs1 cs2
      generalize (∑ i ∈ s, (w i : ℝ) * x i) = u at hx hr cs1
      generalize (∑ i ∈ s, (w i : ℝ) * x i * x i) = U at hx hr cs1
      generalize (∑ i ∈ sᶜ, (w i : ℝ) * y i) = v at hy hr cs2
      generalize (∑ i ∈ sᶜ, (w i : ℝ) * y i * y i) = V at hy hr cs2
      generalize ((mass w s : ℕ) : ℝ) = a at ha cs1 ⊢
      generalize ((mass w sᶜ : ℕ) : ℝ) = b at hb cs2 ⊢
      by_cases hr0 : r ≤ 0
      · have h0 := mul_nonneg (neg_nonneg.mpr hr0)
          (mul_pos (add_pos one_pos ha) (add_pos one_pos hb)).le
        nlinarith [h0, mul_pos ha hb]
      · have hP : 0 < (U + u ^ 2) * (V + v ^ 2) := mul_pos (by linarith) (by linarith)
        have h1 : (1 + a) * u ^ 2 ≤ a * (U + u ^ 2) := by nlinarith [cs1]
        have h2 : (1 + b) * v ^ 2 ≤ b * (V + v ^ 2) := by nlinarith [cs2]
        have h3 : ((1 + a) * u ^ 2) * ((1 + b) * v ^ 2)
            ≤ (a * (U + u ^ 2)) * (b * (V + v ^ 2)) :=
          mul_le_mul h1 h2 (by positivity) (mul_nonneg ha.le (by linarith))
        have h4 : r * ((U + u ^ 2) * (V + v ^ 2)) ≤ u ^ 2 * v ^ 2 := by nlinarith [hr]
        have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1 + a) * (1 + b) by positivity)
        have h5 : r * ((1 + a) * (1 + b)) * ((U + u ^ 2) * (V + v ^ 2))
            ≤ a * b * ((U + u ^ 2) * (V + v ^ 2)) := by nlinarith [h3, h7]
        exact le_of_mul_le_mul_right h5 hP
    · intro hle
      refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
      · rw [H1]
        nlinarith [ha, sq_nonneg ((mass w s : ℕ) : ℝ)]
      · rw [H1]
        nlinarith [hb, sq_nonneg ((mass w sᶜ : ℕ) : ℝ)]
      · rw [H1, H1, H2]
        nlinarith [mul_le_mul_of_nonneg_left hle (mul_pos ha hb).le]
  have E3 : ∀ s : Finset (Fin n),
      reaches (inputGram (design w L)) s (partitionThreshold w) ↔
        s.Nonempty ∧ sᶜ.Nonempty ∧ mass w s = mass w sᶜ := by
    intro s
    by_cases hs : s.Nonempty
    · by_cases hc : sᶜ.Nonempty
      · rw [D3 s hs hc]
        unfold partitionThreshold splitScore
        have hsum : ((mass w Finset.univ : ℕ) : ℝ)
            = ((mass w s : ℕ) : ℝ) + ((mass w sᶜ : ℕ) : ℝ) := by
          rw [htot s]
          push_cast
          rfl
        rw [hsum, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        constructor
        · intro h
          refine ⟨hs, hc, ?_⟩
          have h8 : (((mass w s : ℕ) : ℝ) - ((mass w sᶜ : ℕ) : ℝ)) ^ 2 ≤ 0 := by
            by_contra hcon
            rw [not_le] at hcon
            have h9 := mul_pos hcon
              (show (0 : ℝ) < 1 + (((mass w s : ℕ) : ℝ) + ((mass w sᶜ : ℕ) : ℝ)) by positivity)
            nlinarith [h9, h]
          have hab : ((mass w s : ℕ) : ℝ) = ((mass w sᶜ : ℕ) : ℝ) :=
            sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h8 (sq_nonneg _)))
          exact_mod_cast hab
        · rintro ⟨-, -, hab⟩
          rw [hab]
          exact le_of_eq (by ring)
      · constructor
        · rintro ⟨x, y, -, hy, -⟩
          rw [Finset.not_nonempty_iff_eq_empty.mp hc] at hy
          simp [blockForm] at hy
        · rintro ⟨-, h, -⟩
          exact absurd h hc
    · constructor
      · rintro ⟨x, y, hx, -, -⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hx
        simp [blockForm] at hx
      · rintro ⟨h, -, -⟩
        exact absurd h hs
  have hempty : mass w (∅ : Finset (Fin n)) = 0 := by
    unfold mass
    exact Finset.sum_empty
  refine ⟨A3, B3, C3, D3, E3, ?_⟩
  intro hWpos
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨-, -, heq⟩ := (E3 s).mp hs
    have ht := htot s
    exact ⟨by omega, (P4 w _).mpr ⟨s, by omega⟩⟩
  · rintro ⟨hev, hmem⟩
    obtain ⟨s, hs⟩ := (P4 w _).mp hmem
    have ht := htot s
    refine ⟨s, (E3 s).mpr ⟨?_, ?_, by omega⟩⟩
    · rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [hempty] at hs
      omega
    · rw [Finset.nonempty_iff_ne_empty]
      intro hce
      rw [hce, hempty] at ht
      omega
