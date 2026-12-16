import OMAStatements.S_mo_465890
import Mathlib

/-!
Average over each chain. Peeling off the smallest positive coordinate
constructs a preimage. A least coordinate in a chain detects its coefficient
once larger chains are known. Restriction uses extension by zero.
-/

open OMA.S_mo_465890 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_465890.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  case' refine_4 =>
    suffices H : ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P],
        (∃ π : DerivedPoset P → P, IsBarycentricMap π) ∧
        ∀ π : DerivedPoset P → P, IsBarycentricMap π → IsSubdivisionMap π by
      let Q := {s : Finset (Fin 2) // s.Nonempty}
      let a : Q := ⟨{0}, by decide⟩
      let b : Q := ⟨univ, by decide⟩
      let U := {q : Q | q.val = univ}
      obtain ⟨f, hf⟩ := (H Q).1
      refine ⟨f, hf, (H Q).2 f hf, fun h => ?_, ?_⟩
      · exact (show a.val ≠ univ by change ({0} : Finset (Fin 2)) ≠ univ; decide) (h (show a ≤ b from subset_univ _) rfl)
      · rintro ⟨_, e, _⟩
        let c : DerivedPoset Q := ⟨{b}, by simp⟩
        let d : DerivedPoset Q := ⟨{a, b}, by
          have hab : a ≤ b := subset_univ _
          simp [hab]⟩
        have top (s : DerivedPoset Q) (hs : b ∈ s.val) : f s ∈ U :=
          le_antisymm (subset_univ _) ((hf s).2 _ hs)
        let A := {s : DerivedPoset Q // f s ∈ U}
        let x : A := ⟨c, top c (by simp [c])⟩
        let y : A := ⟨d, top d (by simp [d])⟩
        have ne : x ≠ y := by
          intro h
          have ha : a ∈ c.val := by
            rw [show c.val = d.val from congrArg (fun z : A => z.val.val) h]
            simp [d]
          have hn : a ≠ b := fun he => (show ({0} : Finset (Fin 2)) ≠ univ by decide) (congrArg Subtype.val he)
          exact hn (mem_singleton.mp ha)
        let point (z : A) : GeoReal A := ⟨fun t => if z = t then 1 else 0, by
          refine ⟨fun _ => ite_nonneg zero_le_one le_rfl, ?_, ?_⟩
          · rw [sum_eq_single_of_mem z (mem_univ _), if_pos rfl]
            exact fun t _ ht => if_neg (Ne.symm ht)
          intro i j hi hj
          by_cases h : z = i <;> by_cases k : z = j
          · rw [← h, ← k]
            exact Or.inl le_rfl
          · simp [k] at hj
          · simp [h] at hi
          · simp [h] at hi⟩
        have uniq (v : GeoReal {q : Q // q ∈ U}) (q : {q : Q // q ∈ U}) : v.val q = 1 := by
          rw [← v.property.2.1, sum_eq_single_of_mem q (mem_univ _)]
          intro z _ h
          exact (h (Subtype.ext (Subtype.ext (Eq.trans z.property (Eq.symm q.property))))).elim
        have he := e.injective (show e (point x) = e (point y) from
          Subtype.ext (funext fun q => (uniq _ q).trans (uniq _ q).symm))
        have hh := congrArg (fun v : GeoReal A => v.val y) he
        simp [point, ne] at hh
  case refine_1 | refine_4 =>
    intro P _ _ _ _
    have mx (c : DerivedPoset P) : ∃ x ∈ c.val, ∀ y ∈ c.val, y ≤ x := by
      obtain ⟨x, hx, hm⟩ := c.val.exists_maximal c.property.1
      exact ⟨x, hx, fun y hy => (c.property.2 y hy x hx).elim id (hm hy)⟩
    choose p hp hmax using mx
    refine ⟨⟨p, fun c => ⟨hp c, hmax c⟩⟩, ?_⟩
    intro f hf
    refine ⟨fun c d h => (hf d).2 _ (h (hf c).1), ?_⟩
    let D := DerivedPoset P
    let F (u : D → ℝ) (x : P) := ∑ c : D, if x ∈ c.val then u c else 0
    have mass (u : D → ℝ) : ∑ x, F u x = ∑ c : D, (c.val.card : ℝ) * u c := by
      unfold F
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have cp (c : D) : 0 < (c.val.card : ℝ) := by
      exact_mod_cast card_pos.mpr c.property.1
    let W (v : GeoReal D) (c : D) := v.val c / (c.val.card : ℝ)
    have wn (v : GeoReal D) (c : D) : 0 ≤ W v c :=
      div_nonneg (v.property.1 c) (cp c).le
    have wp (v : GeoReal D) (c : D) : 0 < W v c ↔ 0 < v.val c :=
      div_pos_iff_of_pos_right (cp c)
    have pos (v : GeoReal D) (x : P) :
        0 < F (W v) x ↔ ∃ c : D, x ∈ c.val ∧ 0 < v.val c := by
      have nn (c : D) (_ : c ∈ univ) : 0 ≤ if x ∈ c.val then W v c else 0 :=
        ite_nonneg (wn v c) le_rfl
      unfold F
      rw [sum_pos_iff_of_nonneg nn]
      apply exists_congr
      intro c
      by_cases h : x ∈ c.val <;> simp [h, wp]
    let g : GeoReal D → GeoReal P := fun v => ⟨F (W v), by
      refine ⟨fun x => sum_nonneg fun c _ => ite_nonneg (wn v c) le_rfl, ?_, ?_⟩
      · rw [mass, ← v.property.2.1]
        exact sum_congr rfl fun c _ => mul_div_cancel₀ _ (cp c).ne'
      · intro x y hx hy
        obtain ⟨c, hc, hvc⟩ := (pos v x).mp hx
        obtain ⟨d, hd, hvd⟩ := (pos v y).mp hy
        rcases v.property.2.2 c d hvc hvd with h | h
        · exact d.property.2 x (h hc) y hd
        · exact c.property.2 x hc y (h hd)⟩
    have detect (v w : GeoReal D) (he : g v = g w) (a : D)
        (hm : ∀ d : D, a < d → W v d = W w d) : W v a ≤ W w a := by
      by_contra! hlt
      obtain ⟨x, hx, hmin⟩ := exists_min_image a.val (F (W w)) a.property.1
      have sub (d : D) (hd : x ∈ d.val) (hw : 0 < W w d) : a ≤ d := by
        intro y hy
        by_contra hny
        apply (hmin y hy).not_gt
        apply sum_lt_sum
        · intro e _
          by_cases hwe : 0 < W w e
          · by_cases hye : y ∈ e.val
            · have hxe : x ∈ e.val := by
                rcases w.property.2.2 d e ((wp w d).mp hw) ((wp w e).mp hwe) with h | h
                · exact h hd
                · exact (hny (h hye)).elim
              simp [hye, hxe]
            · rw [if_neg hye]
              exact ite_nonneg hwe.le le_rfl
          · have hz := le_antisymm (not_lt.mp hwe) (wn w e)
            simp [hz]
        · exact ⟨d, mem_univ _, by simpa [hd, hny] using hw⟩
      have eq : F (W w) x = F (W v) x := congrArg (fun z : GeoReal P => z.val x) he.symm
      apply eq.not_lt
      apply sum_lt_sum
      · intro d _
        split
        next hd =>
          by_contra h
          have had := sub d hd (lt_of_le_of_lt (wn v d) (not_le.mp h))
          rcases had.eq_or_lt with rfl | hl
          · exact h hlt.le
          · exact h (hm d hl).ge
        next => exact le_rfl
      · exact ⟨a, mem_univ _, by simpa [hx] using hlt⟩
    have inj : Function.Injective g := by
      intro v w he
      suffices W v = W w by
        exact Subtype.ext (funext fun c => (div_left_inj' (cp c).ne').mp (congrFun this c))
      by_contra hn
      obtain ⟨c, hc⟩ := Function.ne_iff.mp hn
      let s := univ.filter (fun d => W v d ≠ W w d)
      obtain ⟨a, ha, hm⟩ := s.exists_maximal ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
      have hh (d : D) (hd : a < d) : W v d = W w d := by
        by_contra h
        exact hd.not_ge (hm (mem_filter.mpr ⟨mem_univ d, h⟩) hd.le)
      exact (mem_filter.mp ha).2 (le_antisymm (detect v w he a hh)
        (detect w v he.symm a fun d h => (hh d h).symm))
    have build (s : Finset P) (r : P → ℝ) (hr : ∀ x, 0 ≤ r x)
        (hs : ∀ x, x ∈ s ↔ 0 < r x) (ht : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) :
        ∃ u : D → ℝ, (∀ c, 0 ≤ u c) ∧ F u = r ∧
          (∀ c, 0 < u c → c.val ⊆ s) ∧ ∀ c d, 0 < u c → 0 < u d → c ≤ d ∨ d ≤ c := by
      induction s using Finset.strongInductionOn generalizing r with
      | _ s ih =>
        by_cases h : s.Nonempty
        · let a : D := ⟨s, h, ht⟩
          obtain ⟨x, hx, hmin⟩ := exists_min_image s r h
          have hp' := (hs x).mp hx
          let t := s.filter fun y => r x < r y
          let z (y : P) := r y - if y ∈ s then r x else 0
          have hts : t ⊂ s := ⟨filter_subset _ _, fun hh =>
            lt_irrefl _ (mem_filter.mp (hh hx)).2⟩
          have hz (y) : 0 ≤ z y := sub_nonneg.mpr (by
            split
            next hy => exact hmin y hy
            next => exact hr y)
          have htz (y) : y ∈ t ↔ 0 < z y := by
            by_cases hy : y ∈ s
            · simp [t, z, hy]
            · simp [t, z, hy, mt (hs y).mpr hy]
          obtain ⟨u, hu, he, hu', hc⟩ :=
            ih t hts z hz htz (fun i hi j hj => ht i (hts.1 hi) j (hts.1 hj))
          let b (c : D) := u c + if a = c then r x else 0
          have cases' (c : D) (hb : 0 < b c) : a = c ∨ 0 < u c := by
            by_cases e : a = c
            · exact Or.inl e
            · exact Or.inr (by simpa [b, e] using hb)
          have sub (c : D) (hc' : 0 < u c) : c ≤ a := (hu' c hc').trans hts.1
          refine ⟨b, fun c => add_nonneg (hu c) (ite_nonneg hp'.le le_rfl), ?_, ?_, ?_⟩
          · funext y
            have eq (c : D) : (if y ∈ c.val then b c else 0) =
                (if y ∈ c.val then u c else 0) + if a = c then (if y ∈ s then r x else 0) else 0 := by
              by_cases e : a = c
              · subst c
                by_cases hy : y ∈ s <;> simp [b, a, hy]
              · simp [b, e]
            unfold F
            simp_rw [eq]
            rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)]
            exact (congrArg (· + if y ∈ s then r x else 0) (congrFun he y)).trans (sub_add_cancel _ _)
          · intro c hb
            rcases cases' c hb with rfl | hh
            · exact Subset.rfl
            · exact sub c hh
          · intro c d hbc hbd
            rcases cases' c hbc with rfl | h1 <;> rcases cases' d hbd with rfl | h2
            · exact Or.inl le_rfl
            · exact Or.inr (sub d h2)
            · exact Or.inl (sub c h1)
            · exact hc c d h1 h2
        · refine ⟨0, fun _ => le_rfl, ?_, by simp, by simp⟩
          funext x
          have e := le_antisymm (not_lt.mp (mt (hs x).mpr (fun hx => h ⟨x, hx⟩))) (hr x)
          simp [F, e]
    have surj : Function.Surjective g := by
      intro r
      let s := univ.filter fun x => 0 < r.val x
      have hs (x) : x ∈ s ↔ 0 < r.val x := by simp [s]
      obtain ⟨u, hu, he, _, hc⟩ := build s r.val r.property.1 hs
        (fun i hi j hj => r.property.2.2 i j ((hs i).mp hi) ((hs j).mp hj))
      let v : GeoReal D := ⟨fun c => c.val.card * u c, fun c => mul_nonneg (cp c).le (hu c),
        (mass u).symm.trans (by rw [he]; exact r.property.2.1),
        fun c d h k => hc c d (pos_of_mul_pos_right h (cp c).le)
          (pos_of_mul_pos_right k (cp d).le)⟩
      have e : W v = u := funext fun c => mul_div_cancel_left₀ _ (cp c).ne'
      exact ⟨v, Subtype.ext (show F (W v) = r.val by rw [e, he])⟩
    have closed : IsClosed (GeoReal D) := by
      unfold GeoReal
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter (isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c))
        (IsClosed.inter (isClosed_eq (continuous_finsetSum _ fun c _ => continuous_apply c)
          continuous_const) (isClosed_iInter fun c => isClosed_iInter fun d => ?_))
      by_cases h : c ≤ d ∨ d ≤ c
      · simp [h]
      · simp only [h, imp_false, not_lt, imp_iff_not_or, Set.ofPred_or]
        exact (isClosed_le (continuous_apply c) continuous_const).union
          (isClosed_le (continuous_apply d) continuous_const)
    have compact : IsCompact (GeoReal D) := by
      apply (isCompact_Icc (a := (0 : D → ℝ)) (b := 1)).of_isClosed_subset closed
      intro v hv
      refine ⟨hv.1, fun c => ?_⟩
      exact (single_le_sum (f := v) (fun d _ => hv.1 d) (mem_univ c)).trans hv.2.1.le
    let _ : CompactSpace (GeoReal D) := isCompact_iff_compactSpace.mp compact
    let e := Equiv.ofBijective g ⟨inj, surj⟩
    have cont : Continuous e := by
      change Continuous (fun v => (⟨F (W v), (g v).property⟩ : GeoReal P))
      apply Continuous.subtype_mk
      refine continuous_pi fun x => continuous_finsetSum _ fun c _ => ?_
      by_cases h : x ∈ c.val
      · simp only [h, if_true, W]
        exact ((continuous_apply c).comp continuous_subtype_val).div_const _
      · simp only [h, if_false]
        exact continuous_const
    refine ⟨cont.homeoOfEquivCompactToT2, ?_⟩
    intro q v
    change _ ↔ ∀ x, 0 < F (W v) x → x ≤ q
    constructor
    · intro h x hx
      obtain ⟨c, hc, hv⟩ := (pos v x).mp hx
      exact ((hf c).2 x hc).trans (h c hv)
    · exact fun h c hc => h _ ((pos v _).mpr ⟨c, (hf c).1, hc⟩)
  case' refine_2 =>
    intro P Q _ _ _ _ _ _ f U _ hsub hi
    obtain ⟨hm, h, hh⟩ := hsub
    have hr : RespectsSubcomplex f U h := by
      intro v
      constructor
      · intro hv y hy
        let s := univ.filter fun x => 0 < v.val x
        by_cases hs : s.Nonempty
        · obtain ⟨x, hx, hmax⟩ := s.exists_maximal hs
          have hp := (mem_filter.mp hx).2
          apply hi _ (hv x hp)
          apply (hh (f x) v).mp _ y hy
          intro z hz
          exact hm ((v.property.2.2 z x hz hp).elim id
            (hmax (mem_filter.mpr ⟨mem_univ _, hz⟩)))
        · have hz : ∑ x, v.val x = 0 := sum_eq_zero fun x _ =>
            le_antisymm (not_lt.mp fun hx => hs ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
              (v.property.1 x)
          exact (one_ne_zero (v.property.2.1.symm.trans hz)).elim
      · intro hv x hx
        let s := univ.filter fun y => 0 < (h v).val y
        by_cases hs : s.Nonempty
        · obtain ⟨y, hy, hmax⟩ := s.exists_maximal hs
          have hp := (mem_filter.mp hy).2
          apply hi _ (hv y hp)
          apply (hh y v).mpr _ x hx
          intro z hz
          exact ((h v).property.2.2 z y hz hp).elim id
            (hmax (mem_filter.mpr ⟨mem_univ _, hz⟩))
        · have hz : ∑ y, (h v).val y = 0 := sum_eq_zero fun y _ =>
            le_antisymm (not_lt.mp fun hy => hs ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩)
              ((h v).property.1 y)
          exact (one_ne_zero ((h v).property.2.1.symm.trans hz)).elim
    revert h
  case' refine_3 =>
    intro P Q _ _ _ _ _ _ f U _ hm
    refine ⟨?_, ?_⟩
    rotate_left
    · rintro ⟨e, he⟩
      let A := {x : P // f x ∈ U}
      let B := {y : Q // y ∈ U}
      let g : GeoReal A ≃ₜ GeoReal B :=
        { toFun := fun v => ⟨fun y => v.val (e.symm y), fun y => v.property.1 _,
            (Equiv.sum_comp e.symm.toEquiv v.val).trans v.property.2.1, by
              intro i j hi hj
              simpa only [e.symm.le_iff_le] using v.property.2.2 (e.symm i) (e.symm j) hi hj⟩
          invFun := fun v => ⟨fun x => v.val (e x), fun x => v.property.1 _,
            (Equiv.sum_comp e.toEquiv v.val).trans v.property.2.1, by
              intro i j hi hj
              simpa only [e.le_iff_le] using v.property.2.2 (e i) (e j) hi hj⟩
          left_inv := fun v => Subtype.ext (funext fun x => congrArg v.val (e.symm_apply_apply x))
          right_inv := fun v => Subtype.ext (funext fun x => congrArg v.val (e.apply_symm_apply x))
          continuous_toFun := by
            apply Continuous.subtype_mk
            apply continuous_pi
            intro y
            exact (continuous_apply (e.symm y)).comp
              (show Continuous (fun v : GeoReal A => v.val) from continuous_subtype_val)
          continuous_invFun := by
            apply Continuous.subtype_mk
            apply continuous_pi
            intro x
            exact (continuous_apply (e x)).comp
              (show Continuous (fun v : GeoReal B => v.val) from continuous_subtype_val) }
      refine ⟨fun _ _ h => hm h, g, ?_⟩
      intro q v
      change _ ↔ ∀ y : B, 0 < v.val (e.symm y) → y ≤ q
      simp_rw [← he]
      constructor
      · intro h y hy
        simpa using h (e.symm y) hy
      · intro h x hx
        exact h (e x) (by rwa [e.symm_apply_apply])
  all_goals
    intro h hh hr
    refine ⟨fun _ _ he => hm he, ?_⟩
    let S := {v : GeoReal P // ∀ x, 0 < v.val x → f x ∈ U}
    let A := {x : P // f x ∈ U}
    let extA (v : GeoReal A) (x : P) := if h : f x ∈ U then v.val ⟨x, h⟩ else 0
    have sumA (w : P → ℝ) (hw : ∀ x, f x ∉ U → w x = 0) : ∑ x : A, w x = ∑ x, w x := by
      rw [← sum_subtype (p := fun x => f x ∈ U) (univ.filter fun x => f x ∈ U) (by simp)]
      exact sum_subset (filter_subset _ _) fun x _ hx => hw x (by simpa using hx)
    have valA (v : GeoReal A) (x : A) : extA v x = v.val x := dif_pos x.property
    have suppA (v : GeoReal A) (x : P) (h : 0 < extA v x) : f x ∈ U := by
      by_contra hn
      simp [extA, hn] at h
    let iA : GeoReal A → S := fun v => ⟨⟨extA v, by
      refine ⟨?_, ?_, ?_⟩
      · intro x
        unfold extA
        split
        next => exact v.property.1 _
        next => exact le_rfl
      · rw [← sumA _ (fun x hx => dif_neg hx)]
        exact (sum_congr rfl fun x _ => valA v x).trans v.property.2.1
      · intro x y hx hy
        exact v.property.2.2 ⟨x, suppA v x hx⟩ ⟨y, suppA v y hy⟩
          (by rw [← valA]; exact hx) (by rw [← valA]; exact hy)⟩, suppA v⟩
    have zeroA (w : S) (x : P) (hx : f x ∉ U) : w.val.val x = 0 :=
      le_antisymm (not_lt.mp (mt (w.property x) hx)) (w.val.property.1 x)
    let eA : GeoReal A ≃ₜ S :=
      { toFun := iA
        invFun := fun w => ⟨fun x => w.val.val x, fun x => w.val.property.1 x,
          (sumA _ (zeroA w)).trans w.val.property.2.1, fun x y => w.val.property.2.2 x y⟩
        left_inv := fun v => Subtype.ext (funext (valA v))
        right_inv := by
          intro w
          apply Subtype.ext
          apply Subtype.ext
          funext x
          change (if _h : f x ∈ U then w.val.val x else 0) = w.val.val x
          split
          next => rfl
          next hx => exact (zeroA w x hx).symm
        continuous_toFun := by
          unfold iA
          apply Continuous.subtype_mk
          apply Continuous.subtype_mk
          refine continuous_pi fun x => ?_
          by_cases h : f x ∈ U
          · simp only [extA, dif_pos h]
            exact (continuous_apply (⟨x, h⟩ : A)).comp
              (show Continuous (fun v : GeoReal A => v.val) from continuous_subtype_val)
          · simp only [extA, dif_neg h]
            exact continuous_const
        continuous_invFun := by
          apply Continuous.subtype_mk
          apply continuous_pi
          intro x
          exact (continuous_apply x.val).comp
            (show Continuous (fun w : S => w.val.val) from
              continuous_subtype_val.comp continuous_subtype_val) }
    let T := {v : GeoReal Q // ∀ x, 0 < v.val x → x ∈ U}
    let B := {x : Q // x ∈ U}
    let extB (v : GeoReal B) (x : Q) := if h : x ∈ U then v.val ⟨x, h⟩ else 0
    have sumB (w : Q → ℝ) (hw : ∀ x, x ∉ U → w x = 0) : ∑ x : B, w x = ∑ x, w x := by
      rw [← sum_subtype (p := fun x => x ∈ U) (univ.filter fun x => x ∈ U) (by simp)]
      exact sum_subset (filter_subset _ _) fun x _ hx => hw x (by simpa using hx)
    have valB (v : GeoReal B) (x : B) : extB v x = v.val x := dif_pos x.property
    have suppB (v : GeoReal B) (x : Q) (h : 0 < extB v x) : x ∈ U := by
      by_contra hn
      simp [extB, hn] at h
    let iB : GeoReal B → T := fun v => ⟨⟨extB v, by
      refine ⟨?_, ?_, ?_⟩
      · intro x
        unfold extB
        split
        next => exact v.property.1 _
        next => exact le_rfl
      · rw [← sumB _ (fun x hx => dif_neg hx)]
        exact (sum_congr rfl fun x _ => valB v x).trans v.property.2.1
      · intro x y hx hy
        exact v.property.2.2 ⟨x, suppB v x hx⟩ ⟨y, suppB v y hy⟩
          (by rw [← valB]; exact hx) (by rw [← valB]; exact hy)⟩, suppB v⟩
    have zeroB (w : T) (x : Q) (hx : x ∉ U) : w.val.val x = 0 :=
      le_antisymm (not_lt.mp (mt (w.property x) hx)) (w.val.property.1 x)
    let eB : GeoReal B ≃ₜ T :=
      { toFun := iB
        invFun := fun w => ⟨fun x => w.val.val x, fun x => w.val.property.1 x,
          (sumB _ (zeroB w)).trans w.val.property.2.1, fun x y => w.val.property.2.2 x y⟩
        left_inv := fun v => Subtype.ext (funext (valB v))
        right_inv := by
          intro w
          apply Subtype.ext
          apply Subtype.ext
          funext x
          change (if _h : x ∈ U then w.val.val x else 0) = w.val.val x
          split
          next => rfl
          next hx => exact (zeroB w x hx).symm
        continuous_toFun := by
          unfold iB
          apply Continuous.subtype_mk
          apply Continuous.subtype_mk
          refine continuous_pi fun x => ?_
          by_cases h : x ∈ U
          · simp only [extB, dif_pos h]
            exact (continuous_apply (⟨x, h⟩ : B)).comp
              (show Continuous (fun v : GeoReal B => v.val) from continuous_subtype_val)
          · simp only [extB, dif_neg h]
            exact continuous_const
        continuous_invFun := by
          apply Continuous.subtype_mk
          apply continuous_pi
          intro x
          exact (continuous_apply x.val).comp
            (show Continuous (fun w : T => w.val.val) from
              continuous_subtype_val.comp continuous_subtype_val) }
    let k : S ≃ₜ T :=
      { toFun := fun v => ⟨h v.val, (hr v.val).mp v.property⟩
        invFun := fun w => ⟨h.symm w.val, (hr _).mpr (by rw [h.apply_symm_apply]; exact w.property)⟩
        left_inv := fun v => Subtype.ext (h.symm_apply_apply _)
        right_inv := fun w => Subtype.ext (h.apply_symm_apply _)
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact h.continuous.comp (show Continuous (fun v : S => v.val) from continuous_subtype_val)
        continuous_invFun := by
          apply Continuous.subtype_mk
          exact h.symm.continuous.comp (show Continuous (fun v : T => v.val) from continuous_subtype_val) }
    refine ⟨(eA.trans k).trans eB.symm, ?_⟩
    intro q v
    change _ ↔ ∀ y : B, 0 < (h (iA v).val).val y.val → y ≤ q
    constructor
    · intro hv y hy
      apply (hh q.val (iA v).val).mp _ y.val hy
      intro x hx
      let z : A := ⟨x, suppA v x hx⟩
      exact hv z (by rw [← valA]; exact hx)
    · intro hw x hx
      apply (hh q.val (iA v).val).mpr _ x.val
      · change 0 < extA v x.val
        rwa [valA]
      · intro y hy
        exact hw ⟨y, (k (iA v)).property y hy⟩ hy
