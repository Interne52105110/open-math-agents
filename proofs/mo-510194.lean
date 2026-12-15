import OMAStatements.S_mo_510194
import Mathlib

/-!
Reflect finite prefixes of enumerations and analytic witnesses along diagonal clubs.
On a stationary set of order types, every prefix can be made stationary. A second
reflection then allows a back-and-forth construction below a club of bounds.
-/

open OMA.S_mo_510194 Ordinal Cardinal Set Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_510194.main := by
  classical
  intro hyp
  have hn : Nonempty OmegaOne := nonempty_toType_iff.mpr (omega_pos 1).ne'
  let _ : NoMaxOrder OmegaOne := by
    unfold OmegaOne
    rw [← ord_aleph]
    exact Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  let _ : OrderBot OmegaOne := WellFoundedLT.toOrderBot OmegaOne
  let _ : ConditionallyCompleteLinearOrderBot OmegaOne :=
    WellFoundedLT.conditionallyCompleteLinearOrderBot OmegaOne
  have co : ℵ₀ < Order.cof OmegaOne := by simp [OmegaOne]
  have ct (a : OmegaOne) : (Iio a).Countable := by
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
    simpa [OmegaOne] using Cardinal.mk_Iio_lt a (by simp [OmegaOne])
  have ci (a : OmegaOne) : Countable (Iic a) := by
    obtain ⟨b, hb⟩ := exists_gt a
    exact (ct b).mono (Iic_subset_Iio.mpr hb)
  have tail (d : OmegaOne) : IsClub (Ioi d) := by
    constructor
    · intro s hs hne _ a ha
      obtain ⟨x, hx⟩ := hne
      exact lt_of_lt_of_le (hs hx) (ha.1 hx)
    · intro a
      obtain ⟨b, hb⟩ := exists_gt (max d a)
      exact ⟨b, (le_max_left _ _).trans_lt hb, ((le_max_right _ _).trans_lt hb).le⟩
  let F : Filter OmegaOne :=
    { sets := {s | clubLarge s}
      univ_sets := ⟨univ, Subset.rfl, IsClub.univ⟩
      sets_of_superset := by
        rintro s t ⟨C, hC, hc⟩ h
        exact ⟨C, hC.trans h, hc⟩
      inter_sets := by
        rintro s t ⟨C, hC, hc⟩ ⟨D, hD, hd⟩
        exact ⟨C ∩ D, inter_subset_inter hC hD, hc.inter co.ne' hd⟩ }
  refine ⟨F, fun _ => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · apply Filter.neBot_iff.mpr
    rw [ne_eq, ← Filter.empty_mem_iff_bot]
    rintro ⟨C, hC, hc⟩
    exact (hc.nonempty.mono hC).ne_empty rfl
  · constructor
    intro S hS hs
    have := hS.to_subtype
    choose C sub hc using fun s : S => (show clubLarge s.val from hs s.val s.property)
    exact ⟨⋂ s, C s, fun x hx t ht => sub ⟨t, ht⟩ (mem_iInter.mp hx _),
      IsClub.iInter_of_countable co.ne' hc⟩
  · rintro a ⟨C, hC, hc⟩
    obtain ⟨x, hx, hxa⟩ := (hc.inter co.ne' (tail a)).nonempty
    exact (ne_of_gt hxa) (hC hx)
  have diag (C : OmegaOne → Set OmegaOne) (hc : ∀ i, IsClub (C i)) :
      IsClub {a | ∀ d < a, a ∈ C d} := by
    constructor
    · intro s hs _ _ a ha d hd
      obtain ⟨z, hz, hz', _⟩ := ha.exists_between hd
      apply (hc d).isLUB_mem (t := s ∩ Ioi d) (fun x hx => hs hx.1 d hx.2)
        ⟨z, hz, hz'⟩
      refine ⟨fun _ h => ha.1 h.1, fun b hb => ha.2 fun x hx => ?_⟩
      rcases lt_or_ge d x with h|h
      · exact hb ⟨hx, h⟩
      · exact (h.trans hz'.le).trans (hb ⟨hz, hz'⟩)
    · intro x
      have step (a : OmegaOne) : ∃ b, a < b ∧ ∀ d ≤ a, b ∈ C d := by
        obtain ⟨b, hb, h⟩ := ((tail a).inter co.ne'
          (IsClub.iInter_of_countable co.ne' fun d : Iic a => hc d.val)).nonempty
        exact ⟨b, hb, fun d hd => mem_iInter.mp h ⟨d, hd⟩⟩
      choose f hf hC using step
      let g : ℕ → OmegaOne := Nat.rec x (fun _ y => f y)
      have gm : StrictMono g := strictMono_nat_of_lt_succ fun i => hf (g i)
      have gb : BddAbove (range g) := by
        apply BddAbove.of_not_isCofinal
        intro h
        exact (Order.cof_le h).not_gt (lt_of_le_of_lt
          (le_aleph0_iff_set_countable.mpr (countable_range g)) co)
      have gl := isLUB_csSup (range_nonempty g) gb
      refine ⟨_, ?_, gl.1 (mem_range_self 0)⟩
      intro d hd
      obtain ⟨_, ⟨i, rfl⟩, hi, _⟩ := gl.exists_between hd
      apply (hc d).isLUB_mem (t := range fun n => g (i + n + 1)) _ (range_nonempty _)
      · refine ⟨?_, fun b hb => gl.2 ?_⟩
        · rintro _ ⟨n, rfl⟩
          exact gl.1 ⟨i+n+1, rfl⟩
        · rintro _ ⟨n, rfl⟩
          exact (gm.monotone (show n ≤ i + n + 1 by omega)).trans (hb ⟨n, rfl⟩)
      · rintro _ ⟨n, rfl⟩
        exact hC (g (i+n)) d (hi.le.trans (gm.monotone (Nat.le_add_right i n)))
  intro A
  change clubLarge A ∨ clubLarge Aᶜ
  by_cases ha : IsStationary Aᶜ
  swap
  · obtain ⟨C, hc, h⟩ := not_isStationary_iff.mp ha
    exact Or.inl ⟨C, fun _ hx => Classical.byContradiction fun hn' => disjoint_left.mp h hn' hx, hc⟩
  right
  let S := Aᶜ ∩ Ioi (⊥ : OmegaOne)
  have st : IsStationary S := by
    intro C hc
    obtain ⟨x, hx, hx', hx''⟩ := ha ((tail ⊥).inter co.ne' hc)
    exact ⟨x, ⟨hx, hx'⟩, hx''⟩
  have enum (y : OmegaOne) (hy : y ∈ S) :
      ∃ e : ℕ → OmegaOne, range e = Iio y := by
    obtain ⟨e, he⟩ := (ct y).exists_surjective ⟨⊥, hy.2⟩
    exact ⟨fun i => (e i).val, Set.ext fun b => ⟨by
      rintro ⟨i, rfl⟩
      exact (e i).property, fun hb => by
        obtain ⟨i, hi⟩ := he ⟨b, hb⟩
        exact ⟨i, congrArg Subtype.val hi⟩⟩⟩
  choose! e he using enum
  let code (y : OmegaOne) : Code := fun ij => decide (e y ij.1 < e y ij.2)
  have outside (y : OmegaOne) (hy : y ∈ S) : code y ∈ (codeSet A)ᶜ := by
    rintro ⟨z, hz, g, hg, h⟩
    have same (i j : ℕ) : e y i < e y j ↔ (g i).val < (g j).val :=
      decide_eq_true_iff.symm.trans (h i j)
    have unique (u v : ℕ → OmegaOne) (a : OmegaOne) (hv : range v = Iio a)
        (huv : ∀ i j, u i < u j ↔ v i < v j) : ∀ i, v i ≤ u i := by
      intro i
      induction i using WellFounded.induction (InvImage.wf u wellFounded_lt) with
      | h i ih =>
        by_contra! hlt
        have hi : v i ∈ Iio a := hv ▸ mem_range_self i
        obtain ⟨j, hj⟩ := show u i ∈ range v from hv.symm ▸ hlt.trans hi
        have hij := (huv j i).mpr (hj.trans_lt hlt)
        exact hij.not_ge (hj ▸ ih j hij : u i ≤ u j)
    have gr : range (fun i => (g i).val) = Iio z := by
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact (g i).property
      · intro hb
        obtain ⟨i, hi⟩ := hg ⟨b, hb⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    have eq : e y = fun i => (g i).val := funext fun i =>
      le_antisymm (unique _ _ y (he y hy) (fun j k => (same j k).symm) i)
        (unique _ _ z gr same i)
    have yz : y = z := Iio_injective ((he y hy).symm.trans ((congrArg range eq).trans gr))
    exact hy.1 (yz.symm ▸ hz)
  have an := hyp A
  rw [AnalyticSet] at an
  obtain ⟨f, hf, hr⟩ := an.resolve_left (by
    obtain ⟨y, hy⟩ := st.nonempty
    exact Set.nonempty_iff_ne_empty.mp ⟨_, outside y hy⟩)
  choose! w hw using fun y (hy : y ∈ S) => (show ∃ w, f w = code y by
    change code y ∈ range f
    rw [hr]
    exact outside y hy)
  let U (y : OmegaOne) (i : ℕ) := (e y i, w y i)
  let fiber (B : Set OmegaOne) (n : ℕ) (p : Fin n → OmegaOne × ℕ) :=
    {y | y ∈ B ∧ ∀ i : Fin n, U y i.val = p i}
  have reflectClub (B : Set OmegaOne) :
      ∃ C : Set OmegaOne, IsClub C ∧ ∀ a ∈ C, ∀ d < a, ∀ n (p : Fin n → OmegaOne × ℕ), (∀ i, (p i).1 ≤ d) →
        (a ∈ fiber B n p → IsStationary (fiber B n p)) ∧
        ((fiber B n p ∩ Ioi d).Nonempty → ∃ y ∈ fiber B n p, d < y ∧ y < a) := by
    have localC (d : OmegaOne) : ∃ C : Set OmegaOne, IsClub C ∧ ∀ a ∈ C,
        ∀ n (p : Fin n → OmegaOne × ℕ), (∀ i, (p i).1 ≤ d) →
        (a ∈ fiber B n p → IsStationary (fiber B n p)) ∧
        ((fiber B n p ∩ Ioi d).Nonempty → ∃ y ∈ fiber B n p, d < y ∧ y < a) := by
      let T (n : ℕ) (p : Fin n → Iic d × ℕ) :=
        fiber B n (fun i => ((p i).1.val, (p i).2))
      have aux (t : Set OmegaOne) : ∃ C : Set OmegaOne, IsClub C ∧
          ∀ a ∈ C, (a ∈ t → IsStationary t) ∧
            ((t ∩ Ioi d).Nonempty → ∃ y ∈ t, d < y ∧ y < a) := by
        obtain ⟨D, hd, hh⟩ : ∃ D : Set OmegaOne, IsClub D ∧ ∀ a ∈ D, a ∈ t → IsStationary t := by
          by_cases ht : IsStationary t
          · exact ⟨univ, IsClub.univ, fun _ _ _ => ht⟩
          obtain ⟨D, hd, h⟩ := not_isStationary_iff.mp ht
          exact ⟨D, hd, fun _ h1 h2 => False.elim (disjoint_left.mp h h2 h1)⟩
        by_cases h : (t ∩ Ioi d).Nonempty
        · obtain ⟨y, hy, hy'⟩ := h
          exact ⟨D ∩ Ioi y, hd.inter co.ne' (tail y),
            fun a ha' => ⟨hh a ha'.1, fun _ => ⟨y, hy, hy', ha'.2⟩⟩⟩
        exact ⟨D, hd, fun a ha' => ⟨hh a ha', fun h' => (h h').elim⟩⟩
      choose C hc hC using aux
      have := ci d
      refine ⟨⋂ n, ⋂ p, C (T n p), IsClub.iInter_of_countable co.ne' (fun n =>
        IsClub.iInter_of_countable co.ne' fun p => hc (T n p)), ?_⟩
      intro a ha' n p hp
      let q : Fin n → Iic d × ℕ := fun i => (⟨_, hp i⟩, (p i).2)
      exact hC (T n q) a (mem_iInter.mp (mem_iInter.mp ha' n) q)
    choose C hc hC using localC
    exact ⟨_, diag C hc, fun a h d hd => hC d a (h d hd)⟩
  obtain ⟨C, hc, hC⟩ := reflectClub S
  let B := S ∩ C
  obtain ⟨D, hd, hD⟩ := reflectClub B
  obtain ⟨y₀, hy₀, hyC⟩ := st hc
  refine ⟨D ∩ Ioi y₀, ?_, hd.inter co.ne' (tail y₀)⟩
  intro a ha'
  obtain ⟨b, hb⟩ := (ct a).exists_surjective ⟨y₀, ha'.2⟩
  let Y := B ∩ Iio a
  have move (y : Y) (n i : ℕ) : ∃ z : Y, ∃ m : ℕ, n < m ∧
      (∀ j < n, U z j = U y j) ∧ ∃ k < m, e z k = (b i).val := by
    have low (j : ℕ) : e y j < y.val := by
      change e y j ∈ Iio y.val
      rw [← he y y.property.1.1]
      exact mem_range_self j
    have bound (k : ℕ) : ∃ d < y.val, ∀ j < k, e y j ≤ d := by
      induction k with
      | zero => exact ⟨⊥, y.property.1.1.2, by simp⟩
      | succ k ih =>
        obtain ⟨d, hd', h⟩ := ih
        refine ⟨max d (e y k), max_lt hd' (low k), fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
        · exact (h j hj).trans (le_max_left _ _)
        · exact le_max_right _ _
    obtain ⟨d, hd', h⟩ := bound n
    let p : Fin n → OmegaOne × ℕ := fun j => U y j.val
    have stat := (hC y y.property.1.2 d hd' n p (fun j => h j j.isLt)).1
      ⟨y.property.1.1, fun _ => rfl⟩
    let r := max y.val (b i).val
    obtain ⟨x, ⟨hx, hx'⟩, hxc, hxr⟩ := stat (hc.inter co.ne' (tail r))
    obtain ⟨z, ⟨hz, hz'⟩, hrz, hza⟩ :=
      (hD a ha'.1 r (max_lt y.property.2 (b i).property) n p
        (fun j => (low j).le.trans (le_max_left _ _))).2 ⟨x, ⟨⟨hx, hxc⟩, hx'⟩, hxr⟩
    have hmem : (b i).val ∈ range (e z) := by
      rw [he z hz.1]
      exact (le_max_right _ _).trans_lt hrz
    obtain ⟨k, hk⟩ := hmem
    exact ⟨⟨z, hz, hza⟩, n+k+1, by omega, fun j hj => hz' ⟨j, hj⟩, k, by omega, hk⟩
  choose z m grow agree cover using move
  let seq : ℕ → Y × ℕ := Nat.rec (⟨y₀, ⟨hy₀, hyC⟩, ha'.2⟩, 0)
    (fun i s => (z s.1 s.2 i, m s.1 s.2 i))
  let t (i : ℕ) := (seq i).1.val
  let l (i : ℕ) := (seq i).2
  have inc : StrictMono l := strictMono_nat_of_lt_succ fun i => grow (seq i).1 (l i) i
  have stable (i j k : ℕ) (hij : i ≤ j) (hk : k < l i) : U (t j) k = U (t i) k := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      exact (agree (seq j).1 (l j) j k (hk.trans_le (inc.monotone hij))).trans ih
  let E (k : ℕ) : Iio a := ⟨e (t (k+1)) k, by
    have ht := (seq (k+1)).1.property
    have hl : e (t (k+1)) k ∈ Iio (t (k+1)) := by
      rw [← he _ ht.1.1]
      exact mem_range_self k
    exact lt_trans (mem_Iio.mp hl) (mem_Iio.mp ht.2)⟩
  let W (k : ℕ) := w (t (k+1)) k
  have lim (k i : ℕ) (hi : k < l i) : U (t i) k = ((E k).val, W k) := by
    have hk : k < l (k+1) := Nat.lt_of_succ_le (inc.id_le _)
    exact (stable i (max i (k+1)) k (le_max_left _ _) hi).symm.trans
      (stable (k+1) _ k (le_max_right _ _) hk)
  have sur : Function.Surjective E := by
    intro x
    obtain ⟨i, rfl⟩ := hb x
    obtain ⟨k, hk, hk'⟩ := cover (seq i).1 (l i) i
    exact ⟨k, Subtype.ext ((congrArg Prod.fst (lim k (i+1) hk)).symm.trans hk')⟩
  have tw : Tendsto (fun i => w (t i)) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with i hi
    exact (congrArg Prod.snd (lim k i (hi.trans_le (inc.id_le i)))).symm
  intro haA
  have out : f W ∈ (codeSet A)ᶜ := hr ▸ mem_range_self W
  apply out
  refine ⟨a, haA, E, sur, fun i j => ?_⟩
  have tf : Tendsto (fun n => f (w (t n)) (i,j)) atTop (𝓝 (f W (i,j))) :=
    ((continuous_apply (i,j)).comp hf).continuousAt.tendsto.comp tw
  have ev := (tendsto_nhds_unique_of_eventuallyEq tf
    (tendsto_const_nhds (x := decide (E i < E j))) (by
      filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
      rw [hw _ (seq n).1.property.1.1]
      have ei : e (t n) i = (E i).val := congrArg Prod.fst (lim i n (hi.trans_le (inc.id_le n)))
      have ej : e (t n) j = (E j).val := congrArg Prod.fst (lim j n (hj.trans_le (inc.id_le n)))
      change decide (e (t n) i < e (t n) j) = _
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, decide_eq_true_iff, ei, ej]
      exact Iff.rfl))
  change f W (i,j) = decide (E i < E j) at ev
  rw [ev, decide_eq_true_iff]
