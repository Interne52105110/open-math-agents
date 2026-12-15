import OMAStatements.S_mo_143455
import Mathlib

/-!
Code a set by a continuous preimage of a strict norm cut. Boundedness
makes this exhaustive. On valid codes the two games give complementary
projective tests for comparison. Invalid codes contribute a last point.
-/

open OMA.S_mo_143455 in
theorem OMA.solution : type_of% @OMA.S_mo_143455.main := by
  classical
  intro n hn α N C W R
  let L (x : Baire) : Baire := fun i => x (2*i)
  let H (x : Baire) : Baire := fun i => x (2*i+1)
  have ml : Measurable L := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have mh : Measurable H := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have pair (x y : Baire) : ∃ z, L z = x ∧ H z = y := by
    refine ⟨fun i => if i % 2 = 0 then x (i/2) else y (i/2), ?_, ?_⟩
    · funext i
      change (if 2*i % 2 = 0 then x (2*i/2) else y (2*i/2)) = _
      rw [if_pos (by omega), show 2*i/2 = i by omega]
    · funext i
      change (if (2*i+1) % 2 = 0 then x ((2*i+1)/2) else y ((2*i+1)/2)) = _
      rw [if_neg (by omega), show (2*i+1)/2 = i by omega]
  have pre (k : ℕ) {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {p : Y → Prop} (hp : SigmaLevel k p) {f : X → Y} (hf : Measurable f) :
      SigmaLevel k (fun x => p (f x)) := by
    induction k generalizing X Y with
    | zero => exact hf (show MeasurableSet {y | p y} from hp)
    | succ k ih =>
      rw [SigmaLevel] at hp ⊢
      obtain ⟨q,hq,e⟩ := hp
      exact ⟨_, ih hq ((hf.comp measurable_fst).prodMk measurable_snd), fun x => e (f x)⟩
  have bor (k : ℕ) {X : Type} [MeasurableSpace X] {p : X → Prop}
      (hp : MeasurableSet {x | p x}) : SigmaLevel k p := by
    induction k generalizing X with
    | zero => exact hp
    | succ k ih =>
      rw [SigmaLevel]
      refine ⟨fun z => ¬ p z.1, ih (measurable_fst hp.compl), fun x => ?_⟩
      simp
  have up (k : ℕ) {X : Type} [MeasurableSpace X] {p : X → Prop}
      (hp : SigmaLevel k p) : SigmaLevel (k+1) p := by
    induction k generalizing X with
    | zero => exact bor 1 hp
    | succ k ih =>
      rw [SigmaLevel] at hp ⊢
      obtain ⟨q,hq,e⟩ := hp
      exact ⟨q,ih hq,e⟩
  have comb (k : ℕ) {X : Type} [MeasurableSpace X] {p q : X → Prop}
      (hp : SigmaLevel k p) (hq : SigmaLevel k q) :
      SigmaLevel k (fun x => p x ∧ q x) ∧ SigmaLevel k (fun x => p x ∨ q x) := by
    induction k generalizing X with
    | zero =>
      change MeasurableSet {x | p x} at hp
      change MeasurableSet {x | q x} at hq
      exact ⟨hp.inter hq, hp.union hq⟩
    | succ k ih =>
      rw [SigmaLevel] at hp hq
      obtain ⟨a,ha,ea⟩ := hp
      obtain ⟨b,hb,eb⟩ := hq
      constructor
      · rw [SigmaLevel]
        refine ⟨_, (ih (pre k ha (measurable_fst.prodMk (ml.comp measurable_snd)))
          (pre k hb (measurable_fst.prodMk (mh.comp measurable_snd)))).2, fun x => ?_⟩
        change p x ∧ q x ↔ ∃ z, ¬ (a (x,L z) ∨ b (x,H z))
        rw [ea,eb]
        constructor
        · rintro ⟨⟨u,hu⟩,v,hv⟩
          obtain ⟨z,hz,hz'⟩ := pair u v
          exact ⟨z, by rw [hz,hz']; tauto⟩
        · rintro ⟨z,hz⟩
          exact ⟨⟨L z,fun h => hz (.inl h)⟩, H z,fun h => hz (.inr h)⟩
      · rw [SigmaLevel]
        refine ⟨_, (ih ha hb).1, fun x => ?_⟩
        rw [ea,eb]
        simp only [not_and_or, exists_or]
  have proj {X : Type} [MeasurableSpace X] {p : X × Baire → Prop}
      (hp : SigmaLevel n p) : SigmaLevel n (fun x => ∃ y, p (x,y)) := by
    obtain ⟨k,hk⟩ := hn
    have pos : 0 < n := by omega
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hl, SigmaLevel] at hp ⊢
    obtain ⟨q,hq,e⟩ := hp
    refine ⟨_, pre l hq ((measurable_fst.prodMk (ml.comp measurable_snd)).prodMk
      (mh.comp measurable_snd)), fun x => ?_⟩
    change (∃ y, p (x,y)) ↔ ∃ z, ¬ q ((x,L z),H z)
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨w,hw⟩ := (e _).mp hy
      obtain ⟨z,hz,hz'⟩ := pair y w
      exact ⟨z, by rwa [hz,hz']⟩
    · rintro ⟨z,hz⟩
      exact ⟨L z,(e _).mpr ⟨H z,hz⟩⟩
  let V (z : Baire) := N.U (L z)
  let A (z x : Baire) := N.belowSigma (C.eval (H z,x),L z)
  have va : SigmaLevel n (fun z => ¬ V z) := pre n N.coanalytic ml
  have da (z) (hz : V z) : DeltaLevel n (A z) := by
    have m : Measurable (fun x => (C.eval (H z,x), L z)) :=
      (C.measurable_eval.comp (measurable_const.prodMk measurable_id)).prodMk measurable_const
    refine ⟨pre n N.sigma_class m, ?_⟩
    have e : A z = fun x => N.belowPi (C.eval (H z,x),L z) := by
      funext x
      exact propext ((N.sigma_spec _ hz _).trans (N.pi_spec _ hz _).symm)
    rw [e]
    exact pre n N.pi_class m
  have full (B : Baire → Prop) (hb : DeltaLevel n B) : ∃ z, V z ∧ A z = B := by
    obtain ⟨f,hf⟩ := N.complete B hb.2
    let D (y : Baire) := ∃ x, B x ∧ y = f x
    have hd : SigmaLevel n D := by
      apply proj (p := fun z : Baire × Baire => B z.2 ∧ z.1 = f z.2)
      exact (comb n (pre n hb.1 measurable_snd)
        (bor n (p := fun z : Baire × Baire => z.1 = f z.2) (measurableSet_eq_fun measurable_fst
          (f.continuous.measurable.comp measurable_snd)))).1
    obtain ⟨t,ht,bd⟩ := N.bounded D hd (by
      rintro _ ⟨x,hx,rfl⟩
      exact (hf x).mp hx)
    obtain ⟨c,hc⟩ := C.codes f
    obtain ⟨z,hz,hz'⟩ := pair t c
    refine ⟨z,show N.U (L z) by rwa [hz], ?_⟩
    funext x
    apply propext
    unfold A
    rw [hz,hz',hc,N.sigma_spec _ ht]
    exact ⟨fun h => (hf x).mpr h.1,fun h => ⟨(hf x).mp h,bd _ ⟨x,h,rfl⟩⟩⟩
  let r (z : Baire) : Set.Iio (Order.succ α) :=
    if h : V z then ⟨(R.rank ⟨A z,da z h⟩).val,
      lt_trans (R.rank ⟨A z,da z h⟩).property (Order.lt_succ α)⟩
    else ⟨α,Order.lt_succ α⟩
  have onto : Function.Surjective r := by
    rintro ⟨β,hβ⟩
    change β < Order.succ α at hβ
    rcases (Order.lt_succ_iff.mp hβ).lt_or_eq with h|h
    · obtain ⟨⟨B,hB⟩,e⟩ := R.onto ⟨β,h⟩
      obtain ⟨z,hz,rfl⟩ := full B hB
      exact ⟨z,by unfold r; rw [dif_pos hz]; exact Subtype.ext (congrArg (fun t : Set.Iio α => t.val) e)⟩
    · have nv : ∃ t, ¬ N.U t := by
        by_contra! hall
        obtain ⟨t,_,ht⟩ := N.bounded (fun _ => True) (bor n (p := fun _ : Baire => True) MeasurableSet.univ)
          (fun x _ => hall x)
        exact lt_irrefl _ (ht t trivial)
      obtain ⟨t,ht⟩ := nv
      obtain ⟨z,hz,_⟩ := pair t t
      have nz : ¬ V z := by unfold V; rwa [hz]
      exact ⟨z,by unfold r; rw [dif_neg nz]; exact Subtype.ext h.symm⟩
  let good (p : Baire × Baire) := V p.1 ∧ V p.2
  let Rel (k : ℕ) {X : Type} [MeasurableSpace X] (g p : X → Prop) :=
    ∃ a : X → Prop, SigmaLevel k a ∧ ∀ x, g x → (a x ↔ p x)
  let Both {X : Type} [MeasurableSpace X] (g p : X → Prop) :=
    Rel n g p ∧ Rel n g (fun x => ¬ p x)
  have neg {X : Type} [MeasurableSpace X] {g p : X → Prop} (hp : Both g p) :
      Both g (fun x => ¬ p x) := by
    refine ⟨hp.2, ?_⟩
    simpa only [not_not] using hp.1
  have conj {X : Type} [MeasurableSpace X] {g p q : X → Prop}
      (hp : Both g p) (hq : Both g q) : Both g (fun x => p x ∧ q x) := by
    obtain ⟨⟨a,ha,ea⟩,b,hb,eb⟩ := hp
    obtain ⟨⟨c,hc,ec⟩,d,hd,ed⟩ := hq
    exact ⟨⟨_,(comb n ha hc).1,fun x h => and_congr (ea x h) (ec x h)⟩,
      ⟨_,(comb n hb hd).2,fun x h => by rw [eb x h,ed x h]; exact not_and_or.symm⟩⟩
  let flipP (b : Bool) (p : Prop) := if b then ¬ p else p
  have flipB {X : Type} [MeasurableSpace X] {g p : X → Prop} (b : Bool) (hp : Both g p) :
      Both g (fun x => flipP b (p x)) := by
    cases b
    · exact hp
    · exact neg hp
  let T (b : Bool) (p : Baire × Baire) := WadgeLE (A p.1) (fun x => flipP b (A p.2 x))
  have game (b d : Bool) : Rel (n+1) good (fun p => flipP d (T b p)) := by
    let P := if d then W.first else W.second
    let g (x : ((Baire × Baire) × Baire) × Baire) := good x.1.1
    let play (x : ((Baire × Baire) × Baire) × Baire) := (x.1.2,x.2)
    have mp : Measurable play := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have atom {u v : ((Baire × Baire) × Baire) × Baire → Baire}
        (mu : Measurable u) (mv : Measurable v) (hv : ∀ x, g x → V (u x)) :
        Both g (fun x => A (u x) (v x)) := by
      have m := (C.measurable_eval.comp ((mh.comp mu).prodMk mv)).prodMk (ml.comp mu)
      refine ⟨⟨_,pre n N.sigma_class m,fun _ _ => Iff.rfl⟩,
        ⟨_,pre n N.pi_class m,fun x h => ?_⟩⟩
      exact not_congr ((N.pi_spec _ (hv x h) _).trans (N.sigma_spec _ (hv x h) _).symm)
    have a := atom (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (P.measurable_left.comp mp) (fun _ h => h.1)
    have c := flipB b (atom (measurable_snd.comp (measurable_fst.comp measurable_fst))
      (P.measurable_right.comp mp) (fun _ h => h.2))
    have leg : Both g (fun x => P.legal (play x)) :=
      ⟨⟨_,bor n (p := fun x => P.legal (play x)) (mp P.measurable_legal),fun _ _ => Iff.rfl⟩,
        ⟨_,bor n (p := fun x => ¬ P.legal (play x)) (mp P.measurable_legal.compl),fun _ _ => Iff.rfl⟩⟩
    have pay : Both g (fun x => P.win (A x.1.1.1)
        (fun y => flipP b (A x.1.1.2 y)) (play x)) := by
      have e := conj leg (conj (neg (conj a (neg c))) (neg (conj c (neg a))))
      have iden (u v : Prop) : (¬ (u ∧ ¬ v) ∧ ¬ (v ∧ ¬ u)) = (u ↔ v) := by apply propext; tauto
      simp only [iden] at e
      exact e
    obtain ⟨q,hq,eq⟩ := (flipB d pay).2
    refine ⟨fun p => ∃ s : Baire, ¬ (∃ m : Baire, q ((p,s),m)), ?_, ?_⟩
    · rw [SigmaLevel]
      exact ⟨_,proj hq,fun _ => Iff.rfl⟩
    intro p h
    have db : DeltaLevel n (fun x => flipP b (A p.2 x)) := by
      cases b
      · exact da _ h.2
      · refine ⟨(da _ h.2).2, ?_⟩
        change SigmaLevel n (fun x => ¬ ¬ A p.2 x)
        simpa only [not_not] using (da _ h.2).1
    have e : flipP d (T b p) ↔ ∃ s, ∀ m, flipP d
        (P.win (A p.1) (fun y => flipP b (A p.2 y)) (s,m)) := by
      cases d
      · exact W.second_spec _ _ (da _ h.1) db
      · exact W.first_spec _ _ (da _ h.1) db
    change (∃ s, ¬ ∃ m, q ((p,s),m)) ↔ flipP d (T b p)
    rw [e]
    apply exists_congr
    intro s
    rw [not_exists]
    exact forall_congr' fun m => (not_congr (eq ((p,s),m) h)).trans not_not
  obtain ⟨a,ha,ea⟩ := game false false
  obtain ⟨b,hb,eb⟩ := game true false
  obtain ⟨c,hc,ec⟩ := game false true
  obtain ⟨d,hd,ed⟩ := game true true
  clear game flipB conj neg full proj pair bor
  have cmp (p) (h : good p) : r p.1 ≤ r p.2 ↔ T false p ∨ T true p := by
    unfold r
    rw [dif_pos h.1,dif_pos h.2]
    exact R.compare ⟨_,da _ h.1⟩ ⟨_,da _ h.2⟩
  have posV : SigmaLevel (n+1) V := by
    rw [SigmaLevel]
    exact ⟨_,pre n va measurable_fst,fun x => by change V x ↔ ∃ _ : Baire, ¬ ¬ V x; simp⟩
  have top (x) (hx : ¬ V x) (y) : r y ≤ r x := by
    unfold r
    rw [dif_neg hx]
    split
    · exact le_of_lt (show (R.rank ⟨_, da y ‹V y›⟩).val < α from (R.rank ⟨_, da y ‹V y›⟩).property)
    · exact le_rfl
  have mid (x y) (hx : ¬ V x) (hy : V y) : ¬ r x ≤ r y := by
    unfold r
    rw [dif_neg hx,dif_pos hy]
    exact not_le.mpr (show (R.rank ⟨_,da _ hy⟩).val < α from (R.rank ⟨_,da _ hy⟩).property)
  have delta : DeltaLevel (n+1) (fun p : Baire × Baire => r p.1 ≤ r p.2) := by
    have l := pre (n+1) posV (measurable_fst (β := Baire))
    have u := pre (n+1) posV (measurable_snd (α := Baire))
    have nl := pre (n+1) (up n va) (measurable_fst (β := Baire))
    have nu := pre (n+1) (up n va) (measurable_snd (α := Baire))
    constructor
    · convert (comb _ nu (comb _ l (comb _ ha hb).2).1).2 using 1
      funext p
      apply propext
      by_cases hy : V p.2
      · by_cases hx : V p.1
        · have h : good p := ⟨hx,hy⟩
          simp only [hy,hx,ea p h,eb p h,cmp p h]
          change (T false p ∨ T true p) ↔ ¬ True ∨ True ∧ (T false p ∨ T true p)
          tauto
        · simp [hx,hy,mid _ _ hx hy]
      · simp [hy,top _ hy]
    · unfold PiLevel
      convert (comb _ u (comb _ nl (comb _ hc hd).1).2).1 using 1
      funext p
      apply propext
      by_cases hy : V p.2
      · by_cases hx : V p.1
        · have h : good p := ⟨hx,hy⟩
          simp only [hy,hx,ec p h,ed p h,cmp p h]
          change (¬ (T false p ∨ T true p)) ↔ True ∧ (¬ True ∨ ¬ T false p ∧ ¬ T true p)
          tauto
        · simp [hx,hy,mid _ _ hx hy]
      · simp [hy,top _ hy]
  refine lt_of_lt_of_le (Order.lt_succ α) (le_csSup ?_ ⟨r,onto,delta⟩)
  refine ⟨(Order.succ (Cardinal.mk Baire)).ord, ?_⟩
  rintro β ⟨f,hf,_⟩
  apply le_of_lt
  rw [Cardinal.lt_ord,Order.lt_succ_iff]
  have h := Cardinal.lift_mk_le_lift_mk_of_surjective hf
  simpa only [Cardinal.mk_Iio_ordinal, Cardinal.lift_uzero, Cardinal.lift_le] using h
