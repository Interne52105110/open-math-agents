import OMAStatements.S_mo_337275
import Mathlib

/-!
The convexity inequality forces uniqueness and keeps midpoints inside balls.
For a slice of a product, the quadratic triangle bound forces the other
coordinate of the midpoint to be constant. A discrete pair gives the example.
-/

open OMA.S_mo_337275 in
theorem OMA.solution : type_of% @OMA.S_mo_337275.main := by
  have uniq (X : SqMetricSpace) (x y m z : X.carrier)
      (hz : IsMidpoint X x y z) (hc : CNIneq X x y m z) : z = m := by
    apply (X.eq_zero_iff z m).mp
    unfold CNIneq at hc
    linarith [hz.1, hz.2, X.symm z x, X.nonneg z m]
  have loc (X : SqMetricSpace) (h : IsCAT0 X) : IsLocallyCAT0 X := by
    intro p
    refine ⟨1, fun _ => True, by decide, fun _ _ => trivial, ?_⟩
    intro x y _ _
    obtain ⟨m, hm, hc⟩ := h x y
    exact ⟨m, trivial, hm, fun z _ => hc z⟩
  have ball (X : SqMetricSpace) (h : IsLocallyCAT0 X) (p : X.carrier) :
      ∃ r : ℚ, 0 < r ∧ ∀ x y, X.q p x < r → X.q p y < r →
        ∃ m, X.q p m < r ∧ IsMidpoint X x y m ∧
          (∀ z, X.q p z < r → CNIneq X x y m z) ∧
          (∀ z, X.q p z < r → IsMidpoint X x y z → z = m) := by
    obtain ⟨r,U,hr,hu,hc⟩ := h p
    refine ⟨r, hr, ?_⟩
    intro x y hx hy
    obtain ⟨m, -, hm, ht⟩ := hc x y (hu _ hx) (hu _ hy)
    have hp := ht p (hu _ (by rw [(X.eq_zero_iff p p).mpr rfl]; exact hr))
    unfold CNIneq at hp
    exact ⟨m, by linarith [X.nonneg x y], hm, fun z hz => ht z (hu _ hz),
      fun z hz hmid => uniq X x y m z hmid (ht z (hu _ hz))⟩
  have proj (X Y : SqMetricSpace) (x y : X.carrier) (b : Y.carrier)
      (m : X.carrier × Y.carrier) (hm : IsMidpoint (prodSqMetric X Y) (x,b) (y,b) m) :
      m.2 = b ∧ IsMidpoint X x y m.1 ∧
      ∀ z, CNIneq (prodSqMetric X Y) (x,b) (y,b) m (z,b) → CNIneq X x y m.1 z := by
    have hz := (Y.eq_zero_iff b b).mpr rfl
    simp only [IsMidpoint, prodSqMetric, hz, add_zero] at hm
    have he : m.2 = b := (Y.eq_zero_iff _ _).mp (by
      linarith [hm.1, hm.2, Y.symm b m.2, Y.nonneg m.2 b, X.quad_tri x m.1 y])
    simp [he, hz] at hm
    simp [IsMidpoint, CNIneq, prodSqMetric, he, hz]
    exact hm
  have glob (X Y : SqMetricSpace) (a : X.carrier) (b : Y.carrier) :
      IsCAT0 (prodSqMetric X Y) ↔ IsCAT0 X ∧ IsCAT0 Y := by
    constructor
    · intro h
      constructor
      · intro x y
        obtain ⟨m, hm, hc⟩ := h (x,b) (y,b)
        have hp := proj X Y x y b m hm
        exact ⟨m.1, hp.2.1, fun z => hp.2.2 z (hc (z,b))⟩
      · intro x y
        obtain ⟨m, hm, hc⟩ := h (a,x) (a,y)
        have hp := proj Y X x y a (m.2,m.1) (by
          simpa only [IsMidpoint, prodSqMetric, add_comm] using hm)
        refine ⟨m.2, hp.2.1, fun z => hp.2.2 z ?_⟩
        simpa only [CNIneq, prodSqMetric, add_comm] using hc (a,z)
    · rintro ⟨hx,hy⟩ ⟨x,u⟩ ⟨y,v⟩
      obtain ⟨m, hm, hc⟩ := hx x y
      obtain ⟨n, hn, hd⟩ := hy u v
      refine ⟨(m,n), ?_, ?_⟩
      · simp only [IsMidpoint, prodSqMetric, mul_add, hm.1, hm.2, hn.1, hn.2, and_self]
      · rintro ⟨z,w⟩
        have h := hc z
        have k := hd w
        simp only [CNIneq, prodSqMetric] at h k ⊢
        linarith
  have ploc (X Y : SqMetricSpace) (hx : IsLocallyCAT0 X) (hy : IsLocallyCAT0 Y) :
      IsLocallyCAT0 (prodSqMetric X Y) := by
    rintro ⟨p,q⟩
    obtain ⟨r,U,hr,hu,h⟩ := hx p
    obtain ⟨s,V,hs,hv,k⟩ := hy q
    refine ⟨min r s, fun z => U z.1 ∧ V z.2, lt_min hr hs, ?_, ?_⟩
    · rintro ⟨x,y⟩ ht
      change X.q p x + Y.q q y < min r s at ht
      exact ⟨hu x (by linarith [min_le_left r s, Y.nonneg q y]),
        hv y (by linarith [min_le_right r s, X.nonneg p x])⟩
    · rintro ⟨x,u⟩ ⟨y,v⟩ ⟨hx,hu'⟩ ⟨hy,hv'⟩
      obtain ⟨m, hm', hm, hc⟩ := h x y hx hy
      obtain ⟨n, hn', hn, hd⟩ := k u v hu' hv'
      refine ⟨(m,n), ⟨hm',hn'⟩, ?_, ?_⟩
      · simp only [IsMidpoint, prodSqMetric, mul_add, hm.1, hm.2, hn.1, hn.2, and_self]
      · rintro ⟨z,w⟩ ⟨hz,hw⟩
        have h1 := hc z hz
        have h2 := hd w hw
        simp only [CNIneq, prodSqMetric] at h1 h2 ⊢
        linarith
  refine ⟨?_, loc, ball, ?_, ?_, ploc, ?_, ?_⟩
  · intro X x y u v h hu hv
    obtain ⟨m, -, hc⟩ := h x y
    exact (uniq X x y m u hu (hc u)).trans (uniq X x y m v hv (hc v)).symm
  · rintro X Y ⟨a,-⟩ ⟨b,-⟩
    exact glob X Y a b
  · rintro X Y ⟨b,-⟩ h p
    obtain ⟨r,U,hr,hu,hc⟩ := h (p,b)
    refine ⟨r, fun x => U (x,b), hr, fun x hx => hu _ ?_, ?_⟩
    · simpa [prodSqMetric, (Y.eq_zero_iff b b).mpr rfl] using hx
    · intro x y hx hy
      obtain ⟨m,hm,ht,hz⟩ := hc (x,b) (y,b) hx hy
      obtain ⟨he,h1,h2⟩ := proj X Y x y b m ht
      exact ⟨m.1, by rw [← he]; exact hm, h1, fun z h' => h2 z (hz (z,b) h')⟩
  · intro X f h hf p
    obtain ⟨r,hr,hb⟩ := ball X h p.val
    refine ⟨r, fun z => X.q p.val z.val < r, hr, fun _ hz => hz, ?_⟩
    intro x y hx hy
    obtain ⟨m,hm,ht,hc,hu⟩ := hb x.val y.val hx hy
    have fix : f m = m := by
      apply hu
      · rwa [← p.property, hf]
      · exact ⟨by rw [← x.property, hf, x.property, ht.1],
          by rw [← y.property, hf, y.property, ht.2]⟩
    exact ⟨⟨m,fix⟩, hm, ht, fun z hz => hc z.val hz⟩
  · let E : SqMetricSpace :=
      ⟨Unit, fun _ _ => 0, by decide, by decide, by decide, by intros; norm_num⟩
    let C : SqMetricSpace :=
      ⟨Bool, fun x y => if x = y then 0 else 1, by decide, by decide, by decide, by
        intro x y z
        cases x <;> cases y <;> cases z <;> norm_num⟩
    have he : IsCAT0 E := by
      intro x y
      exact ⟨(), by norm_num [IsMidpoint,E], by intro z; norm_num [CNIneq,E]⟩
    have hl : IsLocallyCAT0 C := by
      intro p
      refine ⟨1, fun z => z = p, by decide, ?_, ?_⟩
      · intro x hx
        by_contra hn
        simp [C, Ne.symm hn] at hx
      · rintro x y rfl rfl
        exact ⟨_, rfl, by norm_num [IsMidpoint,C], by rintro z rfl; norm_num [CNIneq,C]⟩
    have hn : ¬ IsCAT0 C := by
      intro h
      obtain ⟨m,hm,-⟩ := h true false
      have hh := hm.1
      change Bool at m
      cases m <;> norm_num [C] at hh
    exact ⟨E,C,⟨(),trivial⟩,⟨true,trivial⟩,he,hl,hn,ploc E C (loc E he) hl,
      fun h => hn (((glob E C () true).mp h).2)⟩
