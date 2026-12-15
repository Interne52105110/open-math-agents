import OMAStatements.S_arxiv_2403_12708
import Mathlib

/-!
For minimum, when the second weight lies strictly between both pairs of
evaluations, the outputs agree locally. Adding a point mass separates them
arbitrarily nearby, contradicting openness implied by the two claims.
-/

open scoped unitInterval in
open OMA.S_arxiv_2403_12708 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_12708.main) := by
  rintro ⟨hiff, hall⟩
  let t : TNorm := ⟨min, continuous_fst.min continuous_snd, min_assoc, min_comm,
    fun _ _ _ h => min_le_min_right _ h, fun _ => min_eq_left unitInterval.le_one'⟩
  let X := I × I
  let K := measureSet t X
  have hc : IsCompact K := by
    apply IsClosed.isCompact
    change IsClosed {m : C(X, I) → I | m (ContinuousMap.const X 1) = 1 ∧
      (∀ a f, m (scale t a f) = min a (m f)) ∧
      (∀ f g, m (joinMap f g) = max (m f) (m g))}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      ((isClosed_iInter fun a => isClosed_iInter fun f =>
        isClosed_eq (continuous_apply (scale t a f)) ((show Continuous (fun _ : C(X, I) → I => a) from continuous_const).min (continuous_apply f))).inter
      (isClosed_iInter fun f => isClosed_iInter fun g =>
        isClosed_eq (continuous_apply (joinMap f g)) ((continuous_apply f).max (continuous_apply g))))
  have h : MaxConvex t K := by
    intro x y w
    obtain ⟨x₁, x₂, x₃⟩ := x.property
    obtain ⟨y₁, y₂, y₃⟩ := y.property
    refine ⟨?_, ?_, ?_⟩
    · simp only [combine, x₁, y₁, t]
      rw [min_eq_left (show w.val.1 ≤ 1 from unitInterval.le_one'),
        min_eq_left (show w.val.2 ≤ 1 from unitInterval.le_one')]
      exact w.property
    · intro a f
      simp only [combine, x₂, y₂, t, min_max_distrib_left]
      rw [min_left_comm w.val.1 a, min_left_comm w.val.2 a]
    · intro f g
      simp only [combine, x₃, y₃, t, min_max_distrib_left]
      ac_rfl
  have ho := (hiff t _ K hc h).mp (hall t X)
  let δ : X → K := fun x => ⟨fun f => f x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let w : I → Weights := fun a => ⟨(1, a), max_eq_left unitInterval.le_one'⟩
  let mix : K → K → I → K := fun x y a => convexCombination h (x, y, w a)
  have ev (x y : K) (a : I) (f : C(X, I)) :
      (mix x y a).val f = max (x.val f) (min a (y.val f)) := by
    change max (min 1 (x.val f)) (min a (y.val f)) = _
    rw [min_eq_right unitInterval.le_one']
  let f : C(X, I) := ⟨Prod.fst, continuous_fst⟩
  let g : C(X, I) := ⟨Prod.snd, continuous_snd⟩
  let x := δ (0, 0)
  let u := δ (1, 0)
  let v := δ (0, 1)
  let y := mix u v 1
  obtain ⟨c, hc₀, hc₁⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  let z := mix x y c
  have yf : y.val f = 1 := by
    change (mix u v 1).val f = _
    rw [ev]
    exact max_eq_left unitInterval.le_one'
  have yg : y.val g = 1 := by
    change (mix u v 1).val g = _
    rw [ev]
    change max (0 : I) (min 1 1) = 1
    rw [min_self, max_eq_right zero_le_one]
  have zf : z.val f = c := by
    change (mix x y c).val f = _
    rw [ev, yf, min_eq_left hc₁.le]
    exact max_eq_right hc₀.le
  have zg : z.val g = c := by
    change (mix x y c).val g = _
    rw [ev, yg, min_eq_left hc₁.le]
    exact max_eq_right hc₀.le
  let U := {p : K × K × Weights | p.1.val f < p.2.2.val.2 ∧
    p.1.val g < p.2.2.val.2 ∧ p.2.2.val.2 < p.2.1.val f ∧ p.2.2.val.2 < p.2.1.val g}
  have hu : IsOpen U := by
    have A : Continuous (fun p : K × K × Weights => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have B : Continuous (fun p : K × K × Weights => p.2.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have W : Continuous (fun p : K × K × Weights => p.2.2.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    exact (isOpen_lt (α := ↥I) ((continuous_apply f).comp A) W).inter
      ((isOpen_lt (α := ↥I) ((continuous_apply g).comp A) W).inter
      ((isOpen_lt (α := ↥I) W ((continuous_apply f).comp B)).inter
        (isOpen_lt (α := ↥I) W ((continuous_apply g).comp B))))
  let path := fun a => mix z u a
  have hp : Continuous path := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro j
    change Continuous (fun a => (mix z u a).val j)
    simp only [ev]
    exact continuous_const.max (continuous_id.min continuous_const)
  have he : path c = z := by
    apply Subtype.ext
    funext j
    change (mix z u c).val j = _
    rw [ev]
    apply max_eq_left
    change _ ≤ (mix x y c).val j
    rw [ev]
    apply le_max_of_le_right
    apply min_le_min_left
    change _ ≤ (mix u v 1).val j
    rw [ev]
    exact le_max_left _ _
  have hm : path c ∈ convexCombination h '' U := by
    rw [he]
    exact ⟨(x, y, w c), ⟨hc₀, hc₀, hc₁.trans_eq yf.symm, hc₁.trans_eq yg.symm⟩, rfl⟩
  obtain ⟨b, hb, hs⟩ := exists_Ico_subset_of_mem_nhds
    (((ho U hu).preimage hp).mem_nhds hm) ⟨1, hc₁⟩
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨p, ⟨hf, hg, hf', hg'⟩, heq⟩ := hs (show a ∈ Set.Ico c b from ⟨ha.le, hab⟩)
  have eq : (path a).val f = (path a).val g := by
    rw [← heq]
    change max (min p.2.2.val.1 (p.1.val f)) (min p.2.2.val.2 (p.2.1.val f)) =
      max (min p.2.2.val.1 (p.1.val g)) (min p.2.2.val.2 (p.2.1.val g))
    rw [min_eq_left hf'.le, min_eq_left hg'.le,
      max_eq_right ((min_le_right _ _).trans hf.le),
      max_eq_right ((min_le_right _ _).trans hg.le)]
  change (mix z u a).val f = (mix z u a).val g at eq
  rw [ev z u a f, ev z u a g, zf, zg] at eq
  change max c (min a 1) = max c (min a 0) at eq
  rw [min_eq_left (show a ≤ 1 from unitInterval.le_one'), min_eq_right (show 0 ≤ a from unitInterval.nonneg'),
    max_eq_right ha.le, max_eq_left hc₀.le] at eq
  exact ha.ne eq.symm
