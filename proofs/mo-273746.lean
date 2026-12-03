import OMAStatements.S_mo_273746
import Mathlib

/-!
The endpoint claim is false. Take the strip ℝ × [0,1] with the sup metric (1-hyperbolic since the
real line is 0-hyperbolic), the Busemann function b(p) = -p.1 of the ray t ↦ (t,0), level 0, error 0.
The constant path at (-1,0) stays at distance 1 from the level set, both (0,0) and (0,1) are nearest
points to it, at distance 1 apart, while the path endpoints coincide: exp(α) * 1 ≤ 0 is absurd.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273746.main) := by
  rintro ⟨-, hE, -⟩
  obtain ⟨o, ho⟩ : ∃ o : Set.Icc (0:ℝ) 1, (o:ℝ) = 0 := ⟨⟨0, Set.left_mem_Icc.2 zero_le_one⟩, rfl⟩
  obtain ⟨o1, ho1⟩ : ∃ o : Set.Icc (0:ℝ) 1, (o:ℝ) = 1 := ⟨⟨1, Set.right_mem_Icc.2 zero_le_one⟩, rfl⟩
  have hd : ∀ p q : ℝ × Set.Icc (0:ℝ) 1, dist p q = max |p.1 - q.1| |(p.2:ℝ) - q.2| := by
    intro p q
    rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  have hd' : ∀ a b : ℝ, ∀ u v : Set.Icc (0:ℝ) 1,
      dist ((a, u) : ℝ × Set.Icc (0:ℝ) 1) (b, v) = max |a - b| |(u:ℝ) - v| :=
    fun a b u v => hd (a, u) (b, v)
  have h2' : ∀ u v : Set.Icc (0:ℝ) 1, |(u:ℝ) - v| ≤ 1 := by
    intro u v
    rw [abs_le]
    constructor <;> linarith [u.2.1, u.2.2, v.2.1, v.2.2]
  have hl : ∀ p q : ℝ × Set.Icc (0:ℝ) 1, |p.1 - q.1| ≤ dist p q := by
    intro p q
    rw [hd]
    exact le_max_left _ _
  have hu : ∀ p q : ℝ × Set.Icc (0:ℝ) 1, dist p q ≤ |p.1 - q.1| + 1 := by
    intro p q
    rw [hd]
    exact max_le (by linarith) (by linarith [h2' p.2 q.2, abs_nonneg (p.1 - q.1)])
  have four : ∀ a b c d : ℝ,
      |a - c| + |b - d| ≤ max (|a - b| + |c - d|) (|a - d| + |b - c|) := by
    intro a b c d
    rw [le_max_iff]
    by_contra hn
    rw [not_or, not_le, not_le] at hn
    obtain ⟨n1, n2⟩ := hn
    rcases abs_cases (a - c) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (b - d) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases abs_cases (a - b) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
    rcases abs_cases (c - d) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
    rcases abs_cases (a - d) with ⟨e5, _⟩ | ⟨e5, _⟩ <;>
    rcases abs_cases (b - c) with ⟨e6, _⟩ | ⟨e6, _⟩ <;>
    linarith
  have hFour : OMA.S_mo_273746.FourPoint (X := ℝ × Set.Icc (0:ℝ) 1) 1 := by
    refine ⟨zero_le_one, fun a b c d => ?_⟩
    have hm : max (|a.1 - b.1| + |c.1 - d.1|) (|a.1 - d.1| + |b.1 - c.1|) ≤
        max (dist a b + dist c d) (dist a d + dist b c) :=
      max_le_max (add_le_add (hl a b) (hl c d)) (add_le_add (hl a d) (hl b c))
    linarith [four a.1 b.1 c.1 d.1, hu a c, hu b d]
  have hBus : OMA.S_mo_273746.IsBusemann (fun p : ℝ × Set.Icc (0:ℝ) 1 => -p.1) := by
    refine ⟨fun t => ((t, o) : ℝ × Set.Icc (0:ℝ) 1), fun s t _ _ => ?_, fun x => ?_⟩
    · show dist ((s, o) : ℝ × Set.Icc (0:ℝ) 1) (t, o) = |s - t|
      rw [hd', sub_self, abs_zero]
      exact max_eq_left (abs_nonneg _)
    · rcases x with ⟨a, u⟩
      show Filter.Tendsto (fun t : ℝ => dist ((a, u) : ℝ × Set.Icc (0:ℝ) 1) (t, o) - t)
        Filter.atTop (nhds (-a))
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop (a + 1)] with t ht
      rw [hd', abs_sub_comm a t, abs_of_nonneg (by linarith : (0:ℝ) ≤ t - a),
        max_eq_left (by linarith [h2' u o])]
      ring
  obtain ⟨α, -, hα⟩ := hE (ℝ × Set.Icc (0:ℝ) 1) 1 hFour (fun p => -p.1) hBus 0 0 le_rfl
  have hz : ∀ z : ℝ × Set.Icc (0:ℝ) 1, -z.1 = 0 →
      1 ≤ dist ((-1, o) : ℝ × Set.Icc (0:ℝ) 1) z := by
    rintro ⟨c, w⟩ hc
    have hc0 : c = 0 := by linarith [show -c = 0 from hc]
    rw [hd', hc0]
    exact le_max_of_le_left (by norm_num)
  have hp : dist ((-1, o) : ℝ × Set.Icc (0:ℝ) 1) (0, o) = 1 := by
    rw [hd', sub_self, abs_zero, sub_zero, abs_neg, abs_one]
    exact max_eq_left zero_le_one
  have hq : dist ((-1, o) : ℝ × Set.Icc (0:ℝ) 1) (0, o1) = 1 := by
    rw [hd', ho, ho1]
    norm_num
  have hpq : 1 ≤ dist ((0, o) : ℝ × Set.Icc (0:ℝ) 1) (0, o1) := by
    rw [hd', ho, ho1]
    exact le_max_of_le_right (by norm_num)
  have hc := hα 1 one_pos (fun _ => ((-1, o) : ℝ × Set.Icc (0:ℝ) 1)) continuousOn_const
    (fun t _ => ⟨by show (0:ℝ) < -(-1); norm_num, hz⟩) ((0, o) : ℝ × Set.Icc (0:ℝ) 1)
    ((0, o1) : ℝ × Set.Icc (0:ℝ) 1)
    ⟨by show -(0:ℝ) = 0; norm_num, fun z hzz => by linarith [hz z hzz]⟩
    ⟨by show -(0:ℝ) = 0; norm_num, fun z hzz => by linarith [hz z hzz]⟩ dist_nonneg
  have h0 : dist ((fun _ : ℝ => ((-1, o) : ℝ × Set.Icc (0:ℝ) 1)) 0)
      ((fun _ : ℝ => ((-1, o) : ℝ × Set.Icc (0:ℝ) 1)) 1) = 0 := dist_self _
  have hpos := mul_pos (Real.exp_pos (α * 1)) (lt_of_lt_of_le one_pos hpq)
  linarith
