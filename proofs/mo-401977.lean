import OMAStatements.S_mo_401977
import Mathlib

/-!
Take a smooth bump function `φ` centred at `b`, equal to one near `b` and supported in a ball
around `b` that lies inside `U` and stays away from `a`. Then `g = f + φ * (h - f)` is smooth,
equals `h` near `b`, equals `f` outside `U`, and equals `f` near `a`, so all derivatives at `a` agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401977.main := by
  intro f h hf hh a b U hU hb hba
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU b hb
  have hd : 0 < dist b a := dist_pos.mpr hba
  have hm1 : min ε (dist b a) ≤ ε := min_le_left _ _
  have hm2 : min ε (dist b a) ≤ dist b a := min_le_right _ _
  have hm0 : 0 < min ε (dist b a) := lt_min hε hd
  let φ : ContDiffBump b := ⟨min ε (dist b a) / 4, min ε (dist b a) / 2,
    by linarith, by linarith⟩
  have hφ0 : ∀ x, min ε (dist b a) / 2 ≤ dist x b → φ x = 0 := fun x hx =>
    φ.zero_of_le_dist hx
  refine ⟨fun x => f x + φ x * (h x - f x), hf.add (φ.contDiff.mul (hh.sub hf)), ?_, ?_, ?_⟩
  · filter_upwards [φ.eventuallyEq_one] with x hx
    rw [hx]
    simp
  · intro x hx
    have hxb : ¬ dist x b < ε := fun h' => hx (hball (Metric.mem_ball.mpr h'))
    rw [not_lt] at hxb
    have : φ x = 0 := hφ0 x (by linarith)
    simp [this]
  · intro n
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hopen : IsOpen {x : ℝ | min ε (dist b a) / 2 < dist x b} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have ha : a ∈ {x : ℝ | min ε (dist b a) / 2 < dist x b} := by
      show min ε (dist b a) / 2 < dist a b
      rw [dist_comm a b]
      linarith
    filter_upwards [hopen.mem_nhds ha] with x hx
    have : φ x = 0 := hφ0 x (le_of_lt hx)
    simp [this]
