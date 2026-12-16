import OMAStatements.S_mo_223580
import Mathlib

/-!
Pair chains with arbitrary test functions to compute boundaries by induction.
The accumulated commutator terms telescope. The adjugate of the pairing
matrix gives the dual cycles, and the explicit examples reduce to arithmetic.
-/

open OMA.S_mo_223580 in
theorem OMA.solution : type_of% @OMA.S_mo_223580.main := by
  have dual (G : GroupData) (c : G.carrier → G.carrier → Int) (f : G.carrier → Int)
      (h : ∀ a b, c a b = f b - f (G.mul a b) + f a) (z : BarChain2 G) :
      evalChain2 G c z = evalChain1 G f (barD2 G z) := by
    induction z with
    | nil => rfl
    | cons t z ih =>
      rcases t with ⟨k,a,b⟩
      simp only [evalChain2, barD2, evalChain1, ih, h]
      ring
  have vanish (G : GroupData) (c z) (hc : IsCocycle2 G c) (hz : IsBarBoundary2 G z) :
      evalChain2 G c z = 0 := by
    obtain ⟨w, hw⟩ := hz
    rw [hw]
    clear hw
    induction w with
    | nil => rfl
    | cons t w ih =>
      rcases t with ⟨k,a,b,d⟩
      simp only [barD3, evalChain2, ih]
      linear_combination k * hc a b d
  have cob (G : GroupData) (c z) (hc : IsCoboundary2 G c) (hz : IsBarCycle2 G z) :
      evalChain2 G c z = 0 := by
    obtain ⟨f,h⟩ := hc
    exact (dual G c f h z).trans (hz f)
  have pushE (G H : GroupData) (f : GroupHom G H) (c z) :
      evalChain2 G (pullbackCocycle2 f c) z = evalChain2 H c (pushChain2 f z) := by
    induction z with
    | nil => rfl
    | cons t z ih =>
      rcases t with ⟨k,a,b⟩
      unfold pushChain2 at *
      simp only [List.map_cons, evalChain2, ih]
      rfl
  have surf (G : GroupData) (pairs) (h : commProdAux G G.one pairs = G.one) :
      IsBarCycle2 G (surfaceBarCycle G pairs) := by
    intro f
    have aux (l : List (G.carrier × G.carrier)) (x : G.carrier) :
        evalChain1 G f (barD2 G (surfaceBarChainAux G x l)) =
          f x - f (commProdAux G x l) := by
      induction l generalizing x with
      | nil => simp [surfaceBarChainAux, barD2, evalChain1, commProdAux]
      | cons t l ih =>
        rcases t with ⟨a,b⟩
        simp only [surfaceBarChainAux, commBarChain, List.cons_append, List.nil_append,
          barD2, evalChain1, ih, commProdAux, groupComm, G.mul_inv, G.one_mul]
        ring
    exact (aux pairs G.one).trans (by rw [h, sub_self])
  have tor (G : GroupData) (a b) (h : G.mul a b = G.mul b a) :
      IsBarCycle2 G (torusBarCycle G a b) := by
    intro f
    simp only [torusBarCycle, barD2, evalChain1, h]
    ring
  have lin (G : GroupData) (c) (m n : Int) (x y : BarChain2 G) :
      evalChain2 G c (addChain2 (scaleChain2 m x) (scaleChain2 n y)) =
        m * evalChain2 G c x + n * evalChain2 G c y := by
    unfold addChain2 scaleChain2
    induction x with
    | nil =>
      simp only [List.map_nil, List.nil_append, evalChain2, mul_zero, zero_add]
      induction y with
      | nil => simp [evalChain2]
      | cons t y ih =>
        rcases t with ⟨k,a,b⟩
        simp only [List.map_cons, evalChain2, ih]
        ring
    | cons t x ih =>
      rcases t with ⟨k,a,b⟩
      simp only [List.map_cons, List.cons_append, evalChain2, ih]
      ring
  have cyc (G : GroupData) (x y) (hx : IsBarCycle2 G x) (hy : IsBarCycle2 G y) (m n : Int) :
      IsBarCycle2 G (addChain2 (scaleChain2 m x) (scaleChain2 n y)) := by
    intro f
    let c := fun a b => f b - f (G.mul a b) + f a
    have e := dual G c f (fun _ _ => rfl)
    rw [← e, lin, e, e, hx f, hy f, mul_zero, mul_zero, add_zero]
  refine ⟨?_, ?_, fun G => ⟨surf G, tor G⟩, ?_, ?_, ?_⟩
  · intro G
    refine ⟨?_, vanish G, cob G⟩
    intro w f
    rw [← dual G (fun a b => f b - f (G.mul a b) + f a) f (fun _ _ => rfl)]
    apply vanish
    · intro a b d
      simp only [G.mul_assoc]
      ring
    · exact ⟨w, fun _ => rfl⟩
  · intro G H f
    refine ⟨?_, ?_, pushE G H f⟩
    · intro z hz g
      rw [← dual H (fun a b => g b - g (H.mul a b) + g a) g (fun _ _ => rfl), ← pushE]
      exact cob G _ z ⟨fun a => g (f.toFun a), by
        intro a b
        simp only [pullbackCocycle2, f.map_mul]⟩ hz
    · intro c hc a b d
      simp only [pullbackCocycle2, f.map_mul]
      exact hc _ _ _
  · intro F G H i p s z h hz
    rw [← pushE]
    exact cob F _ z ⟨fun _ => s H.one H.one, by
      intro a b
      simp [pullbackCocycle2, h]⟩ hz
  · intro G e s x y he hs hx hy
    dsimp only
    constructor
    · intro hd
      constructor
      · intro m n h
        have u := vanish G _ _ he h
        have v := vanish G _ _ hs h
        rw [lin] at u v
        constructor
        · apply (mul_eq_zero.mp (show m * (evalChain2 G e x * evalChain2 G s y -
              evalChain2 G e y * evalChain2 G s x) = 0 by
            linear_combination evalChain2 G s y * u - evalChain2 G e y * v)).resolve_right hd
        · apply (mul_eq_zero.mp (show n * (evalChain2 G e x * evalChain2 G s y -
              evalChain2 G e y * evalChain2 G s x) = 0 by
            linear_combination evalChain2 G e x * v - evalChain2 G s x * u)).resolve_right hd
      · intro m n h
        have aux (z) (hz : IsBarCycle2 G z) :
            m * evalChain2 G e z + n * evalChain2 G s z = 0 := by
          apply Eq.trans _ (cob G _ z h hz)
          clear hz
          induction z with
          | nil => simp [evalChain2]
          | cons t z ih =>
            rcases t with ⟨k,a,b⟩
            simp only [evalChain2]
            linear_combination ih
        constructor
        · exact (mul_eq_zero.mp (show m * (evalChain2 G e x * evalChain2 G s y -
              evalChain2 G e y * evalChain2 G s x) = 0 by
            linear_combination evalChain2 G s y * aux x hx - evalChain2 G s x * aux y hy)).resolve_right hd
        · exact (mul_eq_zero.mp (show n * (evalChain2 G e x * evalChain2 G s y -
              evalChain2 G e y * evalChain2 G s x) = 0 by
            linear_combination evalChain2 G e x * aux y hy - evalChain2 G e y * aux x hx)).resolve_right hd
    · intro h
      let d := evalChain2 G e x * evalChain2 G s y - evalChain2 G e y * evalChain2 G s x
      have hd : d * d = 1 := by
        change d = 1 ∨ d = -1 at h
        rcases h with h | h <;> rw [h] <;> norm_num
      refine ⟨_, _, cyc G x y hx hy (d * evalChain2 G s y) (-d * evalChain2 G s x),
        cyc G x y hx hy (-d * evalChain2 G e y) (d * evalChain2 G e x), ?_, ?_, ?_, ?_⟩
      all_goals rw [lin]
      · unfold d at *
        linear_combination hd
      · ring
      · ring
      · unfold d at *
        linear_combination hd
  · have hf := surf modelGammaGroup modelFiberSurfacePairs (by rfl)
    have hb := tor modelGammaGroup modelBaseGenA modelBaseGenB (by rfl)
    refine ⟨⟨(⟨⟨1,0,0⟩,0,0⟩ : ModelGamma), (⟨⟨0,1,0⟩,0,0⟩ : ModelGamma),
      by intro h; exact absurd (congrArg (fun t : ModelGamma => t.fiber.z) h) (by decide)⟩,
      fun _ => rfl, ?_, ?_, ?_, hf, hb, rfl, rfl, rfl, rfl, _, _,
      cyc _ _ _ hf hb (-1) 0, hb, rfl, rfl, rfl, rfl⟩
    · have half (x : Int) : x * (x - 1) / 2 * 2 = x * (x - 1) := by
        have h : 2 ∣ x * (x - 1) := by
          rcases (show 2 ∣ x ∨ 2 ∣ x - 1 by omega) with h | h
          · exact dvd_mul_of_dvd_left h _
          · exact dvd_mul_of_dvd_right h _
        exact Int.ediv_mul_cancel h
      intro (a : ModelGamma) (b : ModelGamma) (c : ModelGamma)
      simp only [modelEulerCocycle, modelGammaGroup, modelGammaMul, heisEulerCocycle, heis3Mul]
      apply mul_left_cancel₀ (show (2 : Int) ≠ 0 by decide)
      linear_combination c.fiber.y * (half b.fiber.x - half (a.fiber.x + b.fiber.x) + half a.fiber.x)
    · intro a b c
      simp only [baseMeyerCocycle, z2Group]
      ring
    · exact ⟨by intro h; exact absurd (congrArg (fun t : ModelGamma => t.fiber.z) h) (by decide),
        by intro h; exact absurd (congrArg (fun t : ModelGamma => t.fiber.z) h) (by decide), rfl⟩
