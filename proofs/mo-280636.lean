import OMAStatements.S_mo_280636
import Mathlib

/-!
Quadratic changes of parameter force both coordinates of the finite support
to be endpoints. Reversal then makes the two projections equal, contradicting
the prescribed boundary.
-/

open OMA.S_mo_280636 in
open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280636.main) := by
  classical
  rintro ⟨D⟩
  have hi : SmoothOnInterval id := ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiff_id.contDiffOn⟩
  let L := D.left id
  have inv (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (h : IntervalDiffeomorphism f g) :
      Finsupp.mapDomain (pairMap f) L = L := by
    simpa [L] using (D.natural id f hi hf).1.symm.trans
      (show D.left (f ∘ id) = D.left id from (D.reparametrize id f g hi h).1)
  let F (b x : ℝ) := (x ^ 2 + b * x) / (b + 1)
  have stable (b : ℝ) (hb : 0 < b) (p : ℝ × ℝ) (hp : p ∈ L.support) :
      pairMap (F b) p ∈ L.support := by
    let G (y : ℝ) := (Real.sqrt (b ^ 2 + 4 * (b + 1) * y) - b) / 2
    have hf : ContDiff ℝ ∞ (F b) := by unfold F; fun_prop
    have pos (x : ℝ) (hx : x ∈ UnitInterval) : 0 < b ^ 2 + 4 * (b + 1) * x := by
      have := hx.1
      positivity
    have h : IntervalDiffeomorphism (F b) G := by
      refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, hf.contDiffOn⟩,
        ⟨{x | 0 < b ^ 2 + 4 * (b + 1) * x}, isOpen_lt continuous_const (by fun_prop),
          fun x hx => pos x hx, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro x hx
        change 0 < b ^ 2 + 4 * (b + 1) * x at hx
        unfold G
        fun_prop (disch := exact hx.ne')
      · rintro x ⟨h0,h1⟩
        unfold F
        exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by nlinarith)⟩
      · intro x hx
        have hsq := Real.sq_sqrt (pos x hx).le
        have hn := Real.sqrt_nonneg (b ^ 2 + 4 * (b + 1) * x)
        obtain ⟨h0,h1⟩ := hx
        unfold G
        constructor <;> nlinarith
      · intro x hx
        have hx0 := hx.1
        change G (F b x) = x
        unfold G F
        rw [show b ^ 2 + 4 * (b + 1) * ((x ^ 2 + b * x) / (b + 1)) = (2*x+b)^2 by
          field_simp; ring, Real.sqrt_sq (by positivity)]
        ring
      · intro x hx
        unfold F G
        rw [div_eq_iff (by positivity)]
        nlinarith [Real.sq_sqrt (pos x hx).le]
    have sub : L.support ⊆ L.support.image (pairMap (F b)) := by
      have hh := Finsupp.mapDomain_support (s := L) (f := pairMap (F b))
      rwa [inv _ _ hf h] at hh
    exact (Finset.eq_of_subset_of_card_le sub Finset.card_image_le).symm ▸
      Finset.mem_image_of_mem (pairMap (F b)) hp
  have ends (x : ℝ) (s : Finset ℝ) (h : ∀ b : ℝ, 0 < b → F b x ∈ s) :
      x = 0 ∨ x = 1 := by
    by_contra! hn
    let f : ℕ → ↥s := fun n => ⟨F (n+1) x, h _ (by positivity)⟩
    have inj : Function.Injective f := by
      intro n m he
      have e : F (n+1) x = F (m+1) x := congrArg Subtype.val he
      unfold F at e
      rw [div_eq_div_iff (by positivity) (by positivity)] at e
      have ee : ((n : ℝ) - m) * x * (x-1) = 0 := by linear_combination -e
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ee).resolve_right
        (sub_ne_zero.mpr hn.2))).resolve_right hn.1)
    have : Finite ℕ := Finite.of_injective f inj
    exact not_finite ℕ
  let r := fun x : ℝ => 1 - x
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hs : SmoothOnInterval r := ⟨Set.univ, isOpen_univ, Set.subset_univ _, hr.contDiffOn⟩
  have hm : Set.MapsTo r UnitInterval UnitInterval := by
    rintro x ⟨h0,h1⟩
    exact ⟨by unfold r; linarith, by unfold r; linarith⟩
  have hl : Set.LeftInvOn r r UnitInterval := fun x _ => by simp [r]
  have hrL := inv r r hr ⟨hs,hs,hm,hm,hl,hl⟩
  have he (p : ℝ × ℝ) : L (pairMap r p) = L p := by
    have hinj : Function.Injective (pairMap r) :=
      Function.LeftInverse.injective (g := pairMap r) (fun q => by simp [pairMap,r])
    exact (congrArg (fun v : Coefficients => v (pairMap r p)) hrL.symm).trans
      (Finsupp.mapDomain_apply hinj L p)
  have e1 : L (1,1) = L (0,0) := by simpa [pairMap,r] using he (0,0)
  have e2 : L (1,0) = L (0,1) := by simpa [pairMap,r] using he (0,1)
  have expL : L = Finsupp.single (0,0) (L (0,0)) + Finsupp.single (0,1) (L (0,1)) +
      Finsupp.single (1,0) (L (0,1)) + Finsupp.single (1,1) (L (0,0)) := by
    ext ⟨x,y⟩
    by_cases h : (x,y) ∈ L.support
    · have h1 := ends x (L.support.image Prod.fst) (fun b hb =>
        Finset.mem_image_of_mem Prod.fst (stable b hb _ h))
      have h2 := ends y (L.support.image Prod.snd) (fun b hb =>
        Finset.mem_image_of_mem Prod.snd (stable b hb _ h))
      rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> simp [e1,e2]
    · have hz := Finsupp.notMem_support_iff.mp h
      by_cases hx : x = 0 ∨ x = 1
      · by_cases hy : y = 0 ∨ y = 1
        · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [e1,e2]
        · push Not at hy
          simp [hz,Ne.symm hy.1,Ne.symm hy.2]
      · push Not at hx
        simp [hz,Ne.symm hx.1,Ne.symm hx.2]
  have eq : Finsupp.mapDomain Prod.snd L = Finsupp.mapDomain Prod.fst L := by
    rw [expL]
    simp only [Finsupp.mapDomain_add,Finsupp.mapDomain_single]
    ac_rfl
  have hh := congrArg (Finsupp.mapDomain Prod.snd) (D.boundary id hi)
  rw [Finsupp.mapDomain_add, D.colSum id hi, eq, D.rowSum id hi] at hh
  simpa [diagonalPoint,Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.single_apply]
    using congrArg (fun v : ℝ →₀ ZMod 2 => v 0) hh
