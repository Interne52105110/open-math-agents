import OMAStatements.S_mo_296195
import Mathlib

/-!
Transport the payoff valuation of `G = {x | x 1 = 0}` along an automorphism `σ` of the frame
that acts only on the second player's quasistrategies: `σ` pulls them back along the map `π`
swapping the values 0 and 1 of the first move. The transported valuation has the same valid
formulas (by induction on formulas, `σ` being an involution preserving refinement), but it is not
induced by any outcome set: two worlds sharing an outcome are won resp. lost.
-/

open OMA.S_mo_296195 in
theorem OMA.solution : type_of% @OMA.S_mo_296195.main := by
  obtain ⟨π, π0, πs⟩ : ∃ π : Play → Play, (∀ x, π x 0 = Equiv.swap 0 1 (x 0)) ∧
      ∀ x n, π x (n + 1) = x (n + 1) :=
    ⟨fun x n => match n with
      | 0 => Equiv.swap 0 1 (x 0)
      | m + 1 => x (m + 1), fun _ => rfl, fun _ _ => rfl⟩
  have π1 : ∀ x, π x 1 = x 1 := fun x => πs x 0
  have ππ : ∀ x, π (π x) = x := by
    intro x
    funext n
    cases n with
    | zero => rw [π0, π0, Equiv.swap_apply_self]
    | succ m => rw [πs, πs]
  obtain ⟨sh, sh0, shc⟩ : ∃ sh : List ℕ → List ℕ, sh [] = [] ∧
      ∀ a l, sh (a :: l) = Equiv.swap 0 1 a :: l :=
    ⟨fun l => match l with
      | [] => []
      | a :: l => Equiv.swap 0 1 a :: l, rfl, fun _ _ => rfl⟩
  have H : ∀ x n, hist (π x) n = sh (hist x n) := by
    intro x n
    cases n with
    | zero => simp only [hist, List.ofFn_zero, sh0]
    | succ n =>
      show List.ofFn (fun k : Fin (n + 1) => π x k) = sh (List.ofFn fun k : Fin (n + 1) => x k)
      rw [List.ofFn_succ, List.ofFn_succ, shc]
      congr 1
      · exact π0 x
      · refine congrArg List.ofFn (funext fun i => ?_)
        exact πs x i
  have hist1 : ∀ x, hist x 1 = [x 0] := fun x => by simp [hist]
  have P : ∀ r : Rule, π ⁻¹' Allowed true r = Allowed true (fun h => r (sh h)) := by
    intro r
    ext x
    constructor
    · intro h n hn
      cases n with
      | zero => exact absurd hn (by decide)
      | succ m =>
        have h' := h (m + 1) hn
        rw [πs, H] at h'
        exact h'
    · intro h n hn
      cases n with
      | zero => exact absurd hn (by decide)
      | succ m =>
        rw [πs, H]
        exact h (m + 1) hn
  obtain ⟨σ₂, hσ₂⟩ : ∃ f : Quasi true → Quasi true, ∀ s, (f s).val = π ⁻¹' s.val :=
    ⟨fun s => ⟨π ⁻¹' s.val, by
      obtain ⟨r, hr, hs⟩ := s.property
      exact ⟨fun h => r (sh h), fun h => hr _, by rw [hs, P]⟩⟩, fun _ => rfl⟩
  have σ₂σ₂ : ∀ s, σ₂ (σ₂ s) = s := by
    intro s
    apply Subtype.ext
    rw [hσ₂, hσ₂]
    ext x
    simp only [Set.mem_preimage, ππ]
  have mono : ∀ s t, s.val ⊆ t.val → (σ₂ s).val ⊆ (σ₂ t).val := by
    intro s t h
    rw [hσ₂, hσ₂]
    exact Set.preimage_mono h
  obtain ⟨σ, σ1, σ2⟩ : ∃ σ : World → World, (∀ q, (σ q).1 = q.1) ∧ ∀ q, (σ q).2 = σ₂ q.2 :=
    ⟨fun q => (q.1, σ₂ q.2), fun _ => rfl, fun _ => rfl⟩
  have σσ : ∀ q, σ (σ q) = q := by
    intro q
    refine Prod.ext ?_ ?_
    · rw [σ1, σ1]
    · rw [σ2, σ2, σ₂σ₂]
  have R : ∀ i q r, Refines i q r → Refines i (σ q) (σ r) := by
    intro i q r h
    cases i
    · have h : r.1.val ⊆ q.1.val ∧ r.2 = q.2 := h
      show (σ r).1.val ⊆ (σ q).1.val ∧ (σ r).2 = (σ q).2
      exact ⟨by rw [σ1, σ1]; exact h.1, by rw [σ2, σ2, h.2]⟩
    · have h : r.1 = q.1 ∧ r.2.val ⊆ q.2.val := h
      show (σ r).1 = (σ q).1 ∧ (σ r).2.val ⊆ (σ q).2.val
      exact ⟨by rw [σ1, σ1, h.1], by rw [σ2, σ2]; exact mono _ _ h.2⟩
  obtain ⟨G, hG⟩ : ∃ G : Set Play, ∀ x, x ∈ G ↔ x 1 = 0 := ⟨{x | x 1 = 0}, fun _ => Iff.rfl⟩
  refine ⟨G, fun q => Wins G (σ q), fun q => Loses G (σ q), ?_, ?_⟩
  · rintro ⟨G', hG'⟩
    obtain ⟨r₁, n₁, e₁⟩ : ∃ r : Rule, (∀ h, (r h).Nonempty) ∧ ∀ h, r h = {0} :=
      ⟨fun _ => {0}, fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    obtain ⟨r₂, n₂, a₂, b₂, c₂⟩ : ∃ r : Rule, (∀ h, (r h).Nonempty) ∧ r [1] = {0} ∧
        r [0] = {5} ∧ ∀ h, h ≠ [0] → h ≠ [1] → r h = Set.univ :=
      ⟨fun h => if h = [1] then {0} else if h = [0] then {5} else Set.univ,
        fun h => by dsimp only; split_ifs; exacts [⟨0, rfl⟩, ⟨5, rfl⟩, ⟨0, trivial⟩],
        by simp, by simp, fun h h0 h1 => by simp [h0, h1]⟩
    obtain ⟨r₃, n₃, a₃, b₃, c₃⟩ : ∃ r : Rule, (∀ h, (r h).Nonempty) ∧ r [1] = {5} ∧
        r [0] = {5} ∧ ∀ h, h ≠ [0] → h ≠ [1] → r h = Set.univ :=
      ⟨fun h => if h = [1] ∨ h = [0] then {5} else Set.univ,
        fun h => by dsimp only; split_ifs; exacts [⟨5, rfl⟩, ⟨0, trivial⟩],
        by simp, by simp, fun h h0 h1 => by simp [h0, h1]⟩
    obtain ⟨q₁, hq₁⟩ : ∃ q : Quasi false, q.val = Allowed false r₁ := ⟨⟨_, r₁, n₁, rfl⟩, rfl⟩
    obtain ⟨q₂, hq₂⟩ : ∃ q : Quasi true, q.val = Allowed true r₂ := ⟨⟨_, r₂, n₂, rfl⟩, rfl⟩
    obtain ⟨q₃, hq₃⟩ : ∃ q : Quasi true, q.val = Allowed true r₃ := ⟨⟨_, r₃, n₃, rfl⟩, rfl⟩
    obtain ⟨x₀, x1, xn⟩ : ∃ x : Play, x 1 = 5 ∧ ∀ n, n ≠ 1 → x n = 0 :=
      ⟨fun n => if n = 1 then 5 else 0, rfl, fun _ hn => if_neg hn⟩
    have A1 : x₀ ∈ Allowed false r₁ := by
      intro n hn
      have h1 : n ≠ 1 := by
        rintro rfl
        exact absurd hn (by decide)
      rw [xn n h1, e₁]
      exact Set.mem_singleton _
    have A2 : ∀ r : Rule, r [0] = {5} → (∀ h, h ≠ [0] → h ≠ [1] → r h = Set.univ) →
        x₀ ∈ Allowed true r := by
      intro r b c n _
      by_cases h1 : n = 1
      · subst h1
        rw [hist1, xn 0 (by decide), b, x1]
        exact Set.mem_singleton _
      · have hl : (hist x₀ n).length = n := List.length_ofFn
        have ne0 : hist x₀ n ≠ [0] := by
          intro h
          rw [h] at hl
          exact h1 hl.symm
        have ne1 : hist x₀ n ≠ [1] := by
          intro h
          rw [h] at hl
          exact h1 hl.symm
        rw [xn n h1, c _ ne0 ne1]
        exact Set.mem_univ _
    have Ww : Wins G (σ (q₁, q₂)) := by
      show (σ (q₁, q₂)).1.val ∩ (σ (q₁, q₂)).2.val ⊆ G
      rw [σ1, σ2, hσ₂, hq₁, hq₂]
      rintro y ⟨hy1, hy2⟩
      have h0 := hy1 0 (by decide)
      rw [e₁] at h0
      have y0 : y 0 = 0 := h0
      have h3 := hy2 1 (by decide)
      rw [hist1, π0, y0, Equiv.swap_apply_left, a₂, π1] at h3
      exact (hG y).mpr h3
    have Lw : Loses G (σ (q₁, q₃)) := by
      show (σ (q₁, q₃)).1.val ∩ (σ (q₁, q₃)).2.val ⊆ Gᶜ
      rw [σ1, σ2, hσ₂, hq₁, hq₃]
      rintro y ⟨hy1, hy2⟩
      have h0 := hy1 0 (by decide)
      rw [e₁] at h0
      have y0 : y 0 = 0 := h0
      have h3 := hy2 1 (by decide)
      rw [hist1, π0, y0, Equiv.swap_apply_left, a₃, π1] at h3
      have h4 : y 1 = 5 := h3
      rw [Set.mem_compl_iff, hG]
      omega
    have m1 : x₀ ∈ Outcomes (q₁, q₂) := by
      show x₀ ∈ (q₁, q₂).1.val ∩ (q₁, q₂).2.val
      rw [hq₁, hq₂]
      exact Set.mem_inter A1 (A2 r₂ b₂ c₂)
    have m2 : x₀ ∈ Outcomes (q₁, q₃) := by
      show x₀ ∈ (q₁, q₃).1.val ∩ (q₁, q₃).2.val
      rw [hq₁, hq₃]
      exact Set.mem_inter A1 (A2 r₃ b₃ c₃)
    have g1 : x₀ ∈ G' := ((hG' (q₁, q₂)).1.mp Ww) m1
    have g2 : x₀ ∈ G'ᶜ := ((hG' (q₁, q₃)).2.mp Lw) m2
    exact g2 g1
  · have B : ∀ (a : Formula) (q : World),
        Holds (fun q => Wins G (σ q)) (fun q => Loses G (σ q)) a q ↔
          Holds (Wins G) (Loses G) a (σ q) := by
      intro a
      induction a with
      | win | lose | bot => exact fun _ => Iff.rfl
      | imp a b iha ihb =>
        intro q
        simp only [Holds]
        exact imp_congr (iha q) (ihb q)
      | box i a ih =>
        intro q
        simp only [Holds]
        constructor
        · intro h r' hr'
          have h1 := R i _ _ hr'
          rw [σσ] at h1
          have h2 := (ih (σ r')).mp (h _ h1)
          rw [σσ] at h2
          exact h2
        · intro h r hr
          exact (ih r).mpr (h _ (R i _ _ hr))
    intro a
    constructor
    · intro h q
      have h2 := (B a (σ q)).mp (h (σ q))
      rw [σσ] at h2
      exact h2
    · intro h q
      exact (B a q).mpr (h (σ q))
