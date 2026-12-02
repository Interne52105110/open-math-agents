import OMAStatements.S_mo_235072
import Mathlib

/-!
The mediant descent commutes with integer linear maps of fractions; the maps (a,b) ↦ (a,a+b)
and (a,b) ↦ (b,2b-a) send the start pair (0,1),(1,1) to the pairs reached after one step
false or true, giving the two recurrences. Dyadic values lie in (0,1), which gives
injectivity by comparing with 1/2, and existence follows by induction on n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235072.main := by
  have hL : ∀ (p q r s : ℤ) (w : List Bool) (u v : OMA.S_mo_235072.Frac),
      OMA.S_mo_235072.descend w (p*u.1+q*u.2, r*u.1+s*u.2) (p*v.1+q*v.2, r*v.1+s*v.2) =
      (p*(OMA.S_mo_235072.descend w u v).1 + q*(OMA.S_mo_235072.descend w u v).2,
        r*(OMA.S_mo_235072.descend w u v).1 + s*(OMA.S_mo_235072.descend w u v).2) := by
    intro p q r s w
    induction w with
    | nil =>
      intro u v
      exact Prod.ext (by simp only [OMA.S_mo_235072.descend, OMA.S_mo_235072.mediant]; ring)
        (by simp only [OMA.S_mo_235072.descend, OMA.S_mo_235072.mediant]; ring)
    | cons b w ih =>
      intro u v
      have hm : OMA.S_mo_235072.mediant (p*u.1+q*u.2, r*u.1+s*u.2) (p*v.1+q*v.2, r*v.1+s*v.2) =
          (p*(OMA.S_mo_235072.mediant u v).1+q*(OMA.S_mo_235072.mediant u v).2,
            r*(OMA.S_mo_235072.mediant u v).1+s*(OMA.S_mo_235072.mediant u v).2) :=
        Prod.ext (by simp only [OMA.S_mo_235072.mediant]; ring)
          (by simp only [OMA.S_mo_235072.mediant]; ring)
      cases b
      · simp only [OMA.S_mo_235072.descend]
        rw [hm]
        exact ih u (OMA.S_mo_235072.mediant u v)
      · simp only [OMA.S_mo_235072.descend]
        rw [hm]
        exact ih (OMA.S_mo_235072.mediant u v) v
  have hPos : ∀ (w : List Bool) (u v : OMA.S_mo_235072.Frac),
      (0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ 0 < u.2) → (0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ 0 < v.2) →
      (0 ≤ (OMA.S_mo_235072.descend w u v).1 ∧
        (OMA.S_mo_235072.descend w u v).1 ≤ (OMA.S_mo_235072.descend w u v).2 ∧
        0 < (OMA.S_mo_235072.descend w u v).2) := by
    intro w
    induction w with
    | nil =>
      intro u v hu hv
      obtain ⟨h1, h2, h3⟩ := hu
      obtain ⟨h4, h5, h6⟩ := hv
      simp only [OMA.S_mo_235072.descend, OMA.S_mo_235072.mediant]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    | cons b w ih =>
      intro u v hu hv
      have hm : 0 ≤ (OMA.S_mo_235072.mediant u v).1 ∧
          (OMA.S_mo_235072.mediant u v).1 ≤ (OMA.S_mo_235072.mediant u v).2 ∧
          0 < (OMA.S_mo_235072.mediant u v).2 := by
        obtain ⟨h1, h2, h3⟩ := hu
        obtain ⟨h4, h5, h6⟩ := hv
        simp only [OMA.S_mo_235072.mediant]
        refine ⟨?_, ?_, ?_⟩ <;> omega
      cases b
      · exact ih u (OMA.S_mo_235072.mediant u v) hu hm
      · exact ih (OMA.S_mo_235072.mediant u v) v hm hv
  have hD : ∀ w, 0 < OMA.S_mo_235072.dyadic w ∧ OMA.S_mo_235072.dyadic w < 1 := by
    intro w
    induction w with
    | nil => norm_num [OMA.S_mo_235072.dyadic]
    | cons b w ih =>
      obtain ⟨h1, h2⟩ := ih
      cases b <;> simp only [OMA.S_mo_235072.dyadic] <;> constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [OMA.S_mo_235072.box, OMA.S_mo_235072.descend, OMA.S_mo_235072.mediant,
      OMA.S_mo_235072.value]
  · intro w
    have h := hL 1 0 1 1 w (0,1) (1,1)
    have hp := hPos w (0,1) (1,1) (by norm_num) (by norm_num)
    rcases hd : OMA.S_mo_235072.descend w (0,1) (1,1) with ⟨p, q⟩
    rw [hd] at h hp
    obtain ⟨h1, h2, h3⟩ := hp
    simp only at h1 h2 h3
    have e : OMA.S_mo_235072.descend (false :: w) (0,1) (1,1) = (p, p+q) := by
      rw [show OMA.S_mo_235072.descend (false :: w) (0,1) (1,1) =
        OMA.S_mo_235072.descend w (0,1) (1,2) from rfl]
      simpa using h
    have hq : (q:ℚ) ≠ 0 := by exact_mod_cast h3.ne'
    have hpq : (p:ℚ) + q ≠ 0 := by
      have : (0:ℚ) < p + q := by exact_mod_cast (by omega : (0:ℤ) < p + q)
      exact this.ne'
    simp only [OMA.S_mo_235072.box]
    rw [e, hd]
    simp only [OMA.S_mo_235072.value]
    push_cast
    field_simp
    ring
  · intro w
    have h := hL 0 1 (-1) 2 w (0,1) (1,1)
    have hp := hPos w (0,1) (1,1) (by norm_num) (by norm_num)
    rcases hd : OMA.S_mo_235072.descend w (0,1) (1,1) with ⟨p, q⟩
    rw [hd] at h hp
    obtain ⟨h1, h2, h3⟩ := hp
    simp only at h1 h2 h3
    have e : OMA.S_mo_235072.descend (true :: w) (0,1) (1,1) = (q, -p + 2*q) := by
      rw [show OMA.S_mo_235072.descend (true :: w) (0,1) (1,1) =
        OMA.S_mo_235072.descend w (1,2) (1,1) from rfl]
      simpa using h
    have hq : (q:ℚ) ≠ 0 := by exact_mod_cast h3.ne'
    have hpq : -(p:ℚ) + 2*q ≠ 0 := by
      have : (0:ℚ) < -p + 2*q := by exact_mod_cast (by omega : (0:ℤ) < -p + 2*q)
      exact this.ne'
    simp only [OMA.S_mo_235072.box]
    rw [e, hd]
    simp only [OMA.S_mo_235072.value]
    push_cast
    field_simp
    ring
  · intro a
    induction a with
    | nil =>
      intro b h
      cases b with
      | nil => rfl
      | cons c b =>
        exfalso
        cases c <;> simp only [OMA.S_mo_235072.dyadic] at h <;> linarith [(hD b).1, (hD b).2]
    | cons c a ih =>
      intro b h
      cases b with
      | nil =>
        exfalso
        cases c <;> simp only [OMA.S_mo_235072.dyadic] at h <;> linarith [(hD a).1, (hD a).2]
      | cons c' b =>
        have ha1 := (hD a).1
        have ha2 := (hD a).2
        have hb1 := (hD b).1
        have hb2 := (hD b).2
        cases c <;> cases c'
        · have h' : OMA.S_mo_235072.dyadic a = OMA.S_mo_235072.dyadic b := by
            simp only [OMA.S_mo_235072.dyadic] at h
            linarith
          rw [ih h']
        · exfalso
          simp only [OMA.S_mo_235072.dyadic] at h
          linarith
        · exfalso
          simp only [OMA.S_mo_235072.dyadic] at h
          linarith
        · have h' : OMA.S_mo_235072.dyadic a = OMA.S_mo_235072.dyadic b := by
            simp only [OMA.S_mo_235072.dyadic] at h
            linarith
          rw [ih h']
  · intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by simpa using hk
      exact ⟨[], by norm_num [OMA.S_mo_235072.dyadic]⟩
    | succ n ih =>
      intro k hk
      have h2 : 2^(n+1) = 2^n*2 := pow_succ 2 n
      by_cases h : k < 2^n
      · obtain ⟨w, hw⟩ := ih k h
        refine ⟨false :: w, ?_⟩
        simp only [OMA.S_mo_235072.dyadic]
        rw [hw]
        push_cast
        field_simp
        ring
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2^n := ⟨k - 2^n, by omega⟩
        obtain ⟨w, hw⟩ := ih k' (by omega)
        refine ⟨true :: w, ?_⟩
        simp only [OMA.S_mo_235072.dyadic]
        rw [hw]
        push_cast
        field_simp
        ring
