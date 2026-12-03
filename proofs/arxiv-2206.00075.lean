import OMAStatements.S_arxiv_2206_00075
import Mathlib

/-!
Write g = gcd M N, M = g m, N = g n with m, n coprime, so the content of (r, k, l) is
r + g (m k - n l) with 0 ≤ r < g. Injectivity: g divides r - r' so r = r', then n divides
m (k - k') hence k - k', and k, k' lie in a window of length n. Surjectivity: r = t % g,
q = t / g, Bezout u m + v n = 1, k = the representative of q u in [b, b + n), explicit l.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  have hg : 0 < ((M.gcd N : ℕ) : ℤ) := by
    have := Int.gcd_pos_of_ne_zero_left N hM.ne'
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.gcd_dvd_left M N
  obtain ⟨n, hn⟩ := Int.gcd_dvd_right M N
  have hmd : M / (M.gcd N : ℤ) = m := by
    have h0 := Int.mul_ediv_cancel_left m hg.ne'
    rwa [← hm] at h0
  have hnd : N / (M.gcd N : ℤ) = n := by
    have h0 := Int.mul_ediv_cancel_left n hg.ne'
    rwa [← hn] at h0
  have hcop : IsCoprime m n := by
    have h0 : IsCoprime (M / (M.gcd N : ℤ)) (N / (M.gcd N : ℤ)) := isCoprime_div_gcd_div_gcd hN.ne'
    rwa [hmd, hnd] at h0
  have hnpos : 0 < n := by
    by_contra hc
    nlinarith
  constructor
  · rintro ⟨r, ⟨k, hk⟩, l⟩ ⟨r', ⟨k', hk'⟩, l'⟩ h
    simp only [OMA.S_arxiv_2206_00075.content] at h
    rw [hnd, Set.mem_Ico] at hk hk'
    have hr0 : (0 : ℤ) ≤ ((r : ℕ) : ℤ) := Int.natCast_nonneg _
    have hr0' : (0 : ℤ) ≤ ((r' : ℕ) : ℤ) := Int.natCast_nonneg _
    have hr1 : ((r : ℕ) : ℤ) < (M.gcd N : ℤ) := by exact_mod_cast r.isLt
    have hr1' : ((r' : ℕ) : ℤ) < (M.gcd N : ℤ) := by exact_mod_cast r'.isLt
    have h1 : ((r : ℕ) : ℤ) - ((r' : ℕ) : ℤ) = (M.gcd N : ℤ) * (m * (k' - k) - n * (l' - l)) := by
      linear_combination h + (k' - k) * hm - (l' - l) * hn
    have hz : m * (k' - k) - n * (l' - l) = 0 := by
      rcases lt_trichotomy (m * (k' - k) - n * (l' - l)) 0 with hz | hz | hz
      · nlinarith
      · exact hz
      · nlinarith
    have hr : ((r : ℕ) : ℤ) = ((r' : ℕ) : ℤ) := by
      rw [hz, mul_zero] at h1
      linarith
    have h3 : n ∣ (k' - k) * m := ⟨l' - l, by linear_combination hz⟩
    obtain ⟨w, hw⟩ := hcop.symm.dvd_of_dvd_mul_right h3
    have hw0 : w = 0 := by
      rcases lt_trichotomy w 0 with h4 | h4 | h4
      · nlinarith
      · exact h4
      · nlinarith
    have hkk : k = k' := by
      rw [hw0, mul_zero] at hw
      linarith
    subst hkk
    have hll : l = l' := by
      have h5 : n * (l' - l) = 0 := by linarith
      rcases mul_eq_zero.mp h5 with h6 | h6
      · omega
      · linarith
    subst hll
    have hrr : r = r' := Fin.ext (by exact_mod_cast hr)
    subst hrr
    rfl
  · intro t
    obtain ⟨u, v, huv⟩ := hcop
    have e := Int.emod_add_ediv_mul t (M.gcd N : ℤ)
    have e0 := Int.emod_nonneg t hg.ne'
    have e1 := Int.emod_lt_of_pos t hg
    have f := Int.emod_add_ediv_mul (t / (M.gcd N : ℤ) * u - b) n
    have f0 := Int.emod_nonneg (t / (M.gcd N : ℤ) * u - b) hnpos.ne'
    have f1 := Int.emod_lt_of_pos (t / (M.gcd N : ℤ) * u - b) hnpos
    refine ⟨(⟨(t % (M.gcd N : ℤ)).toNat, ?_⟩,
      ⟨t / (M.gcd N : ℤ) * u - n * ((t / (M.gcd N : ℤ) * u - b) / n), ?_⟩,
      -(v * (t / (M.gcd N : ℤ))) - m * ((t / (M.gcd N : ℤ) * u - b) / n)), ?_⟩
    · generalize t % (M.gcd N : ℤ) = s at e0 e1
      omega
    · rw [hnd, Set.mem_Ico]
      constructor <;> linarith
    · simp only [OMA.S_arxiv_2206_00075.content]
      rw [Int.toNat_of_nonneg e0]
      linear_combination e + (t / (M.gcd N : ℤ) * u - n * ((t / (M.gcd N : ℤ) * u - b) / n)) * hm
        - (-(v * (t / (M.gcd N : ℤ))) - m * ((t / (M.gcd N : ℤ) * u - b) / n)) * hn
        + (M.gcd N : ℤ) * (t / (M.gcd N : ℤ)) * huv
