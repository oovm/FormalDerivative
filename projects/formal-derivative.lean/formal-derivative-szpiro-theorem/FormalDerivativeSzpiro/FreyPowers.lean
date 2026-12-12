import FormalDerivativeSzpiro.FactorBudget

/-! The primitive Frey identity for 1 + (6^n - 1) = 6^n. -/
namespace FormalDerivative.Szpiro.FreyPowers
open scoped Classical

def once (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors with N.factorization p = 1, p

theorem once_pos (N : ℕ) : 0 < once N :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos

theorem once_dvd {N p : ℕ} (h : N.factorization p = 1) : p ∣ once N := by
  have hm : p ∈ N.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h]
    decide
  exact Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_filter.mpr ⟨hm,h⟩)

theorem rad_square {D : ℤ} {N : ℕ} (hn : 0 < N)
    (hs : ∀ p : ℕ, p.Prime → p ∣ D.natAbs → p ∣ 6 ∨ p ∣ N) :
    (absRad D)^2 ∣ 6^2 * (N * once N) := by
  have ho := once_pos N
  have hd := absRad_pos D
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul hn.ne' ho.ne', Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, absRad_order]
  by_cases h : D.natAbs.factorization p = 0
  · simp [h]
  have hm : p ∈ D.natAbs.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact h
  obtain ⟨hp,hpD,_⟩ := Nat.mem_primeFactors.mp hm
  simp only [h, ↓reduceIte]
  rcases hs p hp hpD with h6|hN
  · have := (hp.dvd_iff_one_le_factorization (by decide : 6 ≠ 0)).mp h6
    omega
  · have := (hp.dvd_iff_one_le_factorization hn.ne').mp hN
    by_cases he : N.factorization p = 1
    · have := (hp.dvd_iff_one_le_factorization ho.ne').mp (once_dvd he)
      omega
    · omega

theorem frey_identity (m : ℤ) :
    (4*m^2-2*m+1)^3 - ((2*m+1)*(4*m-1)*(m-1))^2 = 27*m^2*(2*m-1)^2 := by
  ring

theorem frey_data {m N : ℕ} (hm : 3 ≤ m) (h3 : 3 ∣ m) (he : N+1 = 2*m) :
    ∃ (T : PrimitiveDifference) (u v : ℤ),
      T.A = u^3 ∧ T.B = v^2 ∧ T.C.natAbs = 27*m^2*N^2 := by
  let u : ℤ := 4*(m:ℤ)^2-2*m+1
  let v : ℤ := (2*(m:ℤ)+1)*(4*m-1)*(m-1)
  have hm' : (3:ℤ) ≤ m := by exact_mod_cast hm
  have hu : 0 < u := by unfold u; nlinarith
  have hv : 0 < v := by
    unfold v
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hn : 0 < N := by omega
  have hrel : u^3 - v^2 = (↑(27*m^2*N^2 : ℕ) : ℤ) := by
    rw [show u^3 - v^2 = _ from frey_identity (m:ℤ)]
    push_cast
    rw [show 2*(m:ℤ)-1 = N by omega]
  have h₃ : IsCoprime u 3 := by
    obtain ⟨k,hk⟩ := h3
    refine ⟨1, -(4*(m:ℤ)-2)*k,?_⟩
    unfold u
    rw [hk]
    push_cast
    ring
  have h₁ : IsCoprime u (m:ℤ) := ⟨1,-(4*m-2 : ℤ),by unfold u; ring⟩
  have h₂ : IsCoprime u (N:ℤ) := by
    refine ⟨1,-2*(m:ℤ),?_⟩
    rw [show (N:ℤ) = 2*m-1 by omega]
    unfold u
    ring
  have hc : IsCoprime (u^3) (↑(27*m^2*N^2 : ℕ) : ℤ) := by
    push_cast
    rw [show (27:ℤ) = 3^3 by norm_num]
    exact ((h₃.pow_right.mul_right h₁.pow_right).mul_right h₂.pow_right).pow_left
  have hab : IsCoprime (u^3) (v^2) := by
    rw [← hrel] at hc
    obtain ⟨a,b,h⟩ := hc
    exact ⟨a+b,-b,by linear_combination h⟩
  exact ⟨⟨u^3,v^2,↑(27*m^2*N^2 : ℕ), by positivity, by positivity, by positivity,
    hab, hrel⟩,u,v,rfl,rfl,Int.natAbs_natCast _⟩

theorem power_data (k : ℕ) :
    let N := 6^(k+1)-1
    ∃ (T : PrimitiveDifference) (u v : ℤ), T.A = u^3 ∧ T.B = v^2 ∧
      N^4 ≤ T.C.natAbs ∧ (absRad T.C)^2 ≤ 6^2 * (N * once N) := by
  let m := 3*6^k
  let N := 6^(k+1)-1
  have hm : 3 ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
  have he : N+1 = 2*m := by
    unfold N m
    rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide)), pow_succ]
    ring
  have hn : 0 < N := by omega
  obtain ⟨T,u,v,ha,hb,hc⟩ := frey_data hm (dvd_mul_right 3 _) he
  have ho := once_pos N
  have hpos : 0 < 6^2 * (N * once N) := by positivity
  refine ⟨T,u,v,ha,hb,?_,Nat.le_of_dvd hpos (rad_square hn ?_)⟩
  · change N^4 ≤ T.C.natAbs
    rw [hc]
    have h := Nat.pow_le_pow_left (show N ≤ 2*m by omega) 2
    calc
      N^4 = N^2*N^2 := by ring
      _ ≤ (2*m)^2*N^2 := Nat.mul_le_mul_right _ h
      _ ≤ 27*m^2*N^2 := Nat.mul_le_mul_right _ (by nlinarith)
  · intro p hp h
    rw [hc, hp.dvd_mul, hp.dvd_mul] at h
    have h36 : 3 ∣ 6 := by decide
    rcases h with (h|h)|h
    · rw [show 27 = 3^3 by decide] at h
      exact Or.inl (dvd_trans (hp.dvd_of_dvd_pow h) h36)
    · rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h|h
      · exact Or.inl (dvd_trans h h36)
      · exact Or.inl (hp.dvd_of_dvd_pow h)
    · exact Or.inr (hp.dvd_of_dvd_pow h)

/-- The same curve works for all slopes. In particular any uniform bound at
6 ≤ L < 8 forces a positive power of one-fold prime divisors at every n. -/
theorem curve_obstruction (k : ℕ) :
    let N : ℕ := 6^(k+1)-1
    ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic), ∀ L : ℝ, 6 ≤ L →
      (8-L)*Real.log N ≤ 2*(totalExcess L E + ∑ᶠ p, exceptionalCost L p) +
        L*(2*Real.log 6 + Real.log (once N)) := by
  let N : ℕ := 6^(k+1)-1
  have hn : 0 < N := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  have ho := once_pos N
  obtain ⟨T,u,v,ha,hb,hc,hr⟩ := power_data k
  obtain ⟨E,hE,_,h⟩ := T.lift_le
  refine ⟨E,hE,?_⟩
  intro L hL
  have hl := h L hL
  rw [T.pure_excess ha hb] at hl
  have hD : Real.log ((N:ℝ)^4) ≤ Real.log T.C.natAbs :=
    Real.log_le_log (by positivity) (by exact_mod_cast hc)
  have hR : Real.log ((absRad T.C : ℝ)^2) ≤ Real.log ((6:ℝ)^2*(N*(once N:ℝ))) :=
    Real.log_le_log (by have := absRad_pos T.C; positivity) (by exact_mod_cast hr)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow] at hR
  rw [Real.log_pow] at hD
  norm_num only [Nat.cast_ofNat] at hD hR
  change (8-L)*Real.log N ≤ _ + L*(2*Real.log 6 + Real.log (once N))
  linarith [mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ L)]

theorem uniform_once_lower {L : ℝ} (hL : 6 ≤ L)
    (h : ∃ K : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], totalExcess L E ≤ K) :
    ∃ B : ℝ, ∀ k : ℕ,
      let N : ℕ := 6^(k+1)-1
      (8-L)*Real.log N ≤ L*Real.log (once N) + B := by
  obtain ⟨K,hK⟩ := h
  refine ⟨2*(K + ∑ᶠ p, exceptionalCost L p) + 2*L*Real.log 6, ?_⟩
  intro k
  obtain ⟨E,hE,h'⟩ := curve_obstruction k
  dsimp only
  linarith [h' L hL, hK E]

end FormalDerivative.Szpiro.FreyPowers
