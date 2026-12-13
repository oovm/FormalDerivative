import FormalDerivativeRiemann.DedekindFactorialFloor

/-!
# 一次选定没有非负整数根的代表，保留所有模数的根数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem residueRootCount_taylor (P : ℤ[X]) (a : ℤ) (p : ℕ) :
    residueRootCount (taylor a P) p = residueRootCount P p := by
  unfold residueRootCount
  apply Nat.card_congr
  refine (Equiv.addRight (a:ZMod p)).subtypeEquiv ?_
  intro x
  rw [map_taylor,taylor_eval]
  rfl

theorem polynomialWindow_taylor (P : ℤ[X]) (a : ℤ) (c : ℝ) (n : ℕ) :
    polynomialWindow (taylor a P) c n = polynomialWindow P c n := by
  simp only [polynomialWindow,residueRootCount_taylor]

theorem exists_nonvanishing_translate {P : ℤ[X]} (hm : P.Monic) :
    ∃ a : ℤ, ∀ k : ℕ, (taylor a P).eval (k:ℤ) ≠ 0 := by
  let B := P.roots.toFinset.sup Int.natAbs
  refine ⟨(B:ℤ)+1,fun k hk => ?_⟩
  rw [taylor_eval] at hk
  have h : (k:ℤ)+((B:ℤ)+1) ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hm.ne_zero).mpr hk)
  have hb : ((k:ℤ)+((B:ℤ)+1)).natAbs ≤ B := Finset.le_sup (f := Int.natAbs) h
  omega

theorem exists_nonvanishing_valuation_criterion (K : Type*) [Field K] [NumberField K] :
    ∃ P : ℤ[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank ℚ K ∧
      (∀ k : ℕ, P.eval (k:ℤ) ≠ 0) ∧
      (∀ c : ℝ, 4 < c → ∀ᶠ n in atTop, primeWindowMoment K c n = polynomialWindow P c n) ∧
      ((∀ ρ : ℂ, 1/2 < ρ.re → ρ ≠ 1 → continuedZeta K ρ ≠ 0) ↔
        ∀ g : ℝ, 0 < g → g < 1/2 → ∃ᶠ c : ℕ in atTop, ValuationGain P c g) := by
  obtain ⟨P,hm,hi,hd,hw,he⟩ := exists_fixed_polynomial_criterion K
  obtain ⟨a,ha⟩ := exists_nonvanishing_translate hm
  have hm' : (taylor a P).Monic := (leadingCoeff_taylor a P).trans hm
  have hi' : Irreducible (taylor a P) := hi.map (taylorEquiv a)
  refine ⟨taylor a P,hm',hi',(natDegree_taylor P a).trans hd,ha,?_,?_⟩
  · intro c hc
    simpa only [polynomialWindow_taylor] using hw c hc
  · rw [← value_iff_valuation_gains hm' hi',← polynomial_iff_value_gains]
    simpa only [PolynomialGain,polynomialWindow_taylor] using he

end FormalDerivativeRiemann.Dedekind
