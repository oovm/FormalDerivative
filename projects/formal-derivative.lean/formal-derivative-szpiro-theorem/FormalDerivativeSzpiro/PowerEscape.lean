import FormalDerivativeSzpiro.SpecialFibre

/-! Fixed exceptional support and the hyperbolic signature (3,2,n).
The input is the fixed-coefficient finiteness theorem of Darmon and
Granville, not an assumption about the size of an abc or Szpiro excess. -/
namespace FormalDerivative.Szpiro
open scoped Classical

/-- Only the coprime-first-two specialization of Darmon--Granville,
Theorem 2, is needed. This is an explicit external hypothesis. -/
def FixedSignatureFinite (n : ℕ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    {t : ℤ × ℤ × ℤ | IsCoprime t.1 t.2.1 ∧
      a*t.1^3 - b*t.2.1^2 = c*t.2.2^n}.Finite

namespace PrimitiveDifference

def OutsidePowers (T : PrimitiveDifference) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S →
    3 ∣ T.A.natAbs.factorization p ∧ 2 ∣ T.B.natAbs.factorization p ∧
    n ∣ T.C.natAbs.factorization p

private def cap (S : Finset ℕ) (k : ℕ) : ℕ := ∏ p ∈ S, (p+1)^k

private theorem split_power {N : ℤ} (hN : N ≠ 0) {k : ℕ} (hk : 0 < k)
    (S : Finset ℕ) (h : ∀ p : ℕ, p.Prime → p ∉ S → k ∣ N.natAbs.factorization p) :
    ∃ a x : ℤ, a ≠ 0 ∧ |a| ≤ (cap S k : ℤ) ∧ N = a*x^k := by
  let f := N.natAbs.factorization
  let d := ∏ p ∈ S, p^(f p % k)
  let y := ∏ p ∈ f.support, p^(f p / k)
  have hf : f.prod (fun p e => p^(e % k)) = d := by
    unfold d Finsupp.prod
    apply Eq.trans (b := ∏ p ∈ f.support ∪ S, p^(f p % k))
    · apply Finset.prod_subset Finset.subset_union_left
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp]
      simp
    · symm
      apply Finset.prod_subset Finset.subset_union_right
      intro p _ hp
      by_cases hpr : p.Prime
      · have hd : k ∣ f p := h p hpr hp
        rw [Nat.mod_eq_zero_of_dvd hd, pow_zero]
      · simp [f,Nat.factorization_eq_zero_of_not_prime _ hpr]
  have he : N.natAbs = d*y^k := by
    rw [← hf]
    unfold y Finsupp.prod
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hN)).symm.trans ?_
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add, Nat.mul_comm (f p / k) k, Nat.mod_add_div]
  have hd : d ≤ cap S k := by
    apply Finset.prod_le_prod
    intro p _
    exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos p) (Nat.mod_lt _ hk).le)
  have hd0 : d ≠ 0 := left_ne_zero_of_mul (he ▸ Int.natAbs_ne_zero.mpr hN : d*y^k ≠ 0)
  have hh : |N| = (d : ℤ)*(y : ℤ)^k := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast he
  by_cases hs : 0 ≤ N
  · refine ⟨d,y,Int.natCast_ne_zero.mpr hd0,?_,?_⟩
    · simpa using hd
    · rwa [abs_of_nonneg hs] at hh
  · refine ⟨-(d : ℤ),y,neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hd0),?_,?_⟩
    · simpa using hd
    · rw [abs_of_neg (by omega)] at hh
      rw [neg_mul, ← hh, neg_neg]

private def coeffs (S : Finset ℕ) (k : ℕ) : Set ℤ :=
  {a | a ≠ 0 ∧ |a| ≤ (cap S k : ℤ)}

private theorem finite_coeffs (S : Finset ℕ) (k : ℕ) : (coeffs S k).Finite :=
  (Set.finite_Icc (-(cap S k : ℤ)) (cap S k : ℤ)).subset fun _ h => abs_le.mp h.2

private def output (a b c : ℤ) (n : ℕ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a*t.1^3,b*t.2.1^2,c*t.2.2^n)

/-- The finite set is not computed. The exceptional primes need not be the
support of ABC: new primes may occur to any permitted multiple. -/
theorem finite_outside_powers {n : ℕ} (hn : 7 ≤ n) (dg : FixedSignatureFinite n)
    (S : Finset ℕ) : {T : PrimitiveDifference | T.OutsidePowers n S}.Finite := by
  let solutions (a b c : ℤ) := {t : ℤ × ℤ × ℤ | IsCoprime t.1 t.2.1 ∧
    a*t.1^3 - b*t.2.1^2 = c*t.2.2^n}
  have hall : (⋃ a ∈ coeffs S 3, ⋃ b ∈ coeffs S 2, ⋃ c ∈ coeffs S n,
      output a b c n '' solutions a b c).Finite := by
    apply (finite_coeffs S 3).biUnion
    intro a ha
    apply (finite_coeffs S 2).biUnion
    intro b hb
    apply (finite_coeffs S n).biUnion
    intro c hc
    exact (dg a b c ha.1 hb.1 hc.1).image _
  let vals := fun T : PrimitiveDifference => (T.A,T.B,T.C)
  have hinj : Function.Injective vals := by
    rintro ⟨a,b,c,_,_,_,_,_⟩ ⟨u,v,w,_,_,_,_,_⟩ he
    simp [vals] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    rfl
  refine Set.Finite.of_finite_image (f := vals) (hall.subset ?_) hinj.injOn
  rintro _ ⟨T,hT,rfl⟩
  change T.OutsidePowers n S at hT
  obtain ⟨a,x,ha,ha',hA⟩ := split_power T.ha (by decide : 0 < 3) S
    (fun p hp h => (hT p hp h).1)
  obtain ⟨b,y,hb,hb',hB⟩ := split_power T.hb (by decide : 0 < 2) S
    (fun p hp h => (hT p hp h).2.1)
  obtain ⟨c,z,hc,hc',hC⟩ := split_power T.hc (by omega : 0 < n) S
    (fun p hp h => (hT p hp h).2.2)
  have hx : x ∣ T.A := hA.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self x (by decide : 3 ≠ 0)) a
  have hy : y ∣ T.B := hB.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self y (by decide : 2 ≠ 0)) b
  have hxy := (T.cop.of_isCoprime_of_dvd_left hx).of_isCoprime_of_dvd_right hy
  refine Set.mem_iUnion₂.mpr ⟨a,⟨ha,ha'⟩,Set.mem_iUnion₂.mpr ⟨b,⟨hb,hb'⟩,
    Set.mem_iUnion₂.mpr ⟨c,⟨hc,hc'⟩,⟨(x,y,z),⟨hxy,?_⟩,?_⟩⟩⟩⟩
  · change a*x^3 - b*y^2 = c*z^n
    rw [← hA,← hB,← hC, T.rel]
  · simp only [output,vals,← hA,← hB,← hC]

theorem escape_fixed_support {n : ℕ} (hn : 7 ≤ n) (dg : FixedSignatureFinite n)
    (S : Finset ℕ) (L : ℝ) :
    ∃ B : ℝ, ∀ T : PrimitiveDifference, B < T.excess L →
      ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ (¬ 3 ∣ T.A.natAbs.factorization p ∨
        ¬ 2 ∣ T.B.natAbs.factorization p ∨ ¬ n ∣ T.C.natAbs.factorization p) := by
  obtain ⟨B,hB⟩ := ((finite_outside_powers hn dg S).image (fun T => T.excess L)).bddAbove
  refine ⟨B,?_⟩
  intro T h
  by_contra! hh
  exact h.not_ge (hB ⟨T,fun p hp hs => hh p hp hs,rfl⟩)

end PrimitiveDifference
end FormalDerivative.Szpiro
