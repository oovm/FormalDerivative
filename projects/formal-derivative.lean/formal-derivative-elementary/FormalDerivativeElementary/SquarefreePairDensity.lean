import FormalDerivativeElementary.SquarefreePairsExamples
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PrimeCounting

/-!
# E2 的全局计数起点：整数区间上的有限素位筛

对有限素数集 `S`，模数为 `M=∏p∈S p²`，好点要求 `p²∣x` 与 `p²∣x+1`
在所有 `p∈S` 处都不成立。本模块只处理有限窗口，不声称已经控制窗口外的大素数。
-/

namespace FormalDerivativeElementary

open Finset Nat

/-- 有限素数集的平方模数 `∏ p²`。 -/
def squarefreePairModulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 2

theorem squarefreePairModulus_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < squarefreePairModulus S := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.Prime.pos (hS p hp)) 2

/-- `x` 在 `S` 中每个素数处都避开 `0` 与 `-1 mod p²`。 -/
def IntSquarefreePairAvoids (S : Finset ℕ) (x : ℕ) : Prop :=
  ∀ p ∈ S, x % p ^ 2 ≠ 0 ∧ (x + 1) % p ^ 2 ≠ 0

theorem intSquarefreePairAvoids_iff_dvd (S : Finset ℕ) (x : ℕ) :
    IntSquarefreePairAvoids S x ↔
      ∀ p ∈ S, ¬p ^ 2 ∣ x ∧ ¬p ^ 2 ∣ x + 1 := by
  simp only [IntSquarefreePairAvoids, Nat.dvd_iff_mod_eq_zero, ne_eq]

instance (S : Finset ℕ) (x : ℕ) : Decidable (IntSquarefreePairAvoids S x) := by
  unfold IntSquarefreePairAvoids
  infer_instance

/-- `[0,N)` 中满足有限窗口条件的点数。 -/
def intSquarefreePairWindowCount (S : Finset ℕ) (N : ℕ) : ℕ :=
  #{x ∈ range N | IntSquarefreePairAvoids S x}

/-- 模 `M` 的自然代表 `r` 是好剩余类。 -/
def intSquarefreePairGoodResidue (S : Finset ℕ) (r : ℕ) : Prop :=
  IntSquarefreePairAvoids S r

instance (S : Finset ℕ) (r : ℕ) : Decidable (intSquarefreePairGoodResidue S r) := by
  unfold intSquarefreePairGoodResidue
  infer_instance

/-- 一个完整模周期中的好类数。 -/
def intSquarefreePairGoodCount (S : Finset ℕ) : ℕ :=
  #{r ∈ range (squarefreePairModulus S) | intSquarefreePairGoodResidue S r}

/-- `p²∣M` for every `p∈S`. -/
theorem sq_dvd_squarefreePairModulus (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) :
    p ^ 2 ∣ squarefreePairModulus S :=
  Finset.dvd_prod_of_mem (fun q => q ^ 2) hp

/-- 局部条件在给模数乘上一个倍数后不变。 -/
private theorem avoids_of_mod_eq (S : Finset ℕ) {x y : ℕ}
    (hxy : x % squarefreePairModulus S = y % squarefreePairModulus S) :
    IntSquarefreePairAvoids S x ↔ IntSquarefreePairAvoids S y := by
  have hxyMod : x ≡ y [MOD squarefreePairModulus S] := hxy
  have hM : (squarefreePairModulus S : ℤ) ∣ (y : ℤ) - (x : ℤ) :=
    Nat.modEq_iff_dvd.mp hxyMod
  have hmod : ∀ d, d ∣ squarefreePairModulus S → x ≡ y [MOD d] :=
    fun d hd => hxyMod.of_dvd hd
  have hdiv : ∀ (d : ℕ), d ∣ squarefreePairModulus S → (d ∣ x ↔ d ∣ y) := by
    intro d hd
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hx => (hmod d hd).symm.trans hx,
      fun hy => (hmod d hd).trans hy⟩
  have hdiv1 : ∀ (d : ℕ), d ∣ squarefreePairModulus S →
      (d ∣ x + 1 ↔ d ∣ y + 1) := by
    intro d hd
    have hmod1 : x + 1 ≡ y + 1 [MOD d] := (hxyMod.add_right 1).of_dvd hd
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hx => hmod1.symm.trans hx, fun hy => hmod1.trans hy⟩
  constructor
  · intro hx
    apply (intSquarefreePairAvoids_iff_dvd S y).mpr
    intro p hpS
    have hp := sq_dvd_squarefreePairModulus S hpS
    have hx' := intSquarefreePairAvoids_iff_dvd S x |>.mp hx
    exact ⟨fun hpy => (hx' p hpS).1 ((hdiv _ hp).mpr hpy),
      fun hpy => (hx' p hpS).2 ((hdiv1 _ hp).mpr hpy)⟩
  · intro hy
    apply (intSquarefreePairAvoids_iff_dvd S x).mpr
    intro p hpS
    have hp := sq_dvd_squarefreePairModulus S hpS
    have hy' := intSquarefreePairAvoids_iff_dvd S y |>.mp hy
    exact ⟨fun hpx => (hy' p hpS).1 ((hdiv _ hp).mp hpx),
      fun hpx => (hy' p hpS).2 ((hdiv1 _ hp).mp hpx)⟩

/-- `Nat.count_modEq_card` 的有限集版本：一个剩余类在 `[0,N)` 中出现
`N/M` 次，若它落在余数段则再多一次。 -/
theorem card_filter_modEq_range (M N r : ℕ) (hM : 0 < M) (hr : r < M) :
    #{x ∈ range N | x % M = r} = N / M + if r < N % M then 1 else 0 := by
  have hcount := Nat.count_modEq_card N hM r
  rw [Nat.count_eq_card_filter_range] at hcount
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using hcount

/-- 按模 `M` 的剩余类分纤维计数。 -/
theorem intSquarefreePairWindowCount_eq_sum_residues (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    intSquarefreePairWindowCount S N =
      ∑ r ∈ range (squarefreePairModulus S),
        if intSquarefreePairGoodResidue S r then
          N / squarefreePairModulus S + if r < N % squarefreePairModulus S then 1 else 0
        else 0 := by
  let M := squarefreePairModulus S
  have hM : 0 < M := squarefreePairModulus_pos hS
  calc
    intSquarefreePairWindowCount S N =
        ∑ r ∈ range M, #{x ∈ range N |
          IntSquarefreePairAvoids S x ∧ x % M = r} := by
      change #(filter (IntSquarefreePairAvoids S) (range N)) = _
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun x => x % M) (s := filter (IntSquarefreePairAvoids S) (range N))
        (t := range M) (fun x hx => Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.mod_lt x hM)))
      rw [hfib]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxN, hxavoid⟩, hxr⟩
        exact ⟨hxN, hxavoid, hxr⟩
      · rintro ⟨hxN, hxavoid, hxr⟩
        exact ⟨⟨hxN, hxavoid⟩, hxr⟩
    _ = ∑ r ∈ range M, if intSquarefreePairGoodResidue S r then
          #{x ∈ range N | x % M = r} else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrM : r < M := Finset.mem_range.mp hr
      by_cases hgood : intSquarefreePairGoodResidue S r
      · rw [ite_eq_left hgood]
        have heq : {x ∈ range N | IntSquarefreePairAvoids S x ∧ x % M = r} =
            {x ∈ range N | x % M = r} := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · intro hx; exact ⟨hx.1, hx.2.2⟩
          · intro hx
            have hxr : x % M = r := hx.2
            have hxr' : x % M = r % M := by rw [hxr, Nat.mod_eq_of_lt hrM]
            exact ⟨hx.1, (avoids_of_mod_eq S hxr').mpr hgood, hxr⟩
        rw [heq]
      · rw [ite_eq_right hgood]
        have heq : {x ∈ range N | IntSquarefreePairAvoids S x ∧ x % M = r} = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          have hxr' : x % M = r % M := by
            rw [hx.2.2, Nat.mod_eq_of_lt hrM]
          exact hgood ((avoids_of_mod_eq S hxr').mp hx.2.1)
        rw [heq]
        simp
    _ = ∑ r ∈ range M, if intSquarefreePairGoodResidue S r then
          N / M + if r < N % M then 1 else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hgood : intSquarefreePairGoodResidue S r
      · rw [ite_eq_left hgood, ite_eq_left hgood,
          card_filter_modEq_range M N r hM (Finset.mem_range.mp hr)]
      · rw [ite_eq_right hgood, ite_eq_right hgood]

/-- 完整周期主项加上前 `N % M` 个剩余类中的附加计数。 -/
theorem intSquarefreePairWindowCount_eq_full_cycles_add_remainder
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    intSquarefreePairWindowCount S N =
      (N / squarefreePairModulus S) * intSquarefreePairGoodCount S +
        #{r ∈ range (N % squarefreePairModulus S) |
          intSquarefreePairGoodResidue S r} := by
  let M := squarefreePairModulus S
  have hM : 0 < M := squarefreePairModulus_pos hS
  rw [intSquarefreePairWindowCount_eq_sum_residues S hS N]
  calc
    ∑ r ∈ range M, (if intSquarefreePairGoodResidue S r then
        N / M + if r < N % M then 1 else 0 else 0) =
        ∑ r ∈ range M, ((if intSquarefreePairGoodResidue S r then N / M else 0) +
          if intSquarefreePairGoodResidue S r ∧ r < N % M then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hgood : intSquarefreePairGoodResidue S r <;>
        by_cases hr : r < N % M <;> simp [hgood, hr]
    _ = (N / M) * intSquarefreePairGoodCount S +
        #{r ∈ range (N % M) | intSquarefreePairGoodResidue S r} := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [show (∑ r ∈ range M,
              (if intSquarefreePairGoodResidue S r then N / M else 0)) =
            (N / M) * #{r ∈ range M | intSquarefreePairGoodResidue S r} by
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
          rw [mul_comm]]
        rfl
      · rw [Finset.sum_boole]
        change #{r ∈ range M | intSquarefreePairGoodResidue S r ∧ r < N % M} = _
        have hrem : N % M < M := Nat.mod_lt N hM
        rw [← Finset.filter_filter]
        apply congrArg Finset.card
        ext r
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨hrM, hgood⟩, hrN⟩
          exact ⟨hrN, hgood⟩
        · rintro ⟨hrN, hgood⟩
          exact ⟨⟨hrN.trans hrem, hgood⟩, hrN⟩

/-- 余数段的贡献介于 `0` 与 `N % M` 之间。 -/
theorem intSquarefreePairWindowCount_sub_full_cycles_le
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    intSquarefreePairWindowCount S N -
        (N / squarefreePairModulus S) * intSquarefreePairGoodCount S ≤
      N % squarefreePairModulus S := by
  rw [intSquarefreePairWindowCount_eq_full_cycles_add_remainder S hS N]
  simp only [Nat.add_sub_cancel_left]
  simpa only [Finset.card_range] using Finset.card_filter_le
    (range (N % squarefreePairModulus S)) (intSquarefreePairGoodResidue S)

@[simp] theorem squarefreePairModulus_empty : squarefreePairModulus ∅ = 1 := by
  simp [squarefreePairModulus]

@[simp] theorem intSquarefreePairGoodCount_empty :
    intSquarefreePairGoodCount ∅ = 1 := by
  decide

theorem squarefreePairModulus_singleton_two :
    squarefreePairModulus {2} = 4 := by decide

theorem intSquarefreePairGoodCount_singleton_two :
    intSquarefreePairGoodCount {2} = 2 := by decide

theorem squarefreePairModulus_pair_two_three :
    squarefreePairModulus {2, 3} = 36 := by decide

theorem intSquarefreePairGoodCount_pair_two_three :
    intSquarefreePairGoodCount {2, 3} = 14 := by decide

theorem intSquarefreePairWindowCount_two_ten :
    intSquarefreePairWindowCount {2} 10 = 5 := by decide

section CRT

open IsDedekindDomain HeightOneSpectrum Ideal

/-- 素数 `p` 给出 `ℤ` 的非零素理想 `(p)`。 -/
noncomputable def intDensityPrimeSpectrum (p : ℕ) (hp : p.Prime) :
    HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime (p := Ideal.span {(p : ℤ)}) <|
    Ideal.prime_of_isPrime
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero)
      ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        ((Int.prime_iff_natAbs_prime (k := (p : ℤ))).mpr (by simpa using hp)))

@[simp] theorem intDensityPrimeSpectrum_asIdeal (p : ℕ) (hp : p.Prime) :
    (intDensityPrimeSpectrum p hp).asIdeal = Ideal.span {(p : ℤ)} := rfl

theorem intDensityPrimeSpectrum_sq (p : ℕ) (hp : p.Prime) :
    (intDensityPrimeSpectrum p hp).asIdeal ^ 2 = Ideal.span {((p ^ 2 : ℕ) : ℤ)} := by
  rw [intDensityPrimeSpectrum_asIdeal, Ideal.span_singleton_pow]
  norm_cast

/-- `ZMod q` 中同时避开 `0` 与 `-1` 的好类。 -/
def IntZModSquarefreePair (q : ℕ) : Type :=
  {a : ZMod q // a ≠ 0 ∧ a + 1 ≠ 0}

noncomputable instance (q : ℕ) [NeZero q] : Fintype (IntZModSquarefreePair q) := by
  classical
  unfold IntZModSquarefreePair
  infer_instance

/-- 整数局部理想商与 `ZMod p²` 的好类等价。 -/
noncomputable def intSquarefreePairLocalZModEquiv (p : ℕ) (hp : p.Prime) :
    SquarefreePairLocal (intDensityPrimeSpectrum p hp).asIdeal 1 ≃
      IntZModSquarefreePair (p ^ 2) := by
  let e₀ : ℤ ⧸ (intDensityPrimeSpectrum p hp).asIdeal ^ 2 ≃+* ZMod (p ^ 2) :=
    (Ideal.quotEquivOfEq (intDensityPrimeSpectrum_sq p hp)).trans
      (Int.quotientSpanNatEquivZMod (p ^ 2))
  refine Equiv.subtypeEquiv e₀.toEquiv (fun a => ?_)
  have hzero : e₀ a = 0 ↔ a = 0 :=
    e₀.injective.eq_iff' (map_zero e₀)
  have hone : e₀ (a + Ideal.Quotient.mk _ (1 : ℤ)) = e₀ a + 1 := by
    rw [map_add]
    congr 1
    exact map_one e₀
  constructor
  · intro ha
    constructor
    · intro h; exact ha.1 (hzero.mp h)
    · intro h
      apply ha.2
      have h' : e₀ (a + Ideal.Quotient.mk _ (1 : ℤ)) = 0 := by
        rw [hone]
        exact h
      exact e₀.injective (h'.trans (map_zero e₀).symm)
  · intro ha
    constructor
    · intro h; exact ha.1 (hzero.mpr h)
    · intro h
      have h' : e₀ a + 1 = 0 := by
        rw [← hone, h]
        exact map_zero e₀
      exact ha.2 h'

theorem one_not_mem_intDensityPrimeSpectrum_sq (p : ℕ) (hp : p.Prime) :
    (1 : ℤ) ∉ (intDensityPrimeSpectrum p hp).asIdeal ^ 2 := by
  rw [intDensityPrimeSpectrum_sq, Ideal.mem_span_singleton]
  intro h
  have hd : (p ^ 2 : ℕ) ∣ 1 := Int.natCast_dvd_natCast.mp h
  have hp1 : p ^ 2 = 1 := Nat.dvd_one.mp hd
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- `h=1` 时每个素数的局部好类数都是 `p²-2`，包括 `p=2`。 -/
theorem card_intZModSquarefreePair_prime_sq (p : ℕ) (hp : p.Prime) :
    Nat.card (IntZModSquarefreePair (p ^ 2)) = p ^ 2 - 2 := by
  have hcard := card_squarefreePairLocal_eq (intDensityPrimeSpectrum p hp) (1 : ℤ)
  have hq : Nat.card (ℤ ⧸ (intDensityPrimeSpectrum p hp).asIdeal) = p := by
    rw [intDensityPrimeSpectrum_asIdeal]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans
      (Nat.card_zmod p)
  rw [ite_eq_right (one_not_mem_intDensityPrimeSpectrum_sq p hp), hq] at hcard
  exact (Nat.card_congr (intSquarefreePairLocalZModEquiv p hp)).symm.trans hcard

/-- `ZMod M` 中由各素位投影检测的全局好类。 -/
def IntZModPairAvoids (S : Finset ℕ) (a : ZMod (squarefreePairModulus S)) : Prop :=
  ∀ p (hp : p ∈ S),
    ZMod.castHom (sq_dvd_squarefreePairModulus S hp) (ZMod (p ^ 2)) a ≠ 0 ∧
    ZMod.castHom (sq_dvd_squarefreePairModulus S hp) (ZMod (p ^ 2)) a + 1 ≠ 0

private theorem castHom_ringEquivCongr {M P q : ℕ} (hMP : M = P)
    (hqM : q ∣ M) (hqP : q ∣ P) (a : ZMod M) :
    ZMod.castHom hqP (ZMod q) (ZMod.ringEquivCongr hMP a) =
      ZMod.castHom hqM (ZMod q) a := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
  simp only [map_intCast]

/-- 中国剩余定理把 `ZMod M` 的全局好类分解为逐素数好类。 -/
noncomputable def intZModPairWindowEquivPi (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    {a : ZMod (squarefreePairModulus S) // IntZModPairAvoids S a} ≃
      ∀ p : S, IntZModSquarefreePair ((p : ℕ) ^ 2) := by
  classical
  let M := squarefreePairModulus S
  let a : S → ℕ := fun p => (p : ℕ) ^ 2
  have hcoprime : Pairwise (fun p q => Nat.Coprime (a p) (a q)) := by
    intro p q hpq
    exact Nat.coprime_pow_primes 2 2 (hS p p.2) (hS q q.2)
      (fun h => hpq (Subtype.ext h))
  have hprod : (∏ p : S, a p) = M := Finset.prod_coe_sort S (fun p => p ^ 2)
  let crt := ZMod.prodEquivPi a hcoprime
  let e : ZMod M ≃+* ∀ p : S, ZMod (a p) :=
    (ZMod.ringEquivCongr hprod.symm).trans crt
  have hproj (x : ZMod M) (p : S) :
      e x p = ZMod.castHom (sq_dvd_squarefreePairModulus S p.2)
        (ZMod ((p : ℕ) ^ 2)) x := by
    change crt (ZMod.ringEquivCongr hprod.symm x) p = _
    rw [ZMod.prodEquivPi_apply]
    exact castHom_ringEquivCongr hprod.symm
      (sq_dvd_squarefreePairModulus S p.2)
      (Finset.dvd_prod_of_mem a (Finset.mem_univ p)) x
  let Q : ∀ p : S, ZMod (a p) → Prop := fun p b => b ≠ 0 ∧ b + 1 ≠ 0
  have hQ (x : ZMod M) : IntZModPairAvoids S x ↔ ∀ p : S, Q p (e x p) := by
    constructor
    · intro hx p
      rw [hproj]
      exact hx p p.2
    · intro hx p hp
      have hlocal := (hproj x ⟨p, hp⟩) ▸ hx ⟨p, hp⟩
      exact hlocal
  exact (Equiv.subtypeEquiv e.toEquiv (fun x => hQ x)).trans
    (Equiv.subtypePiEquivPi (p := Q))

/-- 全局好类数等于各素数 `p²-2` 的乘积。 -/
theorem card_intZModPairAvoids (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.card {a : ZMod (squarefreePairModulus S) // IntZModPairAvoids S a} =
      ∏ p ∈ S, (p ^ 2 - 2) := by
  classical
  rw [Nat.card_congr (intZModPairWindowEquivPi S hS), Nat.card_pi]
  have hprod : (∏ p : S, Nat.card (IntZModSquarefreePair ((p : ℕ) ^ 2))) =
      ∏ p ∈ S, (p ^ 2 - 2) := by
    rw [← Finset.prod_coe_sort S (fun p : ℕ => p ^ 2 - 2)]
    apply Finset.prod_congr rfl
    intro p _hp
    exact card_intZModSquarefreePair_prime_sq p (hS p p.2)
  exact hprod

theorem intZModPairAvoids_natCast (S : Finset ℕ) (r : ℕ) :
    IntZModPairAvoids S (r : ZMod (squarefreePairModulus S)) ↔
      IntSquarefreePairAvoids S r := by
  simp only [IntZModPairAvoids, IntSquarefreePairAvoids, map_natCast]
  constructor
  · intro h p hp
    have hp0 := (h p hp).1
    have hp1 := (h p hp).2
    have hsucc : ((r : ZMod (p ^ 2)) + 1) = ((r + 1 : ℕ) : ZMod (p ^ 2)) := by
      rw [Nat.cast_add, Nat.cast_one]
    exact ⟨fun hd => hp0 (ZMod.natCast_eq_zero_iff r (p ^ 2) |>.mpr
      (Nat.dvd_iff_mod_eq_zero.mpr hd)),
      fun hd => hp1 (hsucc ▸ ZMod.natCast_eq_zero_iff (r + 1) (p ^ 2) |>.mpr
        (Nat.dvd_iff_mod_eq_zero.mpr hd))⟩
  · intro h p hp
    have hr := h p hp
    have hsucc : ((r : ZMod (p ^ 2)) + 1) = ((r + 1 : ℕ) : ZMod (p ^ 2)) := by
      rw [Nat.cast_add, Nat.cast_one]
    exact ⟨fun hz => hr.1 (Nat.dvd_iff_mod_eq_zero.mp
      (ZMod.natCast_eq_zero_iff r (p ^ 2) |>.mp hz)),
      fun hz => hr.2 (Nat.dvd_iff_mod_eq_zero.mp
        (ZMod.natCast_eq_zero_iff (r + 1) (p ^ 2) |>.mp (hsucc ▸ hz)))⟩

/-- `ZMod.val` 给出自然代表与全局好类之间的双射。 -/
noncomputable def intGoodResidueEquivZMod (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    {r : ℕ // r ∈ (range (squarefreePairModulus S)).filter
      (intSquarefreePairGoodResidue S)} ≃
      {a : ZMod (squarefreePairModulus S) // IntZModPairAvoids S a} := by
  have hM : 0 < squarefreePairModulus S := squarefreePairModulus_pos hS
  haveI : NeZero (squarefreePairModulus S) := ⟨Nat.ne_of_gt hM⟩
  let M := squarefreePairModulus S
  refine
    { toFun := fun r => ⟨(r.1 : ZMod M),
        (intZModPairAvoids_natCast S r.1).mpr
          (Finset.mem_filter.mp r.2).2⟩
      invFun := fun a => ⟨a.1.val, by
        have ha : IntSquarefreePairAvoids S a.1.val := by
          apply (intZModPairAvoids_natCast S a.1.val).mp
          rw [ZMod.natCast_zmod_val]
          exact a.2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (ZMod.val_lt a.1), ha⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp
      (Finset.mem_filter.mp r.2).1)
  · intro a
    apply Subtype.ext
    exact ZMod.natCast_zmod_val a.1

/-- 自然代表中的好类数与 CRT 好类子类型基数一致。 -/
theorem intSquarefreePairGoodCount_eq_natCard_zMod (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    intSquarefreePairGoodCount S =
      Nat.card {a : ZMod (squarefreePairModulus S) // IntZModPairAvoids S a} := by
  classical
  let s := (range (squarefreePairModulus S)).filter
    (intSquarefreePairGoodResidue S)
  have hcard : Nat.card {r : ℕ // r ∈ s} = #s := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype s (fun _ => Iff.rfl)
  rw [intSquarefreePairGoodCount, ← hcard]
  exact Nat.card_congr (intGoodResidueEquivZMod S hS)

/-- **有限窗口的局部好类乘积。** -/
theorem intSquarefreePairGoodCount_eq_prod (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    intSquarefreePairGoodCount S = ∏ p ∈ S, (p ^ 2 - 2) := by
  rw [intSquarefreePairGoodCount_eq_natCard_zMod S hS,
    card_intZModPairAvoids S hS]

/-- 有限周期密度正是局部因子 `1-2/p²` 的乘积。 -/
theorem intSquarefreePairGoodCount_div_modulus_eq_prod
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (intSquarefreePairGoodCount S : ℝ) / (squarefreePairModulus S : ℝ) =
      ∏ p ∈ S, (1 - 2 / (p : ℝ) ^ 2) := by
  rw [intSquarefreePairGoodCount_eq_prod S hS, squarefreePairModulus]
  simp only [Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : 2 ≤ p ^ 2 := by
    have := (hS p hp).two_le
    nlinarith
  have hpne : (p : ℝ) ^ 2 ≠ 0 := by
    have := (hS p hp).ne_zero
    positivity
  rw [Nat.cast_sub hp2, Nat.cast_pow]
  rw [sub_div, div_self hpne]
  norm_num

/-- 好类数不超过完整周期的长度。 -/
theorem intSquarefreePairGoodCount_le_modulus (S : Finset ℕ) :
    intSquarefreePairGoodCount S ≤ squarefreePairModulus S := by
  simpa only [intSquarefreePairGoodCount, Finset.card_range] using
    Finset.card_filter_le (range (squarefreePairModulus S))
      (intSquarefreePairGoodResidue S)

/-- 有限窗口主项与真实计数的差（未归一化）至多 `2M`。 -/
theorem intSquarefreePairWindowCount_real_error_lt_two_mul_modulus
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(intSquarefreePairWindowCount S N : ℝ) -
        (N : ℝ) * (intSquarefreePairGoodCount S : ℝ) /
          (squarefreePairModulus S : ℝ)| <
      2 * (squarefreePairModulus S : ℝ) := by
  let M := squarefreePairModulus S
  let q := N / M
  let r := N % M
  let g := intSquarefreePairGoodCount S
  let s := #{x ∈ range r | intSquarefreePairGoodResidue S x}
  have hMnat : 0 < M := squarefreePairModulus_pos hS
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast hMnat.ne'
  have hdiv : M * q + r = N := Nat.div_add_mod N M
  have hcount : intSquarefreePairWindowCount S N = q * g + s := by
    exact intSquarefreePairWindowCount_eq_full_cycles_add_remainder S hS N
  have hdiv' : N = q * M + r := by
    rw [mul_comm]
    exact hdiv.symm
  have hs : s ≤ r := by
    simpa only [Finset.card_range] using Finset.card_filter_le (range r)
      (intSquarefreePairGoodResidue S)
  have hg : (g : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast intSquarefreePairGoodCount_le_modulus S
  have hratio : (g : ℝ) / M ≤ 1 := (div_le_one₀ (by exact_mod_cast hMnat)).mpr hg
  have hr_nonneg : 0 ≤ (r : ℝ) := by positivity
  have hrg : (r : ℝ) * (g : ℝ) / M ≤ r := by
    have h := mul_le_mul_of_nonneg_left hratio hr_nonneg
    simpa only [mul_one, mul_div_assoc] using h
  have hr_lt_M : r < M := Nat.mod_lt N hMnat
  have hs_real : (s : ℝ) ≤ r := by exact_mod_cast hs
  have heq : (intSquarefreePairWindowCount S N : ℝ) -
        (N : ℝ) * (g : ℝ) / M =
      (s : ℝ) - (r : ℝ) * (g : ℝ) / M := by
    rw [hcount, hdiv']
    simp only [Nat.cast_add, Nat.cast_mul]
    field_simp
    ring
  rw [heq]
  have habs : |(s : ℝ) - (r : ℝ) * (g : ℝ) / M| ≤
      (s : ℝ) + (r : ℝ) * (g : ℝ) / M := by
    calc
      _ ≤ |(s : ℝ)| + |(r : ℝ) * (g : ℝ) / M| := abs_sub _ _
      _ = (s : ℝ) + (r : ℝ) * (g : ℝ) / M := by
        congr 1
        · exact abs_of_nonneg (Nat.cast_nonneg s)
        · exact abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg r)
            (Nat.cast_nonneg g)) (le_of_lt (by exact_mod_cast hMnat)))
  have hsum : (s : ℝ) + (r : ℝ) * (g : ℝ) / M ≤ 2 * r := by linarith
  have hrM : (r : ℝ) < M := by exact_mod_cast hr_lt_M
  linarith

/-- 对 `N>0`，归一化有限窗口密度的误差小于 `2M/N`。 -/
theorem intSquarefreePairWindowCount_div_N_error_lt
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {N : ℕ} (hN : 0 < N) :
    |(intSquarefreePairWindowCount S N : ℝ) / N -
        (intSquarefreePairGoodCount S : ℝ) / (squarefreePairModulus S : ℝ)| <
      2 * (squarefreePairModulus S : ℝ) / N := by
  have hraw := intSquarefreePairWindowCount_real_error_lt_two_mul_modulus S hS N
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have heq : (intSquarefreePairWindowCount S N : ℝ) / N -
        (intSquarefreePairGoodCount S : ℝ) / (squarefreePairModulus S : ℝ) =
      ((intSquarefreePairWindowCount S N : ℝ) -
        (N : ℝ) * (intSquarefreePairGoodCount S : ℝ) /
          (squarefreePairModulus S : ℝ)) / N := by
    field_simp
  rw [heq, abs_div, abs_of_pos (show (0 : ℝ) < N by exact_mod_cast hN)]
  calc
    _ < (2 * (squarefreePairModulus S : ℝ)) / N := by
      exact (div_lt_div_iff_of_pos_right (show (0 : ℝ) < N by exact_mod_cast hN)).mpr hraw

end CRT

section Tail

/-- 通用有限并集计数接口：并集基数不超过各片基数之和。 -/
theorem card_finset_biUnion_le_sum {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (B : ι → Finset α) :
    #(s.biUnion B) ≤ ∑ i ∈ s, #(B i) :=
  Finset.card_biUnion_le

/-- 正整数 `x ∈ [1,N)` 中被 `d` 整除的点数恰为 `(N-1)/d`。 -/
theorem card_positive_dvd_window (N d : ℕ) (hd : 0 < d) :
    #{x ∈ Finset.Ico 1 N | d ∣ x} = (N - 1) / d := by
  have h := Nat.Ioc_filter_dvd_card_eq_div (N - 1) d
  rw [show Finset.Ioc 0 (N - 1) = Finset.Ico 1 N by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega] at h
  exact h

/-- 平移后的 `x+1` 在 `x∈[0,N)` 中被 `d` 整除的点数恰为 `N/d`。 -/
theorem card_succ_dvd_window (N d : ℕ) (hd : 0 < d) :
    #{x ∈ range N | d ∣ x + 1} = N / d := by
  simpa only [Nat.card_multiples] using Nat.card_multiples N d

/-- 截断 `z` 之外、可能实际整除 `x` 的素数指标。 -/
def intLargePrimeSquares (z N : ℕ) : Finset ℕ :=
  (Finset.Ioc z N).filter Nat.Prime

/-- 对固定 `N`，只需考虑 `p≤N` 的大素数；`p²>N` 不可能整除正的 `x<N`。 -/
def intLargeBad (z N : ℕ) (p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter (fun x => p ^ 2 ∣ x ∨ p ^ 2 ∣ x + 1)

/-- 至少一个大素数平方破坏 `x` 或 `x+1` 的点。 -/
def intLargeBadUnion (z N : ℕ) : Finset ℕ :=
  (intLargePrimeSquares z N).biUnion (intLargeBad z N)

theorem card_intLargeBad_le (z N p : ℕ) (hp : p ∈ intLargePrimeSquares z N) :
    #(intLargeBad z N p) ≤ (N - 1) / (p ^ 2) + N / (p ^ 2) := by
  have hsub : intLargeBad z N p ⊆
      (Finset.Ico 1 N).filter (fun x => p ^ 2 ∣ x) ∪
        (Finset.range N).filter (fun x => p ^ 2 ∣ x + 1) := by
    intro x hx
    simp only [intLargeBad, Finset.mem_filter] at hx
    rcases hx.2 with hx0 | hx1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, hx0⟩)
    · have hxN : x ∈ range N := by
        simp only [Finset.mem_Ico] at hx
        exact Finset.mem_range.mpr hx.1.2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxN, hx1⟩)
  have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp2 : 0 < p ^ 2 := pow_pos hpPrime.pos 2
  calc
    #(intLargeBad z N p) ≤ #((Finset.Ico 1 N).filter (fun x => p ^ 2 ∣ x) ∪
        (Finset.range N).filter (fun x => p ^ 2 ∣ x + 1)) := Finset.card_le_card hsub
    _ ≤ #((Finset.Ico 1 N).filter (fun x => p ^ 2 ∣ x)) +
        #((Finset.range N).filter (fun x => p ^ 2 ∣ x + 1)) := Finset.card_union_le _ _
    _ = (N - 1) / (p ^ 2) + N / (p ^ 2) := by
      rw [card_positive_dvd_window N (p ^ 2) hp2,
        card_succ_dvd_window N (p ^ 2) hp2]

/-- 大素数坏点的有限并集计数上界。 -/
theorem card_intLargeBadUnion_le (z N : ℕ) :
    #(intLargeBadUnion z N) ≤
      ∑ p ∈ intLargePrimeSquares z N, ((N - 1) / (p ^ 2) + N / (p ^ 2)) := by
  exact (card_finset_biUnion_le_sum (intLargePrimeSquares z N) (intLargeBad z N)).trans
    (Finset.sum_le_sum fun p hp => card_intLargeBad_le z N p hp)

/-- 用 `N/p²` 控制整除计数，并得到纯实数有限和。 -/
theorem card_intLargeBadUnion_real_le (z N : ℕ) :
    (#(intLargeBadUnion z N) : ℝ) ≤
      2 * N * ∑ p ∈ intLargePrimeSquares z N, 1 / (p : ℝ) ^ 2 := by
  have hsum := card_intLargeBadUnion_le z N
  have hdiv (p : ℕ) : (((N - 1) / (p ^ 2) : ℕ) : ℝ) ≤ N / (p : ℝ) ^ 2 := by
    have h₁ : (((N - 1) / (p ^ 2) : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h₂ : (((N - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) ≤ N / (p : ℝ) ^ 2 := by
      rw [Nat.cast_pow]
      gcongr
      exact_mod_cast Nat.sub_le N 1
    exact h₁.trans h₂
  have hdiv' (p : ℕ) : ((N / (p ^ 2) : ℕ) : ℝ) ≤ N / (p : ℝ) ^ 2 := by
    have h : ((N / (p ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ 2 : ℕ) : ℝ) :=
      Nat.cast_div_le
    simpa only [Nat.cast_pow] using h
  calc
    (#(intLargeBadUnion z N) : ℝ) ≤
        ∑ p ∈ intLargePrimeSquares z N,
          ((((N - 1) / (p ^ 2) : ℕ) : ℝ) + ((N / (p ^ 2) : ℕ) : ℝ)) := by
      exact_mod_cast hsum
    _ ≤ ∑ p ∈ intLargePrimeSquares z N, 2 * N / (p : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro p _hp
      rw [mul_div_assoc]
      linarith [hdiv p, hdiv' p]
    _ = 2 * N * ∑ p ∈ intLargePrimeSquares z N, 1 / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _hp
      ring

/-- 有限素数集合上的平方倒数和不超过全体整数区间 `(z,N]` 的和。 -/
theorem sum_prime_sq_inv_le_Ioc (z N : ℕ) :
    (∑ p ∈ intLargePrimeSquares z N, 1 / (p : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Ioc z N, 1 / (n : ℝ) ^ 2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · intro n _hn _hnot
    positivity

/-- 对 `0<z≤N`，尾和有初等上界 `1/z`。 -/
theorem sum_Ioc_nat_sq_inv_le_inv (z N : ℕ) (hz : 0 < z) (hzn : z ≤ N) :
    (∑ n ∈ Finset.Ioc z N, 1 / (n : ℝ) ^ 2) ≤ 1 / (z : ℝ) := by
  have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (Nat.ne_of_gt hz) hzn
  have hsum : (∑ n ∈ Finset.Ioc z N, 1 / (n : ℝ) ^ 2) =
      ∑ n ∈ Finset.Ioc z N, ((n : ℝ) ^ 2)⁻¹ := by
    apply Finset.sum_congr rfl
    intro n _hn
    rw [one_div]
  rw [hsum]
  calc
    (∑ i ∈ Finset.Ioc z N, ((i : ℝ) ^ 2)⁻¹) ≤ (z : ℝ)⁻¹ - (N : ℝ)⁻¹ := h
    _ ≤ (z : ℝ)⁻¹ := by
      have hN : 0 < N := lt_of_lt_of_le hz hzn
      exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = 1 / (z : ℝ) := by rw [one_div]

theorem card_positive_dvd_window_ten_two :
    #{x ∈ Finset.Ico 1 10 | 2 ∣ x} = 4 := by decide

/-- 初等尾界 `2/z` 随截断增大趋于零。 -/
theorem tendsto_two_div_nat_atTop_zero :
    Filter.Tendsto (fun z : ℕ => 2 / (z : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_div_atTop_nhds_zero_nat 2

/-- 一致归一化尾界：`x>0` 的大素数坏点数至多 `2N/z`。 -/
theorem card_intLargeBadUnion_div_N_le (z N : ℕ) (hz : 0 < z) (hzn : z ≤ N)
    (hN : 0 < N) :
    (#(intLargeBadUnion z N) : ℝ) / N ≤ 2 / z := by
  have hbad := card_intLargeBadUnion_real_le z N
  have hsum := (sum_prime_sq_inv_le_Ioc z N).trans
    (sum_Ioc_nat_sq_inv_le_inv z N hz hzn)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    (#(intLargeBadUnion z N) : ℝ) / N ≤
        (2 * N * ∑ p ∈ intLargePrimeSquares z N, 1 / (p : ℝ) ^ 2) / N := by
      gcongr
    _ = 2 * ∑ p ∈ intLargePrimeSquares z N, 1 / (p : ℝ) ^ 2 := by
      field_simp
    _ ≤ 2 * (1 / (z : ℝ)) := by gcongr
    _ = 2 / z := by ring

/-- 固定截断 `z` 后，尾项归一化计数最终不超过 `2/z`。 -/
theorem eventually_card_intLargeBadUnion_div_N_le (z : ℕ) (hz : 0 < z) :
    ∀ᶠ N in Filter.atTop, (#(intLargeBadUnion z N) : ℝ) / N ≤ 2 / z := by
  filter_upwards [Filter.Ici_mem_atTop z] with N hN
  exact card_intLargeBadUnion_div_N_le z N hz hN (lt_of_lt_of_le hz hN)

/-- **明文 limsup 形式的大素位尾项界**：`limsup_N count(N)/N ≤ 2/z`。 -/
theorem limsup_card_intLargeBadUnion_div_N_le (z : ℕ) (hz : 0 < z) :
    Filter.limsup (fun N : ℕ => (#(intLargeBadUnion z N) : ℝ) / N)
      Filter.atTop ≤ 2 / z := by
  apply Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun N => by positivity)
  exact eventually_card_intLargeBadUnion_div_N_le z hz

/-- `[0,N)` 中真实的相邻平方自由对（暂不删除 `x=0`）。 -/
noncomputable def intSquarefreePairCount (N : ℕ) : ℕ :=
  #{x ∈ range N | Squarefree x ∧ Squarefree (x + 1)}

theorem squarefree_iff_prime_sq_not_dvd (n : ℕ) :
    Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hdvd
    exact h p hp ((pow_two p) ▸ hdvd)
  · intro h p hp hdvd
    exact h p hp ((pow_two p) ▸ hdvd)

/-- 若 `d²∣n` 且 `n>0`，则 `d≤n`。 -/
theorem le_of_sq_dvd_pos {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (h : d ^ 2 ∣ n) :
    d ≤ n := by
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hle : d ^ 2 ≤ n := Nat.le_of_dvd hn h
  nlinarith

/-- 非平方自由的正整数总有某个素数平方因子。 -/
theorem exists_prime_sq_dvd_of_not_squarefree {n : ℕ} (hn : ¬Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n := by
  have h := (squarefree_iff_prime_sq_not_dvd n).not.mp hn
  simp only [not_forall, not_imp, not_not] at h
  obtain ⟨p, hp, hpdvd⟩ := h
  exact ⟨p, hp, hpdvd⟩

/-- 满足小素数筛但不是真实平方自由对的点，必落入大素数坏点并集。 -/
theorem int_windowGood_not_squarefree_mem_largeBadUnion
    (z N x : ℕ) (hx1 : 1 ≤ x) (hxN : x < N)
    (hsmall : IntSquarefreePairAvoids (primesBelow (z + 1)) x)
    (hnotsf : ¬(Squarefree x ∧ Squarefree (x + 1))) :
    x ∈ intLargeBadUnion z N := by
  have hxIco : x ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hx1, hxN⟩
  have hsmallDvd := intSquarefreePairAvoids_iff_dvd (primesBelow (z + 1)) x |>.mp hsmall
  rcases not_and_or.mp hnotsf with hnx | hnx1
  · obtain ⟨p, hpPrime, hpdvd⟩ := exists_prime_sq_dvd_of_not_squarefree hnx
    have hp_le_x : p ≤ x := le_of_sq_dvd_pos hpPrime.pos (lt_of_lt_of_le Nat.zero_lt_one hx1) hpdvd
    have hpN : p ≤ N := hp_le_x.trans (Nat.le_of_lt hxN)
    have hp_not_small : p ∉ primesBelow (z + 1) := by
      intro hpS
      exact (hsmallDvd p hpS).1 hpdvd
    have hzp : z < p := by
      by_contra h
      have hpS : p ∈ primesBelow (z + 1) :=
        Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (not_lt.mp h), hpPrime⟩
      exact hp_not_small hpS
    have hpLarge : p ∈ intLargePrimeSquares z N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzp, hpN⟩, hpPrime⟩
    exact Finset.mem_biUnion.mpr ⟨p, hpLarge,
      Finset.mem_filter.mpr ⟨hxIco, Or.inl hpdvd⟩⟩
  · obtain ⟨p, hpPrime, hpdvd⟩ := exists_prime_sq_dvd_of_not_squarefree hnx1
    have hx1pos : 0 < x + 1 := Nat.succ_pos x
    have hp_le_x1 : p ≤ x + 1 := le_of_sq_dvd_pos hpPrime.pos hx1pos hpdvd
    have hpN : p ≤ N := by omega
    have hp_not_small : p ∉ primesBelow (z + 1) := by
      intro hpS
      exact (hsmallDvd p hpS).2 hpdvd
    have hzp : z < p := by
      by_contra h
      have hpS : p ∈ primesBelow (z + 1) :=
        Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (not_lt.mp h), hpPrime⟩
      exact hp_not_small hpS
    have hpLarge : p ∈ intLargePrimeSquares z N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzp, hpN⟩, hpPrime⟩
    exact Finset.mem_biUnion.mpr ⟨p, hpLarge,
      Finset.mem_filter.mpr ⟨hxIco, Or.inr hpdvd⟩⟩

/-- 真实平方自由对都通过有限小素数筛。 -/
theorem squarefreePair_avoids_primesBelow (z x : ℕ)
    (hsf : Squarefree x ∧ Squarefree (x + 1)) :
    IntSquarefreePairAvoids (primesBelow (z + 1)) x := by
  apply (intSquarefreePairAvoids_iff_dvd _ _).mpr
  intro p hp
  have hpPrime := Nat.prime_of_mem_primesBelow hp
  exact ⟨squarefree_iff_prime_sq_not_dvd x |>.mp hsf.1 p hpPrime,
    squarefree_iff_prime_sq_not_dvd (x + 1) |>.mp hsf.2 p hpPrime⟩

/-- 真实对计数不超过有限筛计数。 -/
theorem intSquarefreePairCount_le_window (z N : ℕ) :
    intSquarefreePairCount N ≤ intSquarefreePairWindowCount (primesBelow (z + 1)) N := by
  apply Finset.card_le_card
  intro x hx
  simp only [intSquarefreePairCount, Finset.mem_filter] at hx
  exact Finset.mem_filter.mpr ⟨hx.1, squarefreePair_avoids_primesBelow z x hx.2⟩

/-- 筛集合去掉真实对集合后，除 `0` 外都属于大素数坏点并集。 -/
theorem int_window_sdiff_real_subset_insert_zero (z N : ℕ) :
    (range N).filter (IntSquarefreePairAvoids (primesBelow (z + 1))) \
      (range N).filter (fun x => Squarefree x ∧ Squarefree (x + 1)) ⊆
      insert 0 (intLargeBadUnion z N) := by
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hx
  have hnotsf : ¬(Squarefree x ∧ Squarefree (x + 1)) := by
    intro hsf
    exact hx.2 ⟨hx.1.1, hsf⟩
  by_cases hx0 : x = 0
  · exact Finset.mem_insert.mpr (Or.inl hx0)
  · apply Finset.mem_insert.mpr
    right
    exact int_windowGood_not_squarefree_mem_largeBadUnion z N x
      (Nat.one_le_iff_ne_zero.mpr hx0) hx.1.1 hx.1.2 hnotsf

/-- **有限筛与真实集合之间的单点加尾项误差。** -/
theorem intWindowCount_sub_squarefreePairCount_le_add_one (z N : ℕ) :
    intSquarefreePairWindowCount (primesBelow (z + 1)) N - intSquarefreePairCount N ≤
      1 + #(intLargeBadUnion z N) := by
  let W := (range N).filter (IntSquarefreePairAvoids (primesBelow (z + 1)))
  let T := (range N).filter (fun x => Squarefree x ∧ Squarefree (x + 1))
  have hTW : T ⊆ W := fun x hx => by
    simp only [T, W, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, squarefreePair_avoids_primesBelow z x hx.2⟩
  have hcard : #W - #T = #(W \ T) := (Finset.card_sdiff_of_subset hTW).symm
  have hsub := int_window_sdiff_real_subset_insert_zero z N
  have hle : #(W \ T) ≤ #(insert 0 (intLargeBadUnion z N)) := Finset.card_le_card hsub
  have hins : #(insert 0 (intLargeBadUnion z N)) ≤ 1 + #(intLargeBadUnion z N) := by
    exact Nat.add_comm 1 _ ▸ Finset.card_insert_le _ _
  change #W - #T ≤ 1 + #(intLargeBadUnion z N)
  rw [hcard]
  exact hle.trans hins

/-- 小素数截断 `p≤z` 的 Euler 因子。 -/
noncomputable def intSquarefreePairEulerFactor (z : ℕ) : ℝ :=
  ∏ p ∈ primesBelow (z + 1), (1 - 2 / (p : ℝ) ^ 2)

/-- 真实计数与有限窗口计数的归一化差至多 `(1+U)/N`。 -/
theorem intWindowCount_div_N_sub_real_le (z N : ℕ) (hN : 0 < N) :
    ((intSquarefreePairWindowCount (primesBelow (z + 1)) N : ℝ) / N -
      (intSquarefreePairCount N : ℝ) / N) ≤ (1 + #(intLargeBadUnion z N) : ℝ) / N := by
  have hCW : intSquarefreePairCount N ≤
      intSquarefreePairWindowCount (primesBelow (z + 1)) N :=
    intSquarefreePairCount_le_window z N
  have hdiff := intWindowCount_sub_squarefreePairCount_le_add_one z N
  have hsub : ((intSquarefreePairWindowCount (primesBelow (z + 1)) N -
        intSquarefreePairCount N : ℕ) : ℝ) =
      (intSquarefreePairWindowCount (primesBelow (z + 1)) N : ℝ) -
        (intSquarefreePairCount N : ℝ) := Nat.cast_sub hCW
  have hdiff' : ((intSquarefreePairWindowCount (primesBelow (z + 1)) N -
        intSquarefreePairCount N : ℕ) : ℝ) ≤
      (1 + #(intLargeBadUnion z N) : ℕ) := by
    exact_mod_cast hdiff
  rw [← sub_div, ← hsub]
  have hcast : ((1 + #(intLargeBadUnion z N) : ℕ) : ℝ) =
      1 + (#(intLargeBadUnion z N) : ℝ) := by simp
  rw [hcast] at hdiff'
  exact div_le_div_of_nonneg_right hdiff' (Nat.cast_nonneg N)

/-- **密度证明的统一误差估计。** -/
theorem intSquarefreePairCount_div_N_close_eulerFactor
    (z N : ℕ) (hz : 0 < z) (hzn : z ≤ N) :
    |(intSquarefreePairCount N : ℝ) / N - intSquarefreePairEulerFactor z| ≤
      (2 * squarefreePairModulus (primesBelow (z + 1)) + 1 : ℝ) / N + 2 / z := by
  let S := primesBelow (z + 1)
  let M := squarefreePairModulus S
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hN : 0 < N := lt_of_lt_of_le hz hzn
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hCW : intSquarefreePairCount N ≤ intSquarefreePairWindowCount S N :=
    intSquarefreePairCount_le_window z N
  have hwin := intSquarefreePairWindowCount_div_N_error_lt S hS hN
  have heuler : (intSquarefreePairGoodCount S : ℝ) / M = intSquarefreePairEulerFactor z :=
    intSquarefreePairGoodCount_div_modulus_eq_prod S hS
  rw [← heuler]
  have htri : |(intSquarefreePairCount N : ℝ) / N -
        (intSquarefreePairGoodCount S : ℝ) / M| ≤
      |(intSquarefreePairCount N : ℝ) / N -
        (intSquarefreePairWindowCount S N : ℝ) / N| +
      |(intSquarefreePairWindowCount S N : ℝ) / N -
        (intSquarefreePairGoodCount S : ℝ) / M| := by
    exact abs_sub_le _ _ _
  have hfirst : |(intSquarefreePairCount N : ℝ) / N -
        (intSquarefreePairWindowCount S N : ℝ) / N| ≤
      (1 + #(intLargeBadUnion z N) : ℝ) / N := by
    rw [abs_of_nonpos]
    · have h := intWindowCount_div_N_sub_real_le z N hN
      linarith
    · rw [sub_nonpos]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hCW) (Nat.cast_nonneg N)
  have htail := card_intLargeBadUnion_div_N_le z N hz hzn hN
  have hone : (1 + (#(intLargeBadUnion z N) : ℝ)) / N ≤ 1 / N + 2 / z := by
    rw [add_div]
    have h := add_le_add_left htail (1 / N)
    linarith
  have hwin' : |(intSquarefreePairWindowCount S N : ℝ) / N -
        (intSquarefreePairGoodCount S : ℝ) / M| ≤ 2 * M / N := by
    exact le_of_lt hwin
  calc
    _ ≤ _ := htri
    _ ≤ (1 + (#(intLargeBadUnion z N) : ℝ)) / N + 2 * M / N :=
      add_le_add hfirst hwin'
    _ ≤ (1 / N + 2 / z) + 2 * M / N := by linarith
    _ = (2 * M + 1 : ℝ) / N + 2 / z := by
      rw [add_div]
      ring

end Tail

section Density

open scoped Topology

theorem intEulerLocalFactor_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ 1 - 2 / (p : ℝ) ^ 2 := by
  have hp2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hcast : (2 : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hp2
  have hpPos : 0 < (p : ℝ) ^ 2 := by
    exact sq_pos_of_ne_zero (by exact_mod_cast hp.ne_zero)
  exact sub_nonneg.mpr ((div_le_one hpPos).mpr hcast)

theorem intEulerLocalFactor_le_one {p : ℕ} (hp : p.Prime) :
    1 - 2 / (p : ℝ) ^ 2 ≤ 1 := by
  have hpPos : 0 < (p : ℝ) ^ 2 := by
    exact sq_pos_of_ne_zero (by exact_mod_cast hp.ne_zero)
  have htwo : 0 ≤ 2 / (p : ℝ) ^ 2 := by positivity
  linarith

theorem intEulerFactor_nonneg (z : ℕ) : 0 ≤ intSquarefreePairEulerFactor z := by
  apply Finset.prod_nonneg
  intro p hp
  exact intEulerLocalFactor_nonneg (Nat.prime_of_mem_primesBelow hp)

theorem intEulerFactor_le_one (z : ℕ) : intSquarefreePairEulerFactor z ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    exact intEulerLocalFactor_nonneg (Nat.prime_of_mem_primesBelow hp)
  · intro p hp
    exact intEulerLocalFactor_le_one (Nat.prime_of_mem_primesBelow hp)

theorem intEulerFactor_antitone : Antitone intSquarefreePairEulerFactor := by
  intro z w hzw
  apply Finset.prod_le_prod_of_subset_of_le_one₀
    (Nat.primesBelow_mono (Nat.succ_le_succ hzw))
  · intro p hp
    exact intEulerLocalFactor_nonneg (Nat.prime_of_mem_primesBelow hp)
  · intro p hp _hpnot
    exact intEulerLocalFactor_le_one (Nat.prime_of_mem_primesBelow hp)

/-- 无限 Euler 乘积定义为单调有限截断的下确界。 -/
noncomputable def intSquarefreePairEulerProduct : ℝ :=
  ⨅ z : ℕ, intSquarefreePairEulerFactor z

theorem bddBelow_range_intEulerFactor :
    BddBelow (Set.range intSquarefreePairEulerFactor) := by
  refine ⟨0, ?_⟩
  rintro x ⟨z, rfl⟩
  exact intEulerFactor_nonneg z

theorem tendsto_intEulerFactor_atTop :
    Filter.Tendsto intSquarefreePairEulerFactor Filter.atTop
      (nhds intSquarefreePairEulerProduct) :=
  tendsto_atTop_ciInf intEulerFactor_antitone bddBelow_range_intEulerFactor

theorem intEulerProduct_le_factor (z : ℕ) :
    intSquarefreePairEulerProduct ≤ intSquarefreePairEulerFactor z :=
  ciInf_le bddBelow_range_intEulerFactor z

theorem abs_intEulerFactor_sub_product_le (z : ℕ) :
    |intSquarefreePairEulerFactor z - intSquarefreePairEulerProduct| ≤
      intSquarefreePairEulerFactor z - intSquarefreePairEulerProduct := by
  rw [abs_of_nonneg (sub_nonneg.mpr (intEulerProduct_le_factor z))]

/-- 固定 `z` 时，计数密度与 `E_z` 的误差最终不超过 `(2M_z+1)/N+2/z`。 -/
theorem eventually_count_div_N_close_eulerFactor (z : ℕ) (hz : 0 < z) :
    ∀ᶠ N in Filter.atTop,
      |(intSquarefreePairCount N : ℝ) / N - intSquarefreePairEulerFactor z| ≤
        (2 * squarefreePairModulus (primesBelow (z + 1)) + 1 : ℝ) / N + 2 / z := by
  filter_upwards [Filter.eventually_ge_atTop z] with N hN
  exact intSquarefreePairCount_div_N_close_eulerFactor z N hz hN

/-- 计数序列与 Euler 乘积的差可被任意 `ε>0` 控制。 -/
theorem eventually_count_div_N_close_eulerProduct
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, 0 < z ∧ ∀ᶠ N in Filter.atTop,
      |(intSquarefreePairCount N : ℝ) / N - intSquarefreePairEulerProduct| < ε := by
  have hzlim := tendsto_intEulerFactor_atTop
  obtain ⟨z₀, hz₀⟩ := Metric.tendsto_atTop.mp hzlim (ε / 4) (by positivity)
  obtain ⟨z₁, hz₁⟩ := (tendsto_order.1 tendsto_two_div_nat_atTop_zero).2
    (ε / 4) (by positivity) |>.exists_forall_of_atTop
  let z := max z₀ (max z₁ 1)
  have hz : 0 < z := by
    have : 1 ≤ z := le_trans (le_max_right z₁ 1) (le_max_right z₀ (max z₁ 1))
    omega
  have hz' : z₀ ≤ z := le_max_left z₀ (max z₁ 1)
  have hz₁' : z₁ ≤ z := le_trans (le_max_left z₁ 1) (le_max_right z₀ (max z₁ 1))
  have hE : |intSquarefreePairEulerFactor z - intSquarefreePairEulerProduct| < ε / 4 := by
    have h := hz₀ z hz'
    simpa only [Real.dist_eq] using h
  let M := squarefreePairModulus (primesBelow (z + 1))
  have hMpos : 0 < M := squarefreePairModulus_pos
    (fun p hp => Nat.prime_of_mem_primesBelow hp)
  have hsmall : Filter.Tendsto (fun N : ℕ => (2 * (M : ℝ) + 1) / N)
      Filter.atTop (nhds 0) := by
    exact tendsto_const_div_atTop_nhds_zero_nat (2 * (M : ℝ) + 1)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsmall (ε / 4) (by positivity)
  have hNevent : ∀ᶠ N : ℕ in Filter.atTop, (2 * (M : ℝ) + 1) / N < ε / 4 := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have h := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  refine ⟨z, hz, ?_⟩
  filter_upwards [eventually_count_div_N_close_eulerFactor z hz, hNevent,
    Filter.eventually_ge_atTop z] with N hclose hNsmall _hNz
  have hzbound : (2 : ℝ) / z < ε / 4 := hz₁ z hz₁'
  calc
    |(intSquarefreePairCount N : ℝ) / N - intSquarefreePairEulerProduct| ≤
        |(intSquarefreePairCount N : ℝ) / N - intSquarefreePairEulerFactor z| +
          |intSquarefreePairEulerFactor z - intSquarefreePairEulerProduct| := abs_sub_le _ _ _
    _ ≤ ((2 * (M : ℝ) + 1) / N + 2 / z) + (ε / 4) := by
      exact add_le_add hclose (le_of_lt hE)
    _ < ε := by linarith [hzbound, hNsmall]

/-- **整数相邻平方自由对的自然密度存在。** -/
theorem tendsto_intSquarefreePairCount_div_N :
    Filter.Tendsto (fun N : ℕ => (intSquarefreePairCount N : ℝ) / N)
      Filter.atTop (nhds intSquarefreePairEulerProduct) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, _hz, hevent⟩ := eventually_count_div_N_close_eulerProduct hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨N₀, fun N hN => ?_⟩
  have h := hN₀ N hN
  simpa only [Real.dist_eq] using h

/-- 自然密度等于有限素因子 Euler 乘积的单调极限。 -/
theorem intSquarefreePair_naturalDensity_eq_eulerProduct :
    Filter.Tendsto (fun N : ℕ => (intSquarefreePairCount N : ℝ) / N)
      Filter.atTop (nhds (⨅ z : ℕ, intSquarefreePairEulerFactor z)) :=
  tendsto_intSquarefreePairCount_div_N

/-- 密度与任意正截断的 Euler 因子之差不超过初等尾界 `2/z`。 -/
theorem abs_eulerProduct_sub_factor_le_two_div (z : ℕ) (hz : 0 < z) :
    |intSquarefreePairEulerProduct - intSquarefreePairEulerFactor z| ≤ 2 / z := by
  let M := squarefreePairModulus (primesBelow (z + 1))
  let F : ℕ → ℝ := fun N => (intSquarefreePairCount N : ℝ) / N
  let G : ℕ → ℝ := fun N => (2 * (M : ℝ) + 1) / N + 2 / z
  have hF : Filter.Tendsto F Filter.atTop (nhds intSquarefreePairEulerProduct) :=
    tendsto_intSquarefreePairCount_div_N
  have habs : Filter.Tendsto (fun N => |F N - intSquarefreePairEulerFactor z|)
      Filter.atTop (nhds |intSquarefreePairEulerProduct - intSquarefreePairEulerFactor z|) :=
    (hF.sub tendsto_const_nhds).abs
  have hG : Filter.Tendsto G Filter.atTop (nhds (2 / z)) := by
    dsimp [G]
    simpa only [zero_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (M : ℝ) + 1)).add
        (tendsto_const_nhds (x := 2 / (z : ℝ)))
  have hevent : ∀ᶠ N in Filter.atTop,
      |F N - intSquarefreePairEulerFactor z| ≤ G N :=
    eventually_count_div_N_close_eulerFactor z hz
  have hlim : Filter.Tendsto (fun N => |F N - intSquarefreePairEulerFactor z| - G N)
      Filter.atTop (nhds (|intSquarefreePairEulerProduct - intSquarefreePairEulerFactor z| - 2 / z)) :=
    habs.sub hG
  have hnonpos : ∀ᶠ N in Filter.atTop,
      |F N - intSquarefreePairEulerFactor z| - G N ≤ 0 := by
    filter_upwards [hevent] with N hN
    exact sub_nonpos.mpr hN
  have h := le_of_tendsto hlim hnonpos
  linarith

/-- `z=10` 时截断恰好包含 `2,3,5,7`。 -/
theorem primesBelow_eleven_eq : primesBelow 11 = {2, 3, 5, 7} := by decide

/-- `z=10` 的 Euler 因子的精确有理值。 -/
theorem intSquarefreePairEulerFactor_ten :
    intSquarefreePairEulerFactor 10 = 1081 / 3150 := by
  rw [intSquarefreePairEulerFactor, primesBelow_eleven_eq]
  norm_num

/-- 同一有限乘积的有理数形式，便于审计局部因子。 -/
theorem intSquarefreePairEulerFactor_ten_exact :
    intSquarefreePairEulerFactor 10 =
      (1 / 2 : ℝ) * (7 / 9) * (23 / 25) * (47 / 49) := by
  rw [intSquarefreePairEulerFactor, primesBelow_eleven_eq]
  norm_num

/-- 真实密度与 `z=10` 截断的严格有理尾界：误差不超过 `1/5`。 -/
theorem abs_eulerProduct_sub_factor_ten_le :
    |intSquarefreePairEulerProduct - intSquarefreePairEulerFactor 10| ≤ 1 / 5 := by
  have h := abs_eulerProduct_sub_factor_le_two_div 10 (by norm_num)
  norm_num at h ⊢
  exact h

end Density

section GeneralShift

attribute [local instance] Classical.propDecidable

/-- 任意固定整数平移 `h` 后，`[0,N)` 中被 `d` 整除的点。 -/
def intShiftedDvdWindow (N : ℕ) (h : ℤ) (d : ℕ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) N).filter (fun x => (d : ℤ) ∣ x + h)

/-- **任意固定平移的整除窗口粗计数**：至多 `N/d+1`。 -/
theorem card_intShiftedDvdWindow_le (N : ℕ) (h : ℤ) (d : ℕ) (hd : 0 < d) :
    (intShiftedDvdWindow N h d).card ≤ N / d + 1 := by
  have hset : intShiftedDvdWindow N h d =
      {x ∈ Finset.Ico (0 : ℤ) N | x ≡ -h [ZMOD (d : ℤ)]} := by
    ext x
    simp only [intShiftedDvdWindow, Finset.mem_filter]
    have hmod : x ≡ -h [ZMOD (d : ℤ)] ↔ (d : ℤ) ∣ x + h := by
      rw [Int.modEq_iff_dvd, show -h - x = -(x + h) by ring, Int.dvd_neg]
    exact and_congr_right (fun _ => hmod.symm)
  rw [hset]
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hcard := Int.Ico_filter_modEq_card (0 : ℤ) (N : ℤ) hdZ (-h)
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_zero, zero_sub,
    sub_neg_eq_add, zero_add] at hcard
  have hceil : ⌈((N : ℚ) + (h : ℚ)) / (d : ℚ)⌉ ≤
      ⌈(N : ℚ) / (d : ℚ)⌉ + ⌈(h : ℚ) / (d : ℚ)⌉ := by
    rw [add_div]
    exact Int.ceil_add_le _ _
  have hfloor : ⌈(N : ℚ) / (d : ℚ)⌉ ≤ ((N / d : ℕ) : ℤ) + 1 := by
    have hc := Int.ceil_le_floor_add_one ((N : ℚ) / (d : ℚ))
    rw [Rat.floor_natCast_div_natCast N d] at hc
    exact hc
  have hdiff : ⌈((N : ℚ) + (h : ℚ)) / (d : ℚ)⌉ -
      ⌈(h : ℚ) / (d : ℚ)⌉ ≤ ((N / d : ℕ) : ℤ) + 1 := by
    linarith
  have hmax : max (⌈((N : ℚ) + (h : ℚ)) / (d : ℚ)⌉ -
      ⌈(h : ℚ) / (d : ℚ)⌉) 0 ≤ ((N / d : ℕ) : ℤ) + 1 :=
    max_le hdiff (by exact_mod_cast Nat.zero_le (N / d + 1))
  have hcard' : ↑{x ∈ Finset.Ico (0 : ℤ) N | x ≡ -h [ZMOD (d : ℤ)]}.card =
      max (⌈((N : ℚ) + (h : ℚ)) / (d : ℚ)⌉ - ⌈(h : ℚ) / (d : ℚ)⌉) 0 := hcard
  have hz : ({x ∈ Finset.Ico (0 : ℤ) N | x ≡ -h [ZMOD (d : ℤ)]}.card : ℤ) ≤
      ((N / d + 1 : ℕ) : ℤ) := by
    rw [hcard']
    simpa using hmax
  exact_mod_cast hz

/-- 固定 `h` 的大素位活跃集：只有 `p²≤N+|h|` 时才可能在 `x` 或 `x+h` 处整除。 -/
def intShiftedActivePrimes (z N : ℕ) (h : ℤ) : Finset ℕ :=
  (Finset.Ioc z (Nat.sqrt (N + h.natAbs))).filter Nat.Prime

/-- 固定 `h` 的两端平方坏点集合；两个零元素单列，避免它们被任意素数整除。 -/
def intShiftedBad (N : ℕ) (h : ℤ) (p : ℕ) : Finset ℤ :=
  (Finset.Ico (1 : ℤ) N).filter (fun x => (p ^ 2 : ℤ) ∣ x) ∪
    (Finset.Ico (0 : ℤ) N).filter
      (fun x => x + h ≠ 0 ∧ (p ^ 2 : ℤ) ∣ x + h)

/-- 两个可能的零元素例外：`x=0` 或 `x+h=0`。 -/
def intShiftedZeroExceptions (N : ℕ) (h : ℤ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) N).filter (fun x => x = 0 ∨ x + h = 0)

/-- 例外点至多两个。 -/
theorem card_intShiftedZeroExceptions_le_two (N : ℕ) (h : ℤ) :
    (intShiftedZeroExceptions N h).card ≤ 2 := by
  have hsub : intShiftedZeroExceptions N h ⊆ ({0, -h} : Finset ℤ) := by
    intro x hx
    rw [intShiftedZeroExceptions, Finset.mem_filter] at hx
    rcases hx.2 with hx0 | hxh0
    · simp [hx0]
    · have hx : x = -h := by omega
      simp [hx]
  calc
    (intShiftedZeroExceptions N h).card ≤ ({0, -h} : Finset ℤ).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := by
      by_cases h0 : 0 ∈ ({-h} : Finset ℤ)
      · rw [Finset.insert_eq_of_mem h0]
        simp
      · rw [Finset.card_insert_of_notMem h0]
        simp

/-- 零例外与活跃大素数坏点的并集。 -/
def intShiftedLargeBadUnion (z N : ℕ) (h : ℤ) : Finset ℤ :=
  intShiftedZeroExceptions N h ∪
    (intShiftedActivePrimes z N h).biUnion (intShiftedBad N h)

/-- 非零整除端点给出 `p²≤N+|h|`；零端点已从活跃条件中剔除。 -/
theorem square_le_add_natAbs_of_dvd_window {N : ℕ} {h x : ℤ}
    (hx : x ∈ Finset.Ico (0 : ℤ) N) {p : ℕ} (hp : p.Prime)
    (hd : ((p ^ 2 : ℤ) ∣ x ∧ x ≠ 0) ∨
      ((p ^ 2 : ℤ) ∣ x + h ∧ x + h ≠ 0)) :
    p ^ 2 ≤ N + h.natAbs := by
  have hx0 : 0 ≤ x := (Finset.mem_Ico.mp hx).1
  have hxN : x < N := (Finset.mem_Ico.mp hx).2
  have hxabs : x.natAbs ≤ N := by
    have hxabsEq : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx0
    have hle : (x.natAbs : ℤ) ≤ N := by omega
    exact_mod_cast hle
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
  have hpn : (p ^ 2 : ℤ).natAbs = p ^ 2 := Int.natAbs_natCast (p ^ 2)
  rcases hd with ⟨hd, hxne⟩ | ⟨hd, hxhne⟩
  · have hd' : (p ^ 2 : ℤ).natAbs ∣ x.natAbs := Int.natAbs_dvd_natAbs.mpr hd
    have hxnatne : x.natAbs ≠ 0 := fun hzero => hxne (Int.natAbs_eq_zero.mp hzero)
    have hle : (p ^ 2 : ℤ).natAbs ≤ x.natAbs := Nat.le_of_dvd
      (Nat.pos_of_ne_zero hxnatne) hd'
    rw [hpn] at hle
    exact hle.trans (hxabs.trans (Nat.le_add_right N h.natAbs))
  · have hd' : (p ^ 2 : ℤ).natAbs ∣ (x + h).natAbs := Int.natAbs_dvd_natAbs.mpr hd
    have hxhnatne : (x + h).natAbs ≠ 0 := fun hzero =>
      hxhne (Int.natAbs_eq_zero.mp hzero)
    have hle : (p ^ 2 : ℤ).natAbs ≤ (x + h).natAbs := Nat.le_of_dvd
      (Nat.pos_of_ne_zero hxhnatne) hd'
    rw [hpn] at hle
    have htri : (x + h).natAbs ≤ N + h.natAbs :=
      (Int.natAbs_add_le x h).trans (Nat.add_le_add_right hxabs h.natAbs)
    exact hle.trans htri

/-- 一般平移的单片计数：两端各至多 `N/p²+1`。 -/
theorem card_intShiftedBad_le (N : ℕ) (h : ℤ) (p : ℕ) (hp : p.Prime) :
    (intShiftedBad N h p).card ≤ 2 * (N / p ^ 2 + 1) := by
  have hsub : intShiftedBad N h p ⊆
      intShiftedDvdWindow N 0 (p ^ 2) ∪ intShiftedDvdWindow N h (p ^ 2) := by
    intro x hx
    rw [intShiftedBad] at hx
    rcases Finset.mem_union.mp hx with hx0 | hxh
    · have hx0' := Finset.mem_filter.mp hx0
      have hxIco := Finset.mem_Ico.mp hx0'.1
      have hxbox : x ∈ Finset.Ico (0 : ℤ) N := Finset.mem_Ico.mpr ⟨by omega, hxIco.2⟩
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hxbox, by simpa using hx0'.2⟩)
    · have hxh' := Finset.mem_filter.mp hxh
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hxh'.1, hxh'.2.2⟩)
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
  calc
    (intShiftedBad N h p).card ≤
        (intShiftedDvdWindow N 0 (p ^ 2) ∪ intShiftedDvdWindow N h (p ^ 2)).card :=
      Finset.card_le_card hsub
    _ ≤ (intShiftedDvdWindow N 0 (p ^ 2)).card +
        (intShiftedDvdWindow N h (p ^ 2)).card := Finset.card_union_le _ _
    _ ≤ (N / p ^ 2 + 1) + (N / p ^ 2 + 1) := by
      gcongr <;> exact card_intShiftedDvdWindow_le N _ (p ^ 2) hp2
    _ = 2 * (N / p ^ 2 + 1) := by ring

/-- 活跃素数个数至多 `Nat.sqrt(N+|h|)`。 -/
theorem card_intShiftedActivePrimes_le (z N : ℕ) (h : ℤ) :
    (intShiftedActivePrimes z N h).card ≤ Nat.sqrt (N + h.natAbs) := by
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- 有限并集的显式计数：主项 `2N∑1/p²` 加活跃素数个 `+2` 误差。 -/
theorem card_intShiftedLargeBadUnion_real_le (z N : ℕ) (h : ℤ) :
    ((intShiftedLargeBadUnion z N h).card : ℝ) ≤
      2 * N * ∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2 +
        2 * Nat.sqrt (N + h.natAbs) + 2 := by
  have hcard : (intShiftedLargeBadUnion z N h).card ≤
      2 + ∑ p ∈ intShiftedActivePrimes z N h, 2 * (N / p ^ 2 + 1) := by
    calc
      (intShiftedLargeBadUnion z N h).card ≤
          (intShiftedZeroExceptions N h).card +
            ((intShiftedActivePrimes z N h).biUnion (intShiftedBad N h)).card :=
        Finset.card_union_le _ _
      _ ≤ 2 + ∑ p ∈ intShiftedActivePrimes z N h, (intShiftedBad N h p).card := by
        gcongr
        · exact card_intShiftedZeroExceptions_le_two N h
        · exact card_finset_biUnion_le_sum _ _
      _ ≤ 2 + ∑ p ∈ intShiftedActivePrimes z N h, 2 * (N / p ^ 2 + 1) := by
        gcongr with p hp
        exact card_intShiftedBad_le N h p (Finset.mem_filter.mp hp).2
  have hdiv (p : ℕ) : ((N / p ^ 2 : ℕ) : ℝ) ≤ N / (p : ℝ) ^ 2 := by
    exact (Nat.cast_div_le (m := N) (n := p ^ 2)).trans_eq (by push_cast; ring)
  calc
    ((intShiftedLargeBadUnion z N h).card : ℝ) ≤
        2 + ∑ p ∈ intShiftedActivePrimes z N h,
          2 * (((N / p ^ 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcard
    _ ≤ 2 + ∑ p ∈ intShiftedActivePrimes z N h,
        (2 * N / (p : ℝ) ^ 2 + 2) := by
      gcongr with p hp
      have hd := hdiv p
      have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
        exact_mod_cast pow_pos (Finset.mem_filter.mp hp).2.pos 2
      rw [mul_div_assoc]
      linarith
    _ = 2 + (∑ p ∈ intShiftedActivePrimes z N h, (2 * N / (p : ℝ) ^ 2) +
        ∑ _p ∈ intShiftedActivePrimes z N h, (2 : ℝ)) := by
      rw [Finset.sum_add_distrib]
    _ = 2 + 2 * (N : ℝ) * ∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2 +
        2 * (intShiftedActivePrimes z N h).card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hmain : ∑ p ∈ intShiftedActivePrimes z N h, (2 * (N : ℝ) / (p : ℝ) ^ 2) =
          2 * (N : ℝ) * ∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        rw [mul_div_assoc]
        ring
      rw [hmain]
      ring_nf
    _ ≤ 2 * N * ∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2 +
        2 * Nat.sqrt (N + h.natAbs) + 2 := by
      have hc := card_intShiftedActivePrimes_le z N h
      have hc' : (2 * (intShiftedActivePrimes z N h).card : ℝ) ≤
          2 * (Nat.sqrt (N + h.natAbs) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hc
      linarith

/-- 活跃素数和不超过 `∑_{n>z}1/n²≤1/z`。 -/
theorem sum_intShiftedActivePrimes_le_inv (z N : ℕ) (h : ℤ) (hz : 0 < z) :
    (∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2) ≤ 1 / (z : ℝ) := by
  have hsub : intShiftedActivePrimes z N h ⊆ Finset.Ioc z (Nat.sqrt (N + h.natAbs)) :=
    Finset.filter_subset _ _
  have hsum : (∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Ioc z (Nat.sqrt (N + h.natAbs)), 1 / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
  by_cases hzn : z ≤ Nat.sqrt (N + h.natAbs)
  · exact hsum.trans (sum_Ioc_nat_sq_inv_le_inv z _ hz hzn)
  · have hempty : Finset.Ioc z (Nat.sqrt (N + h.natAbs)) = ∅ :=
      Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty] at hsum
    exact hsum.trans (by positivity)

/-- 一般平移的归一化尾项显式上界。 -/
theorem card_intShiftedLargeBadUnion_div_N_le (z N : ℕ) (h : ℤ)
    (hz : 0 < z) (hN : 0 < N) :
    ((intShiftedLargeBadUnion z N h).card : ℝ) / N ≤
      2 / z + 2 * (Nat.sqrt (N + h.natAbs) : ℝ) / N + 2 / N := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hbad := card_intShiftedLargeBadUnion_real_le z N h
  have hsum := sum_intShiftedActivePrimes_le_inv z N h hz
  calc
    _ ≤ (2 * (N : ℝ) * ∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2 +
          2 * (Nat.sqrt (N + h.natAbs) : ℝ) + 2) / (N : ℝ) := by gcongr
    _ = 2 * ∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2 +
          2 * (Nat.sqrt (N + h.natAbs) : ℝ) / (N : ℝ) + 2 / (N : ℝ) := by
      field_simp
    _ ≤ 2 / (z : ℝ) + 2 * (Nat.sqrt (N + h.natAbs) : ℝ) / (N : ℝ) +
        2 / (N : ℝ) := by
      have htwo : 2 * ∑ p ∈ intShiftedActivePrimes z N h, 1 / (p : ℝ) ^ 2 ≤
          2 / (z : ℝ) := by
        calc
          _ ≤ 2 * (1 / (z : ℝ)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
          _ = 2 / (z : ℝ) := by ring
      linarith

/-- 所有被截断外素数平方破坏的窗口点（不预先剔除零点）。 -/
noncomputable def intShiftedLargeBadPoints (z N : ℕ) (h : ℤ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) N).filter (fun x => ∃ p : ℕ,
    z < p ∧ p.Prime ∧ ((p ^ 2 : ℤ) ∣ x ∨ (p ^ 2 : ℤ) ∣ x + h))

/-- **覆盖引理**：真实的大素数坏点落入零例外或活跃素数并集。 -/
theorem intShiftedLargeBadPoints_subset (z N : ℕ) (h : ℤ) :
    intShiftedLargeBadPoints z N h ⊆ intShiftedLargeBadUnion z N h := by
  intro x hx
  rw [intShiftedLargeBadPoints, Finset.mem_filter] at hx
  obtain ⟨p, hpz, hpprime, hdvd⟩ := hx.2
  by_cases hxzero : x = 0
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hx.1, Or.inl hxzero⟩)
  · by_cases hxhz : x + h = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hx.1, Or.inr hxhz⟩)
    · have hpN : p ^ 2 ≤ N + h.natAbs :=
        square_le_add_natAbs_of_dvd_window hx.1 hpprime (by
          rcases hdvd with hd | hd
          · exact Or.inl ⟨hd, hxzero⟩
          · exact Or.inr ⟨hd, hxhz⟩)
      have hpsqrt : p ≤ Nat.sqrt (N + h.natAbs) := by
        rw [Nat.le_sqrt]
        simpa [pow_two] using hpN
      have hpactive : p ∈ intShiftedActivePrimes z N h := by
        rw [intShiftedActivePrimes, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hpz, hpsqrt⟩, hpprime⟩
      have hbad : x ∈ intShiftedBad N h p := by
        rw [intShiftedBad]
        rcases hdvd with hd | hd
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by
              have hx0 := (Finset.mem_Ico.mp hx.1).1
              omega, (Finset.mem_Ico.mp hx.1).2⟩, hd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hx.1, hxhz, hd⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hpactive, hbad⟩)

/-- 真实大素数坏点的计数也满足同一显式上界。 -/
theorem card_intShiftedLargeBadPoints_div_N_le (z N : ℕ) (h : ℤ)
    (hz : 0 < z) (hN : 0 < N) :
    ((intShiftedLargeBadPoints z N h).card : ℝ) / N ≤
      2 / z + 2 * (Nat.sqrt (N + h.natAbs) : ℝ) / N + 2 / N := by
  have hsub := intShiftedLargeBadPoints_subset z N h
  have hcard : (intShiftedLargeBadPoints z N h).card ≤
      (intShiftedLargeBadUnion z N h).card := Finset.card_le_card hsub
  calc
    _ ≤ ((intShiftedLargeBadUnion z N h).card : ℝ) / N := by gcongr
    _ ≤ _ := card_intShiftedLargeBadUnion_div_N_le z N h hz hN

/-- 固定 `A` 时 `√(N+A)/N→0`（`Nat.sqrt` 先由实平方根控制）。 -/
theorem tendsto_natSquareRoot_add_div_atTop_zero (A : ℕ) :
    Filter.Tendsto (fun N : ℕ => (Nat.sqrt (N + A) : ℝ) / N)
      Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmain : Filter.Tendsto
      (fun N : ℕ => Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using hsqrt.const_mul (Real.sqrt 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun N : ℕ => Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹)
    tendsto_const_nhds hmain
  · exact Filter.Eventually.of_forall fun N => by positivity
  · filter_upwards [Filter.eventually_ge_atTop A,
      Filter.eventually_gt_atTop 0] with N hNA hNpos
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hadd : N + A ≤ 2 * N := by omega
    have hsqrtNat : (Nat.sqrt (N + A) : ℝ) ≤ Real.sqrt ((N + A : ℕ) : ℝ) :=
      Real.nat_sqrt_le_real_sqrt
    have hcastAdd : ((N + A : ℕ) : ℝ) = (N : ℝ) + (A : ℝ) := by push_cast; ring
    rw [hcastAdd] at hsqrtNat
    have hsqrtAdd : Real.sqrt ((N : ℝ) + (A : ℝ)) ≤
        Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hadd)
    have hsqrtMul : Real.sqrt (2 * (N : ℝ)) =
        Real.sqrt 2 * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
    calc
      (Nat.sqrt (N + A) : ℝ) / N ≤ Real.sqrt (N + A) / N := by gcongr
      _ ≤ Real.sqrt (2 * (N : ℝ)) / N := by gcongr
      _ = Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹ := by
        rw [hsqrtMul]
        have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := by
          rw [Ne, Real.sqrt_eq_zero']
          exact not_le_of_gt hNreal
        field_simp [hsqrtN]
        rw [Real.sq_sqrt hNreal.le]

/-- 固定 `h` 时，归一化的 `√(N+|h|)/N` 与 `2/N` 误差趋于零。 -/
theorem tendsto_intShiftedError_atTop_zero (h : ℤ) :
    Filter.Tendsto (fun N : ℕ =>
      2 * (Nat.sqrt (N + h.natAbs) : ℝ) / N + 2 / N)
      Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun N : ℕ =>
      2 * (Nat.sqrt (N + h.natAbs) : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using
      (tendsto_natSquareRoot_add_div_atTop_zero h.natAbs).const_mul 2
  have hinv := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  simpa using hsqrt.add hinv

/-- **任意固定平移的明文 limsup 尾项界**。 -/
theorem limsup_card_intShiftedLargeBadPoints_div_N_le (z : ℕ) (h : ℤ)
    (hz : 0 < z) :
    Filter.limsup (fun N : ℕ =>
      ((intShiftedLargeBadPoints z N h).card : ℝ) / (N : ℝ))
      Filter.atTop ≤ (2 : ℝ) / (z : ℝ) := by
  have hnonneg : ∀ N : ℕ, (0 : ℝ) ≤
      ((intShiftedLargeBadPoints z N h).card : ℝ) / N := by
    intro N
    positivity
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => ((intShiftedLargeBadPoints z N h).card : ℝ) / N) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hnonneg
  apply (le_of_forall_pos_le_add (α := ℝ))
  intro ε hε
  have herr := tendsto_intShiftedError_atTop_zero h
  have heventually : ∀ᶠ N in Filter.atTop,
      2 * (Nat.sqrt (N + h.natAbs) : ℝ) / N + 2 / N ≤ ε := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp herr ε hε
    filter_upwards [Filter.Ici_mem_atTop N₀] with N hN
    have hdist := hN₀ N hN
    have herrnng : 0 ≤ 2 * (Nat.sqrt (N + h.natAbs) : ℝ) / N + 2 / N := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herrnng] at hdist
    exact hdist.le
  have hupper : ∀ᶠ N in Filter.atTop,
      ((intShiftedLargeBadPoints z N h).card : ℝ) / N ≤ 2 / z + ε := by
    filter_upwards [heventually, Filter.eventually_gt_atTop 0] with N herrN hN
    exact (card_intShiftedLargeBadPoints_div_N_le z N h hz hN).trans (by linarith)
  exact Filter.limsup_le_of_le hcob hupper

end GeneralShift

end FormalDerivativeElementary
