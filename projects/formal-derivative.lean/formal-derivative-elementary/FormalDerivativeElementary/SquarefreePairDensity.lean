import FormalDerivativeElementary.SquarefreePairsExamples
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecificLimits.Basic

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

end FormalDerivativeElementary
