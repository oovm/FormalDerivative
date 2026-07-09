import FormalDerivativeRiemann.KummerGeneralRH
import FormalDerivativeRiemann.KummerBQBoundGen

set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# 任意底域上的一般互素 Kummer L 因子 RH（逻辑块 S96）

S89–S95 的点界要求底域基数为 `p^{2s}` 且 `s=Lt`。
本块取 `N=2L(g+2)` 次常域扩域，使 `q^N` 自动满足这些条件。
塔关系把 `BQ_{Nn}(φ)` 写成扩域上的 `BQ_n(φ∘Norm)`，
再由固定子列的 Newton 幂和估计控制 `α_i^N`，开 `N` 次方后回到底域。

当 `m∣q−1` 时，同一个点数桥适用于所有扩域层，故有理 ζ 乘积就是真实曲线 ζ。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **任意有限域底域上的逐逆根上界**（`p∤m`、`gcd(m,d)=1`）。 -/
theorem norm_alphaFamK_le_sqrt_allQ_coprime
    {m d g Ag : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1)) (hcop : Nat.Coprime p m)
    {φ : Xm F m} (hφ1 : φ ≠ 1) :
    ∀ i, ‖alphaFamK φ D d i‖ ≤ Real.sqrt (Fintype.card F) := by
  classical
  obtain ⟨e, he⟩ := exists_card_eq_prime_pow (F := F) p
  have he1 : 1 ≤ e := by
    by_contra h
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he
    have hq := Fintype.one_lt_card (α := F)
    omega
  have hφ1val : φ.1 ≠ 1 := fun h => hφ1 (Subtype.ext h)
  have hφm : φ.1 ^ m = 1 := by simpa [kummerSubgroup] using φ.2
  have hL : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
  let r : ℕ := g + 2
  let N : ℕ := 2 * Nat.totient m * r
  let s : ℕ := e * Nat.totient m * r
  let t : ℕ := e * r
  have hr : 3 ≤ r := by omega
  have hNpos : 0 < N := by positivity
  haveI : NeZero N := ⟨hNpos.ne'⟩
  let E := FiniteField.Extension F p N
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hsqrtFN : Real.sqrt ((Fintype.card F : ℝ) ^ N)
      = Real.sqrt (Fintype.card F) ^ N := sqrt_pow_nat hqpos.le N
  have hcardE0 : Fintype.card E = Fintype.card F ^ N := card_finExt_eq_pow (F := F) p N
  have hcardE : Fintype.card E = p ^ (2 * s) := by
    rw [hcardE0, he, ← pow_mul]
    congr 1
    dsimp [N, s]
    ring
  have hs : s = Nat.totient m * t := by
    dsimp [s, t]
    ring
  have ht : 2 ≤ t := by
    dsimp [t]
    nlinarith
  have her0 : g + 2 ≤ e * r := by
    have h := Nat.mul_le_mul_right r he1
    simpa [r] using h
  have her : g ≤ e * r - 2 := by omega
  have hexp : g ≤ s - 2 * Nat.totient m := by
    have hfactor : s - 2 * Nat.totient m = Nat.totient m * (e * r - 2) := by
      dsimp [s]
      rw [show e * Nat.totient m * r = Nat.totient m * (e * r) by ring,
        show 2 * Nat.totient m = Nat.totient m * 2 by ring,
        Nat.mul_sub_left_distrib]
    rw [hfactor]
    exact her.trans (Nat.le_mul_of_pos_left (e * r - 2) hL)
  have hgpow : g ≤ p ^ (s - 2 * Nat.totient m) := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hglt : g < p ^ g := Nat.lt_pow_self (by omega)
    exact hglt.le.trans (Nat.pow_le_pow_right (by omega) hexp)
  have hDK : (D.map (algebraMap F E)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, hD]
  let ψ : Xm E m := kummerNormXmGen (k := F) E φ (by omega)
  have hψ1 : ψ ≠ 1 := by
    intro h
    exact kummerNormCharUnit_ne_one φ.1 hφ1val (congrArg Subtype.val h)
  have hB0 := BQ_kummerRes_le_sqrt_gen (F := E) p hDK hd1 hco hm hg hg1 hAg
    hcop hL hs ht hgpow hcardE (φ := ψ.1)
    (show ψ.1 ^ m = 1 from ψ.2) (fun h => hψ1 (Subtype.ext h))
  let C0 : ℝ := (((m - 1) * d + m * g) * p ^ (2 * Nat.totient m) + 1 : ℕ)
  let C : ℝ := 2 * C0 + 2 * (d : ℝ)
  have hsqrtE1 : 1 ≤ Real.sqrt (Fintype.card E) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (Fintype.card_pos (α := E))
  have hBQ : ∀ n : ℕ, 1 ≤ n →
      ‖BQ (kummerRes φ.1 D) (N * n)‖
        ≤ C * Real.sqrt ((Fintype.card F : ℝ) ^ N) ^ n := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    haveI : NeZero n := ⟨hn0⟩
    have hbridge := BQ_tower_eq_gen_kummer E hcardE0 φ.1 n (D := D)
    rw [show N * n = N * n from rfl]
    rw [← hbridge]
    have hb := hB0 n hn
    have hpow1 : 1 ≤ Real.sqrt (Fintype.card E) ^ n := one_le_pow₀ hsqrtE1
    change ‖BQ (kummerRes ψ.1 (D.map (algebraMap F E))) n‖
      ≤ 2 * C0 * Real.sqrt (Fintype.card E) ^ n + 2 * (d : ℝ) at hb
    have habsorb : 2 * (d : ℝ) ≤ 2 * (d : ℝ) * Real.sqrt (Fintype.card E) ^ n := by
      have hd0 : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
      nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hpow1)]
    have hcardEN : Fintype.card E = Fintype.card F ^ N := hcardE0
    calc
      ‖BQ (kummerRes ψ.1 (D.map (algebraMap F E))) n‖
          ≤ 2 * C0 * Real.sqrt (Fintype.card E) ^ n + 2 * (d : ℝ) := hb
      _ ≤ (2 * C0 + 2 * (d : ℝ)) * Real.sqrt (Fintype.card E) ^ n := by nlinarith
      _ = C * Real.sqrt ((Fintype.card F : ℝ) ^ N) ^ n := by
        rw [hcardEN, Nat.cast_pow]
  have hvan : ∀ n : ℕ, d ≤ n → AQ (kummerRes φ.1 D) n = 0 :=
    fun n hn => AQ_eq_zero_of_monic_of_coprime hφm hφ1val hco hDmonic hD hd1 hn
  have hd2 : 2 ≤ d := by
    by_contra h
    have hd1' : d = 1 := by omega
    rw [hd1', Nat.sub_self, mul_zero] at hg
    omega
  have hlen : (RpolyK φ D d).roots.toList.length = d - 1 := by
    rw [Multiset.length_toList, card_roots_RpolyK φ D hd1]
  haveI : Nonempty (Fin (RpolyK φ D d).roots.toList.length) :=
    ⟨⟨0, by rw [hlen]; exact Nat.sub_pos_of_lt hd2⟩⟩
  have hS : ∀ n : ℕ, 1 ≤ n →
      ‖∑ i : Fin (RpolyK φ D d).roots.toList.length, (alphaFamK φ D d i ^ N) ^ n‖
        ≤ C * Real.sqrt ((Fintype.card F : ℝ) ^ N) ^ n := by
    intro n hn
    have hNn : 1 ≤ N * n := Nat.mul_pos hNpos hn
    have jdef : N * n - 1 + 1 = N * n := by omega
    have hpows : ∀ i, (alphaFamK φ D d i ^ N) ^ n
        = alphaFamK φ D d i ^ (N * n) := fun i => (pow_mul (alphaFamK φ D d i) N n).symm
    rw [Finset.sum_congr rfl (fun i _ => hpows i)]
    rw [show (∑ i, alphaFamK φ D d i ^ (N * n))
        = ∑ i, alphaFamK φ D d i ^ ((N * n - 1) + 1) by rw [jdef]]
    rw [sum_pow_alphaFamK, sum_pow_roots_K φ D (by rw [hD]; omega) hd1 hvan (N * n - 1),
      norm_neg, jdef]
    exact hBQ n hn
  have hmain := norm_le_sqrt_of_powerSum_bound (α := fun i => alphaFamK φ D d i ^ N)
    (C := C) (Q := (Fintype.card F : ℝ) ^ N) (by positivity) (by positivity) hS
  intro i
  have hi := hmain i
  rw [norm_pow, hsqrtFN] at hi
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) hNpos.ne').mp hi

/-- **任意有限域底域上的 Kummer L 因子零点模长**。 -/
theorem LpolyGenR_root_normSq_allQ_coprime
    {m d g Ag : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1)) (hcop : Nat.Coprime p m)
    {φ : Xm F m} (hφ1 : φ ≠ 1) {u : ℂ}
    (hu : (LpolyGenR φ D d).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hd2 : 2 ≤ d := by
    by_contra h
    have hd1' : d = 1 := by omega
    rw [hd1', Nat.sub_self, mul_zero] at hg
    omega
  exact LpolyGenR_root_normSq_of_norm_bounds hd1 hd2
    (norm_alphaFamK_le_sqrt_allQ_coprime p hDmonic hD hd1 hco hm hg hg1 hAg hcop hφ1)
    (norm_AQ_leading_of_squarefree_coprime p hDmonic hD hd1 hco (by omega) hsf hφ1) hu

/-- **任意有限域底域上的 Kummer ζ 零点模长**。 -/
theorem generalKummer_zeta_zero_RH_allQ
    {m d g Ag : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1)) (hcop : Nat.Coprime p m)
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : generalKummerZetaFun (k := F) m d D u = 0) :
    ‖u‖ ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  have hprod := (generalKummerZetaFun_eq_zero_iff hu huq).mp hZ
  obtain ⟨φ, hφs, hφ0⟩ := Finset.prod_eq_zero_iff.mp hprod
  rw [sK, Finset.mem_erase] at hφs
  obtain ⟨hne, -⟩ := hφs
  have hφ1 : φ ≠ 1 := by
    intro h
    exact hne (Subtype.ext (congrArg Subtype.val h))
  exact LpolyGenR_root_normSq_allQ_coprime p hDmonic hD hsf hd1 hco hm hg hg1 hAg
    hcop hφ1 hφ0

/-- **任意有限域底域上的 Kummer ζ 临界线**。 -/
theorem generalKummer_zeta_critical_line_allQ
    {m d g Ag : ℕ} {D : F[X]}
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hDmonic : D.Monic) (hD : D.natDegree = d) (hsf : Squarefree D)
    (hd1 : 1 ≤ d) (hco : Nat.Coprime m d) (hm : 2 ≤ m)
    (hg : 2 * g = (m - 1) * (d - 1)) (hg1 : 1 ≤ g)
    (hAg : 2 * Ag = m * (m - 1)) (hcop : Nat.Coprime p m)
    {u z : ℂ} (hu : u ≠ 1) (huq : (Fintype.card F : ℂ) * u ≠ 1)
    (hZ : generalKummerZetaFun (k := F) m d D u = 0)
    (hz : u = (Fintype.card F : ℂ) ^ (-z)) : z.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (generalKummer_zeta_zero_RH_allQ p hDmonic hD hsf hd1 hco hm hg hg1 hAg
      hcop hu huq hZ) hz

end Kummer
end FormalDerivativeRiemann
