import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import FormalDerivativeParity.Problems.DivisibilityIndependence
import Mathlib.Tactic

/-!
# 有限样本上的精确整除计数与独立性

在有限域 `F`（`q = #F`）上，把全部 `n` 次首一多项式作为样本。本模块把
`DivisibilityIndependence` 中的互斥/相容结构升级为**精确计数**：

- `card_monicDeg`：`n` 次首一多项式共有 `q ^ n` 个；
- `card_dvd`：首一 `P`（次数 `d ≤ n`）整除的样本恰有 `q ^ (n - d)` 个；
- `card_dvd_mul`：`P * Q` 整除的样本恰有 `q ^ (n - (d + e))` 个；
- `card_dvd_both`：`P, Q` 互素时，“同时整除”的样本数也是 `q ^ (n - (d + e))`；
- `independent_card`：在次数预算 `d + e ≤ n` 下，
  `#{P ∣ F ∧ Q ∣ F} · q ^ n = #{P ∣ F} · #{Q ∣ F}`，即两事件精确独立；
- `card_dvd_both_eq_zero`：一旦 `n < d + e`，同样的两个读数绝不同时发生，
  计数为零；
- `card_fixed_sum`：固定和 `P ∣ F`、`Q ∣ A - F`（`P ≠ Q` 互素）时，
  中国剩余定理把解集变成 `P * Q` 的陪集，精确计数仍为 `q ^ (n - (d + e))`；
- `card_fixed_sum_self`：`P = Q` 时，两条件共存当且仅当 `P ∣ A`；
  共存则计数退化为 `q ^ (n - d)`，否则为零。

这组定理说明：形式读数本身不变，改变样本的次数预算或加法关系，
相关性就从独立变为互斥或相容。局部密度是计数结果，不是素数对下界。
-/

namespace FormalDerivativeParity

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F]

/-- `n` 次首一多项式。 -/
abbrev MonicDeg (n : ℕ) : Type _ := { p : F[X] // p.Monic ∧ p.natDegree = n }

/-- 首一多项式与“次数 `< n` 的多项式”之间的标准等价：加上 `X ^ n`。 -/
noncomputable def monicDegEquiv (n : ℕ) : MonicDeg (F := F) n ≃ (Fin n → F) :=
  (Polynomial.monicEquivDegreeLT (R := F) n).trans (Polynomial.degreeLTEquiv F n).toEquiv

noncomputable instance monicDegFintype (n : ℕ) : Fintype (MonicDeg (F := F) n) :=
  Fintype.ofEquiv (Fin n → F) (monicDegEquiv (F := F) n).symm

/-- `n` 次首一多项式共有 `q ^ n` 个。 -/
theorem card_monicDeg (n : ℕ) :
    Fintype.card (MonicDeg (F := F) n) = Fintype.card F ^ n := by
  calc Fintype.card (MonicDeg (F := F) n)
      = Fintype.card (Fin n → F) := Fintype.card_congr (monicDegEquiv (F := F) n)
    _ = Fintype.card F ^ n := by simp

/-- 首一 `P`（次数 `d ≤ n`）整除的 `n` 次首一样本恰有 `q ^ (n - d)` 个。 -/
theorem card_dvd (P : F[X]) (hP : P.Monic) {d n : ℕ} (hd : P.natDegree = d) (h : d ≤ n) :
    Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 } = Fintype.card F ^ (n - d) := by
  classical
  have hmulDiv : ∀ (p : MonicDeg (F := F) n), P ∣ p.1 →
      P * (p.1 /ₘ P) = p.1 := by
    intro p hp
    have hmod : p.1 %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr hp
    have h := p.1.modByMonic_add_div P
    rw [hmod, zero_add] at h
    exact h
  let e : MonicDeg (F := F) (n - d) ≃ { p : MonicDeg (F := F) n // P ∣ p.1 } :=
    { toFun := fun H => by
        have hdeg : (P * H.1).natDegree = n := by
          rw [natDegree_mul hP.ne_zero H.2.1.ne_zero, hd, H.2.2, Nat.add_sub_of_le h]
        exact ⟨⟨P * H.1, hP.mul H.2.1, hdeg⟩, ⟨H.1, rfl⟩⟩
      invFun := fun p => by
        have hmul : P * (p.1.1 /ₘ P) = p.1.1 := hmulDiv p.1 p.2
        have hHmonic : (p.1.1 /ₘ P).Monic :=
          hP.of_mul_monic_left (by rw [hmul]; exact p.1.2.1)
        have hHdeg : (p.1.1 /ₘ P).natDegree = n - d := by
          have h1 : p.1.1.natDegree = P.natDegree + (p.1.1 /ₘ P).natDegree := by
            have h2 : (P * (p.1.1 /ₘ P)).natDegree
                = P.natDegree + (p.1.1 /ₘ P).natDegree :=
              natDegree_mul hP.ne_zero hHmonic.ne_zero
            rwa [hmul] at h2
          rw [hd, p.1.2.2] at h1
          omega
        exact ⟨p.1.1 /ₘ P, hHmonic, hHdeg⟩
      left_inv := fun H => by
        apply Subtype.ext
        exact Polynomial.mul_divByMonic_cancel_left H.1 hP
      right_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        exact hmulDiv p.1 p.2 }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, card_monicDeg]

/-- 与固定余数 `r`（`deg r < d`）同余的 `n` 次首一样本数同样是 `q ^ (n - d)`：
`p ↦ p - r` 把“`P ∣ p - r`”的样本双射到“`P ∣ p`”的样本。 -/
theorem card_dvd_sub (P r : F[X]) (hP : P.Monic) {d n : ℕ} (hd : P.natDegree = d)
    (hr : r.degree < ((d : ℕ) : WithBot ℕ)) (h : d ≤ n) :
    Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 - r } = Fintype.card F ^ (n - d) := by
  classical
  have hrn : r.degree < ((n : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le hr (by exact_mod_cast h)
  have key : ∀ p : MonicDeg (F := F) n, r.degree < p.1.degree := by
    intro p
    rw [degree_eq_natDegree p.2.1.ne_zero, p.2.2]
    exact hrn
  let e' : { p : MonicDeg (F := F) n // P ∣ p.1 - r } ≃
      { p : MonicDeg (F := F) n // P ∣ p.1 } :=
    { toFun := fun p => ⟨⟨p.1.1 - r, p.1.2.1.sub_of_left (key p.1), by
          rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by
            rw [degree_neg]
            exact key p.1), p.1.2.2]⟩, p.2⟩
      invFun := fun p => ⟨⟨p.1.1 + r, p.1.2.1.add_of_left (key p.1), by
          rw [natDegree_add_eq_left_of_degree_lt (key p.1), p.1.2.2]⟩, by
          simpa using p.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        show (p.1.1 - r) + r = p.1.1
        ring
      right_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        show (p.1.1 + r) - r = p.1.1
        ring }
  rw [Nat.card_congr e']
  exact card_dvd P hP hd h

/-- 次数低于 `n` 的平移不改变 `n` 次首一性（减法方向）。 -/
theorem monic_sub_of_degree_lt {p A : F[X]} {n : ℕ} (hp : p.Monic) (hpn : p.natDegree = n)
    (hA : A.degree < ((n : ℕ) : WithBot ℕ)) : (p - A).Monic ∧ (p - A).natDegree = n := by
  have hpdeg : p.degree = ((n : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hp.ne_zero, hpn]
  have hlt : A.degree < p.degree := by rwa [hpdeg]
  refine ⟨hp.sub_of_left hlt, ?_⟩
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), hpn]

/-- 次数低于 `n` 的平移不改变 `n` 次首一性（加法方向）。 -/
theorem monic_add_of_degree_lt {p A : F[X]} {n : ℕ} (hp : p.Monic) (hpn : p.natDegree = n)
    (hA : A.degree < ((n : ℕ) : WithBot ℕ)) : (p + A).Monic ∧ (p + A).natDegree = n := by
  have hpdeg : p.degree = ((n : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hp.ne_zero, hpn]
  have hlt : A.degree < p.degree := by rwa [hpdeg]
  refine ⟨hp.add_of_left hlt, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt hlt, hpn]

/-- `P * Q` 整除的 `n` 次首一样本恰有 `q ^ (n - (d + e))` 个。 -/
theorem card_dvd_mul (P Q : F[X]) (hP : P.Monic) (hQ : Q.Monic)
    {d e n : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e) (h : d + e ≤ n) :
    Nat.card { p : MonicDeg (F := F) n // P * Q ∣ p.1 }
      = Fintype.card F ^ (n - (d + e)) := by
  have hPQ : (P * Q).Monic := hP.mul hQ
  have hPQdeg : (P * Q).natDegree = d + e := by
    rw [natDegree_mul hP.ne_zero hQ.ne_zero, hd, he]
  exact card_dvd (P * Q) hPQ hPQdeg h

/-- 互素 `P, Q` 同时整除的样本数：与 `P * Q` 整除的样本数相同。 -/
theorem card_dvd_both (P Q : F[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hcop : IsCoprime P Q) {d e n : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (h : d + e ≤ n) :
    Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ p.1 }
      = Fintype.card F ^ (n - (d + e)) := by
  classical
  let e' : { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ p.1 } ≃
      { p : MonicDeg (F := F) n // P * Q ∣ p.1 } :=
    { toFun := fun p => ⟨p.1, (and_dvd_mul hcop).mp p.2⟩
      invFun := fun p => ⟨p.1, (and_dvd_mul hcop).mpr p.2⟩
      left_inv := fun p => by apply Subtype.ext; rfl
      right_inv := fun p => by apply Subtype.ext; rfl }
  rw [Nat.card_congr e', card_dvd_mul P Q hP hQ hd he h]

/-- 次数预算 `d + e ≤ n` 下的精确独立性。 -/
theorem independent_card (P Q : F[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hcop : IsCoprime P Q) {d e n : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (h : d + e ≤ n) :
    Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ p.1 } * Fintype.card F ^ n
      = Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 }
        * Nat.card { p : MonicDeg (F := F) n // Q ∣ p.1 } := by
  rw [card_dvd_both P Q hP hQ hcop hd he h,
    card_dvd P hP hd (le_trans (Nat.le_add_right d e) h),
    card_dvd Q hQ he (le_trans (Nat.le_add_left e d) h),
    ← pow_add, ← pow_add]
  congr 1
  omega

/-- 次数预算不足时两事件互斥：计数为零。 -/
theorem card_dvd_both_eq_zero (P Q : F[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hcop : IsCoprime P Q) {d e n : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (h : n < d + e) :
    Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ p.1 } = 0 := by
  classical
  haveI : IsEmpty { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ p.1 } :=
    ⟨fun p => no_common_multiple hP hQ hcop hd he h p.1.2.1 p.1.2.2 p.2⟩
  exact Nat.card_of_isEmpty

/-- 固定和的 CRT 计数：`P ∣ F` 与 `Q ∣ A - F`（`P, Q` 互素）的样本数为
`q ^ (n - (d + e))`。 -/
theorem card_fixed_sum (P Q A : F[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hcop : IsCoprime P Q) {d e n : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (h : d + e ≤ n) :
    Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ A - p.1 }
      = Fintype.card F ^ (n - (d + e)) := by
  classical
  obtain ⟨r, hrP, hrQ⟩ := crt_particular_solution (P := P) (Q := Q) (A := A) hcop
  let R : F[X] := P * Q
  have hR : R.Monic := hP.mul hQ
  have hR_ne : R ≠ 0 := hR.ne_zero
  have hRdeg : R.natDegree = d + e := by
    rw [show R = P * Q from rfl, natDegree_mul hP.ne_zero hQ.ne_zero, hd, he]
  let r' : F[X] := r %ₘ R
  have hr'deg : r'.degree < ((d + e : ℕ) : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt r hR
    rwa [Polynomial.degree_eq_natDegree hR_ne, hRdeg] at hlt
  have hrr' : r - r' = R * (r /ₘ R) := by
    have h' := r.modByMonic_add_div R
    rw [show r %ₘ R = r' from rfl] at h'
    exact (sub_eq_iff_eq_add).mpr (by simpa [add_comm] using h'.symm)
  have hPrr' : P ∣ r - r' := (dvd_mul_right P Q).trans ⟨r /ₘ R, hrr'⟩
  have hQrr' : Q ∣ r - r' := (dvd_mul_left Q P).trans ⟨r /ₘ R, hrr'⟩
  have hPr' : P ∣ r' := by
    have h2 : r' = r - (r - r') := by ring
    rw [h2]
    exact hrP.sub hPrr'
  have hQr' : Q ∣ A - r' := by
    have h2 : A - r' = (A - r) + (r - r') := by ring
    rw [h2]
    exact hrQ.add hQrr'
  have hfixed : ∀ p : { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ A - p.1 },
      R ∣ p.1.1 - r' := by
    intro p
    have h1 : P * Q ∣ p.1.1 - r := (fixed_sum_coset hcop hrP hrQ).mp p.2
    have h2 : p.1.1 - r' = (p.1.1 - r) + (r - r') := by ring
    rw [h2]
    exact h1.add ⟨r /ₘ R, hrr'⟩
  let e' : MonicDeg (F := F) (n - (d + e)) ≃
      { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ A - p.1 } :=
    { toFun := fun H => by
        have hHne : H.1 ≠ 0 := H.2.1.ne_zero
        have hRHdeg : (R * H.1).natDegree = d + e + H.1.natDegree := by
          rw [natDegree_mul hR_ne hHne, hRdeg]
        have hRHne : R * H.1 ≠ 0 := mul_ne_zero hR_ne hHne
        have hdegRH : ((d + e : ℕ) : WithBot ℕ) ≤ (R * H.1).degree := by
          rw [Polynomial.degree_eq_natDegree hRHne, hRHdeg]
          exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
        have hr'_lt : r'.degree < (R * H.1).degree := lt_of_lt_of_le hr'deg hdegRH
        have hmonic : (r' + R * H.1).Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt hr'_lt,
            (hR.mul H.2.1).leadingCoeff]
        have hnat : (r' + R * H.1).natDegree = n := by
          rw [Polynomial.natDegree_add_eq_right_of_degree_lt hr'_lt, hRHdeg, H.2.2]
          omega
        refine ⟨⟨r' + R * H.1, hmonic, hnat⟩, ?_, ?_⟩
        · exact hPr'.add ((dvd_mul_right P Q).trans (dvd_mul_right R H.1))
        · have hsub : A - (r' + R * H.1) = (A - r') - R * H.1 := by ring
          rw [hsub]
          exact hQr'.sub ((dvd_mul_left Q P).trans (dvd_mul_right R H.1))
      invFun := fun p => by
        have hdiv : R ∣ p.1.1 - r' := hfixed p
        have hmul : R * ((p.1.1 - r') /ₘ R) = p.1.1 - r' := by
          have hmod : (p.1.1 - r') %ₘ R = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hR).mpr hdiv
          have h' := (p.1.1 - r').modByMonic_add_div R
          rw [hmod, zero_add] at h'
          exact h'
        let H : F[X] := (p.1.1 - r') /ₘ R
        have hpdecomp : p.1.1 = r' + R * H := by
          have h' : R * H = p.1.1 - r' := hmul
          rw [h']
          ring
        have hHne : H ≠ 0 := by
          intro h0
          have hpr : p.1.1 = r' := by
            have h' : R * H = p.1.1 - r' := hmul
            rw [h0, mul_zero] at h'
            exact sub_eq_zero.mp h'.symm
          have hdegp : p.1.1.degree = ((n : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree p.1.2.1.ne_zero, p.1.2.2]
          rw [← hpr, hdegp] at hr'deg
          exact absurd hr'deg (not_lt.mpr (WithBot.coe_le_coe.mpr h))
        have hRHdeg : (R * H).natDegree = d + e + H.natDegree := by
          rw [natDegree_mul hR_ne hHne, hRdeg]
        have hRHne : R * H ≠ 0 := mul_ne_zero hR_ne hHne
        have hdegRH : ((d + e : ℕ) : WithBot ℕ) ≤ (R * H).degree := by
          rw [Polynomial.degree_eq_natDegree hRHne, hRHdeg]
          exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
        have hr'_lt : r'.degree < (R * H).degree := lt_of_lt_of_le hr'deg hdegRH
        have hsumMonic : (r' + R * H).Monic := by
          rw [← hpdecomp]
          exact p.1.2.1
        have hHlead : H.leadingCoeff = 1 := by
          have h1 : (R * H).leadingCoeff = 1 := by
            have h2 := hsumMonic
            rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt hr'_lt] at h2
            exact h2
          rwa [Polynomial.leadingCoeff_mul, hR.leadingCoeff, one_mul] at h1
        have hHmonic : H.Monic := hHlead
        have hHdeg : H.natDegree = n - (d + e) := by
          have h1 : p.1.1.natDegree = d + e + H.natDegree := by
            rw [hpdecomp, Polynomial.natDegree_add_eq_right_of_degree_lt hr'_lt, hRHdeg]
          rw [p.1.2.2] at h1
          omega
        exact ⟨H, hHmonic, hHdeg⟩
      left_inv := fun H => by
        apply Subtype.ext
        show ((r' + R * H.1) - r') /ₘ R = H.1
        rw [show r' + R * H.1 - r' = R * H.1 from by ring]
        exact Polynomial.mul_divByMonic_cancel_left H.1 hR
      right_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        show r' + R * ((p.1.1 - r') /ₘ R) = p.1.1
        have hmod : (p.1.1 - r') %ₘ R = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hR).mpr (hfixed p)
        have h' := (p.1.1 - r').modByMonic_add_div R
        rw [hmod, zero_add] at h'
        rw [h']
        ring }
  rw [← Nat.card_congr e', Nat.card_eq_fintype_card, card_monicDeg]

/-- 固定和且 `P = Q`：共存当且仅当 `P ∣ A`；共存时计数为 `q ^ (n - d)`。 -/
theorem card_fixed_sum_self (P A : F[X]) (hP : P.Monic) {d n : ℕ}
    (hd : P.natDegree = d) (h : d ≤ n) :
    (P ∣ A →
      Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 ∧ P ∣ A - p.1 }
        = Fintype.card F ^ (n - d)) ∧
    (¬ P ∣ A →
      Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 ∧ P ∣ A - p.1 } = 0) := by
  constructor
  · intro hPA
    let e'' : { p : MonicDeg (F := F) n // P ∣ p.1 ∧ P ∣ A - p.1 } ≃
        { p : MonicDeg (F := F) n // P ∣ p.1 } :=
      { toFun := fun p => ⟨p.1, p.2.1⟩
        invFun := fun p => ⟨p.1, p.2,
          (fixed_sum_compat_iff p.2).mpr hPA⟩
        left_inv := fun p => by apply Subtype.ext; rfl
        right_inv := fun p => by apply Subtype.ext; rfl }
    rw [Nat.card_congr e'', card_dvd P hP hd h]
  · intro hPA
    haveI : IsEmpty { p : MonicDeg (F := F) n // P ∣ p.1 ∧ P ∣ A - p.1 } :=
      ⟨fun p => hPA ((fixed_sum_compat_iff p.2.1).mp p.2.2)⟩
    exact Nat.card_of_isEmpty

/-- 两个互素模数、两个给定余数：`n` 次首一样本数仍为 `q ^ (n - (d + e))`。
证明把 `p` 平移 `A` 化归到 `card_fixed_sum`。 -/
theorem card_dvd_two {P Q A B : F[X]} (hP : P.Monic) (hQ : Q.Monic) (hcop : IsCoprime P Q)
    {d e n : ℕ} (hd : P.natDegree = d) (he : Q.natDegree = e)
    (ha : A.degree < ((d : ℕ) : WithBot ℕ)) (h : d + e ≤ n) :
    Nat.card { p : MonicDeg (F := F) n // P ∣ p.1 - A ∧ Q ∣ p.1 - B }
      = Fintype.card F ^ (n - (d + e)) := by
  classical
  have hAn : A.degree < ((n : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le ha (by exact_mod_cast (le_trans (Nat.le_add_right d e) h))
  let e' : { p : MonicDeg (F := F) n // P ∣ p.1 - A ∧ Q ∣ p.1 - B } ≃
      { p : MonicDeg (F := F) n // P ∣ p.1 ∧ Q ∣ B - A - p.1 } :=
    { toFun := fun p => ⟨⟨p.1.1 - A, (monic_sub_of_degree_lt p.1.2.1 p.1.2.2 hAn).1,
          (monic_sub_of_degree_lt p.1.2.1 p.1.2.2 hAn).2⟩, p.2.1, by
          have hsub : B - A - (p.1.1 - A) = -(p.1.1 - B) := by ring
          rw [hsub]
          exact dvd_neg.mpr p.2.2⟩
      invFun := fun p => ⟨⟨p.1.1 + A, (monic_add_of_degree_lt p.1.2.1 p.1.2.2 hAn).1,
          (monic_add_of_degree_lt p.1.2.1 p.1.2.2 hAn).2⟩, by
          simpa using p.2.1, by
          have hsub : p.1.1 + A - B = -(B - A - p.1.1) := by ring
          rw [hsub]
          exact dvd_neg.mpr p.2.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        show (p.1.1 - A) + A = p.1.1
        ring
      right_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        show (p.1.1 + A) - A = p.1.1
        ring }
  rw [Nat.card_congr e']
  exact card_fixed_sum P Q (B - A) hP hQ hcop hd he h

end FormalDerivativeParity
