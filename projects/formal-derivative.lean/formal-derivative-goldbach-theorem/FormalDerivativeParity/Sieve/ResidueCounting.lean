import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# 区间内的剩余类计数

固定 `d > 0` 与剩余类集合 `R ⊆ {0, …, d - 1}`，令

    c(A, B; d, R) = #{n ∈ Icc A B | n % d ∈ R},   L = B - A + 1.

本模块证明**逐模数、无平均**的计数精度

    |c(A, B; d, R) - L * |R| / d| ≤ |R|.

证明只切分区间：把 `Icc A B` 写成 `⌊L/d⌋` 个长度 `d` 的完整块与一个长度
`< d` 的尾部。完整块中每个剩余类恰好出现一次（`n ↦ n % d` 在长度 `d` 的
块上是到 `range d` 的双射），尾部中 `n ↦ n % d` 仍是单射。

这是固定差对筛的余项来源：对平方自由 `d`，条件 `d ∣ n(n+h)` 等价于
`n % d` 落在根类集合中，于是“余项 ≤ 根类个数”是整数计数的直接推论，
既不需要素数分布，也不需要任何模数平均（Bombieri–Vinogradov 型输入）。
-/

namespace FormalDerivativeParity

open Finset

/-- `(x + k) % d = x % d` 且 `k < d` 时 `k = 0`。

这是“长度不超过 `d` 的整数块中，同余类不会重复”的算术核心。 -/
theorem add_mod_eq_self_iff {d : ℕ} (hd : 0 < d) {x k : ℕ} (hk : k < d) :
    (x + k) % d = x % d ↔ k = 0 := by
  constructor
  · intro h
    have h1 : (x + k) % d = (x % d + k % d) % d := Nat.add_mod x k d
    rw [h1] at h
    have hxd : x % d < d := Nat.mod_lt _ hd
    have hkd : k % d < d := Nat.mod_lt _ hd
    have hk0 : k % d = 0 := by
      rcases Nat.lt_or_ge (x % d + k % d) d with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h
        omega
      · have h' : (x % d + k % d) % d = (x % d + k % d - d) % d := Nat.mod_eq_sub_mod hge
        rw [h', Nat.mod_eq_of_lt (by omega)] at h
        omega
    exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hk0) hk
  · rintro rfl
    simp

/-- 长度不超过 `d` 的连续整数块上，`n ↦ n % d` 是单射。 -/
theorem mod_injOn_Ico {d : ℕ} (hd : 0 < d) {c L : ℕ} (hL : L ≤ d) :
    ∀ x ∈ Finset.Ico c (c + L), ∀ y ∈ Finset.Ico c (c + L),
      x % d = y % d → x = y := by
  intro x hx y hy hxy
  rw [Finset.mem_Ico] at hx hy
  rcases le_total x y with hle | hle
  · obtain ⟨k, rfl⟩ : ∃ k, y = x + k := ⟨y - x, by omega⟩
    have hk : k < d := by omega
    have hk0 : k = 0 := (add_mod_eq_self_iff hd hk).mp hxy.symm
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, x = y + k := ⟨x - y, by omega⟩
    have hk : k < d := by omega
    have hk0 : k = 0 := (add_mod_eq_self_iff hd hk).mp hxy
    omega

/-- 长度恰为 `d` 的整数块中，`n ↦ n % d` 是到 `range d` 的双射。 -/
theorem image_mod_Ico_eq_range {d : ℕ} (hd : 0 < d) (c : ℕ) :
    (Finset.Ico c (c + d)).image (fun n => n % d) = Finset.range d := by
  have hinj := mod_injOn_Ico (d := d) hd (c := c) (L := d) le_rfl
  have hcard : ((Finset.Ico c (c + d)).image (fun n => n % d)).card = d := by
    rw [Finset.card_image_of_injOn]
    · rw [Nat.card_Ico]
      omega
    · intro x hx y hy h
      exact hinj x hx y hy h
  have hsub : (Finset.Ico c (c + d)).image (fun n => n % d) ⊆ Finset.range d := by
    intro n hn
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [hcard, Finset.card_range]

/-- **完整块**：长度 `d` 的整数块中，模 `d` 落在 `R` 的整数恰有 `|R|` 个。 -/
theorem card_filter_mod_block {d : ℕ} (hd : 0 < d) (c : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < d) :
    ((Finset.Ico c (c + d)).filter (fun n => n % d ∈ R)).card = R.card := by
  classical
  have hinj := mod_injOn_Ico (d := d) hd (c := c) (L := d) le_rfl
  have himg := image_mod_Ico_eq_range hd c
  refine Finset.card_bij (fun n _ => n % d) ?hmem ?hinj ?hsurj
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro x hx y hy h
    exact hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h
  · intro r hr
    have hrrange : r ∈ Finset.range d := Finset.mem_range.mpr (hR r hr)
    rw [← himg] at hrrange
    obtain ⟨n, hn, hnr⟩ := Finset.mem_image.mp hrrange
    exact ⟨n, Finset.mem_filter.mpr ⟨hn, hnr ▸ hr⟩, hnr⟩

/-- **短块上界**：长度不超过 `d` 的整数块中，模 `d` 落在 `R` 的整数至多 `|R|` 个。 -/
theorem card_filter_mod_block_le {d : ℕ} (hd : 0 < d) (c L : ℕ) (hL : L ≤ d) (R : Finset ℕ) :
    ((Finset.Ico c (c + L)).filter (fun n => n % d ∈ R)).card ≤ R.card := by
  classical
  have hinj := mod_injOn_Ico (d := d) hd (c := c) (L := L) hL
  have hsub : ((Finset.Ico c (c + L)).filter (fun n => n % d ∈ R)).image (fun n => n % d)
      ⊆ R := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hn).2
  calc ((Finset.Ico c (c + L)).filter (fun n => n % d ∈ R)).card
      = (((Finset.Ico c (c + L)).filter (fun n => n % d ∈ R)).image
          (fun n => n % d)).card := by
        rw [Finset.card_image_of_injOn]
        intro x hx y hy h
        exact hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h
    _ ≤ R.card := Finset.card_le_card hsub

/-- **整块累加**：`q` 个长度 `d` 的完整块中，模 `d` 落在 `R` 的整数恰有 `q * |R|` 个。 -/
theorem card_filter_mod_full_blocks (d : ℕ) (hd : 0 < d) (A : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < d) :
    ∀ q : ℕ, ((Finset.Ico A (A + q * d)).filter (fun n => n % d ∈ R)).card = q * R.card := by
  intro q
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hstep : A + (q + 1) * d = A + q * d + d := by ring
    rw [hstep]
    have hdecomp : Finset.Ico A (A + q * d + d)
        = Finset.Ico A (A + q * d) ∪ Finset.Ico (A + q * d) (A + q * d + d) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico A (A + q * d)) (Finset.Ico (A + q * d) (A + q * d + d)) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      rw [Finset.mem_Ico] at hn hn'
      omega
    rw [hdecomp, Finset.filter_union, Finset.card_union_of_disjoint, ih,
      card_filter_mod_block hd (A + q * d) R hR]
    · ring
    · exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- **主估计**：区间内模 `d` 落在 `R` 的整数个数与 `L * |R| / d` 相差不超过 `|R|`。 -/
theorem card_filter_mod_sub_le {d : ℕ} (hd : 0 < d) (A B : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < d) :
    |(((Finset.Icc A B).filter (fun n => n % d ∈ R)).card : ℝ)
        - ((B - A + 1 : ℕ) : ℝ) * (R.card : ℝ) / (d : ℝ)| ≤ (R.card : ℝ) := by
  classical
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hR0 : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  rcases lt_or_ge B A with hlt | hle
  · -- 空区间
    have hempty : Finset.Icc A B = ∅ := Finset.Icc_eq_empty (by omega)
    have hL : B - A + 1 = 1 := by omega
    rw [hempty, hL]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Nat.cast_one, one_mul,
      zero_sub, abs_neg]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hdR]
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  · -- 非空区间：`Icc A B = Ico A (B + 1)`
    set L := B - A + 1 with hLdef
    set q := L / d with hq
    set s := L % d with hs
    have hqds : q * d + s = L := by
      rw [hq, hs, mul_comm]
      exact Nat.div_add_mod L d
    have hslt : s < d := by rw [hs]; exact Nat.mod_lt _ hd
    have hIccIco : Finset.Icc A B = Finset.Ico A (A + L) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hsplit : Finset.Ico A (A + L) = Finset.Ico A (A + q * d) ∪ Finset.Ico (A + q * d) (A + q * d + s) := by
      rw [← hqds]
      ext n
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico A (A + q * d)) (Finset.Ico (A + q * d) (A + q * d + s)) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      rw [Finset.mem_Ico] at hn hn'
      omega
    have htail : ((Finset.Ico (A + q * d) (A + q * d + s)).filter
        (fun n => n % d ∈ R)).card ≤ R.card :=
      card_filter_mod_block_le hd (A + q * d) s (le_of_lt hslt) R
    have hcnt : ((Finset.Icc A B).filter (fun n => n % d ∈ R)).card
        = q * R.card
          + ((Finset.Ico (A + q * d) (A + q * d + s)).filter
            (fun n => n % d ∈ R)).card := by
      rw [hIccIco, hsplit, Finset.filter_union, Finset.card_union_of_disjoint,
        card_filter_mod_full_blocks d hd A R hR q]
      exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    set t := ((Finset.Ico (A + q * d) (A + q * d + s)).filter
      (fun n => n % d ∈ R)).card with ht
    have htle : (t : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast htail
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
    have hqs : (L : ℝ) = (q : ℝ) * (d : ℝ) + (s : ℝ) := by
      rw [← hqds]; push_cast; ring
    rw [hcnt, Nat.cast_add, Nat.cast_mul, hqs]
    have hkey : ((q : ℝ) * (R.card : ℝ) + (t : ℝ))
        - ((q : ℝ) * (d : ℝ) + (s : ℝ)) * (R.card : ℝ) / (d : ℝ)
        = (t : ℝ) - (s : ℝ) * (R.card : ℝ) / (d : ℝ) := by
      field_simp
      ring
    rw [hkey, abs_le]
    have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    constructor
    · have h1 : (s : ℝ) * (R.card : ℝ) / (d : ℝ) ≤ (R.card : ℝ) := by
        rw [div_le_iff₀ hdR]
        have : (s : ℝ) ≤ (d : ℝ) - 1 := by
          have h2 : s + 1 ≤ d := by omega
          have hc : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h2
          linarith
        nlinarith
      linarith
    · have h1 : (0 : ℝ) ≤ (s : ℝ) * (R.card : ℝ) / (d : ℝ) := by positivity
      linarith

end FormalDerivativeParity
