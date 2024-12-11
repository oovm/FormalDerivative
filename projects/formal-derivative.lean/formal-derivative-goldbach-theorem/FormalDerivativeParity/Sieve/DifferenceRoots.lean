import FormalDerivativeParity.Sieve.ResidueCounting
import FormalDerivativeParity.Estimates.SquarefreeRootClasses
import Mathlib.Tactic

/-!
# 序列 `n (n + h)` 的根类计数

固定 `h`。对平方自由模数 `d`，记

    pairRoots h d = {r < d | d ∣ r (r + h)},     ρ_h(d) = #pairRoots h d.

本模块把两件事接起来：

* **局部根数**（`card_zmod_roots_prime`）：模素数 `p`，方程 `x (x + h) = 0`
  恰有 `1` 个解（`p ∣ h`，两根重合）或 `2` 个解（`p ∤ h`）；
  通过复用的 CRT 乘积公式 `root_card_prod_general` 得到 `ρ_h(d) = ∏_{p|d} ρ_h(p)`
  （`card_pairRoots_eq_prod`）。
* **区间计数**（`card_dvd_mul_add_sub_le`）：区间 `Icc A B` 中满足 `d ∣ n (n + h)`
  的整数个数与 `L ρ_h(d) / d` 相差不超过 `ρ_h(d)`，其中 `L = B - A + 1`。

这两条合起来就是固定差对筛的**余项**：`|R_d| ≤ ρ_h(d)`。每一步都是整数计数，
不需要素数分布，也不需要对模数作平均。
-/

namespace FormalDerivativeParity

open Finset

/-- 根类集合：`r < d` 且 `d ∣ r (r + h)`。 -/
def pairRoots (h d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r => d ∣ r * (r + h))

theorem mem_pairRoots {h d r : ℕ} :
    r ∈ pairRoots h d ↔ r < d ∧ d ∣ r * (r + h) := by
  simp [pairRoots]

/-- 局部根数个数的乘积形式。 -/
def pairRho (h d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, (if p ∣ h then 1 else 2)

/-- 模素数 `p` 的方程 `x (x + h) = 0` 的解数：`p ∣ h` 时 `1`，否则 `2`。 -/
theorem card_zmod_roots_prime {p h : ℕ} (hp : p.Prime) :
    Nat.card {x : ZMod p // x * (x + (h : ZMod p)) = 0} = if p ∣ h then 1 else 2 := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hiff : ∀ x : ZMod p, x * ((h : ZMod p) - ((p - 1 : ℕ) : ZMod p) * x) = 0 ↔
      x * (x + (h : ZMod p)) = 0 := by
    intro x
    rw [hcast]
    constructor
    · intro hx
      rw [← hx]
      ring
    · intro hx
      rw [← hx]
      ring
  have hnot : ¬ p ∣ p - 1 := by
    intro hdvd
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have := Nat.le_of_dvd hpos hdvd
    omega
  have hcard := local_root_card_general (ℓ := p) (N := h) (r := p - 1) hp
  rw [ite_eq_right hnot] at hcard
  have heq : Fintype.card {x : ZMod p // x * (x + (h : ZMod p)) = 0}
      = Fintype.card {x : ZMod p // x * ((h : ZMod p) - ((p - 1 : ℕ) : ZMod p) * x) = 0} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun x => (hiff x).symm))
  rw [Nat.card_eq_fintype_card, heq, hcard]

/-- `pairRoots h d` 与 `ZMod d` 中方程 `x (x + h) = 0` 的解一一对应。 -/
theorem card_pairRoots_eq_zmod {h d : ℕ} (hd : 0 < d) :
    (pairRoots h d).card = Nat.card {x : ZMod d // x * (x + (h : ZMod d)) = 0} := by
  classical
  haveI : NeZero d := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun r _ => (r : ZMod d)) ?hmem ?hinj ?hsurj
  · intro r hr
    obtain ⟨-, hdvd⟩ := mem_pairRoots.mp hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcast : ((r * (r + h) : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr hdvd
    push_cast at hcast
    exact hcast
  · intro r1 hr1 r2 hr2 heq
    have h1 : r1 < d := (mem_pairRoots.mp hr1).1
    have h2 : r2 < d := (mem_pairRoots.mp hr2).1
    exact (ZMod.natCast_eq_natCast_iff r1 r2 d).mp heq |>.eq_of_lt_of_lt h1 h2
  · intro x hx
    have hx2 : x * (x + (h : ZMod d)) = 0 := (Finset.mem_filter.mp hx).2
    have hxval : ((x.val : ℕ) : ZMod d) = x := ZMod.natCast_zmod_val x
    refine ⟨x.val, ?_, ?_⟩
    · rw [mem_pairRoots]
      refine ⟨ZMod.val_lt x, ?_⟩
      have hzero : ((x.val * (x.val + h) : ℕ) : ZMod d) = 0 := by
        push_cast
        rw [hxval]
        exact hx2
      exact (ZMod.natCast_eq_zero_iff _ d).mp hzero
    · exact hxval

/-- **根类计数**：平方自由 `d > 0` 的根类个数为 `ρ_h(d) = ∏_{p|d} (1 或 2)`。 -/
theorem card_pairRoots_eq_prod {h d : ℕ} (hd : 0 < d) (hsf : Squarefree d) :
    (pairRoots h d).card = pairRho h d := by
  classical
  rw [card_pairRoots_eq_zmod hd]
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hnot : ∀ p ∈ d.primeFactors, ¬ p ∣ d - 1 := by
    intro p hp hdvd
    have hpdiv : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpp : p.Prime := hprime p hp
    have h1 : p ∣ d - (d - 1) := Nat.dvd_sub hpdiv hdvd
    have h2 : d - (d - 1) = 1 := by omega
    rw [h2] at h1
    exact hpp.not_dvd_one h1
  have hcast : ((d - 1 : ℕ) : ZMod d) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hiff : ∀ x : ZMod d,
      x * ((h : ZMod d) - ((d - 1 : ℕ) : ZMod d) * x) = 0 ↔ x * (x + (h : ZMod d)) = 0 := by
    intro x
    rw [hcast]
    constructor
    · intro hx
      rw [← hx]
      ring
    · intro hx
      rw [← hx]
      ring
  have hcard := root_card_prod_general (S := d.primeFactors) hprime h (d - 1)
  have hprod1 : (∏ ℓ : d.primeFactors, (ℓ : ℕ)) = ∏ p ∈ d.primeFactors, p :=
    Finset.prod_coe_sort (s := d.primeFactors) (f := fun p : ℕ => p)
  have hprod2 : (∏ ℓ : d.primeFactors, localRootCount (ℓ : ℕ) h (d - 1))
      = ∏ p ∈ d.primeFactors, localRootCount p h (d - 1) :=
    Finset.prod_coe_sort (s := d.primeFactors) (f := fun p : ℕ => localRootCount p h (d - 1))
  rw [hprod1, hprod2] at hcard
  rw [Nat.prod_primeFactors_of_squarefree hsf] at hcard
  have heq : Nat.card {x : ZMod d // x * (x + (h : ZMod d)) = 0}
      = Nat.card {x : ZMod d // x * ((h : ZMod d) - ((d - 1 : ℕ) : ZMod d) * x) = 0} :=
    Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun x => (hiff x).symm))
  rw [heq, hcard, pairRho]
  exact Finset.prod_congr rfl (fun p hp => by rw [localRootCount, ite_eq_right (hnot p hp)])

/-- `d ∣ n (n + h)` 等价于 `n % d` 落在根类集合中。 -/
theorem dvd_mul_add_iff_mod_mem {h d n : ℕ} (hd : 0 < d) :
    d ∣ n * (n + h) ↔ n % d ∈ pairRoots h d := by
  have hnm : n ≡ n % d [MOD d] := by
    rw [Nat.ModEq, Nat.mod_mod]
  have hmod : n * (n + h) % d = (n % d) * ((n % d) + h) % d :=
    hnm.mul (hnm.add_right h)
  rw [mem_pairRoots]
  constructor
  · intro hdvd
    refine ⟨Nat.mod_lt _ hd, ?_⟩
    have h0 : n * (n + h) % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  · rintro ⟨-, hdvd⟩
    have h0 : (n % d) * ((n % d) + h) % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [← hmod] at h0
    exact Nat.dvd_of_mod_eq_zero h0

/-- **筛法余项**：平方自由 `d > 0` 时，区间内 `d ∣ n (n + h)` 的整数个数
与 `L ρ_h(d) / d` 相差不超过 `ρ_h(d)`。 -/
theorem card_dvd_mul_add_sub_le {h d A B : ℕ} (hd : 0 < d) (hsf : Squarefree d) :
    |(((Finset.Icc A B).filter (fun n => d ∣ n * (n + h))).card : ℝ)
        - ((B - A + 1 : ℕ) : ℝ) * (pairRho h d : ℝ) / (d : ℝ)| ≤ (pairRho h d : ℝ) := by
  classical
  have hfilter : ((Finset.Icc A B).filter (fun n => d ∣ n * (n + h)))
      = (Finset.Icc A B).filter (fun n => n % d ∈ pairRoots h d) := by
    apply Finset.filter_congr
    intro n _
    exact dvd_mul_add_iff_mod_mem hd
  rw [hfilter]
  have hbound := card_filter_mod_sub_le hd A B (pairRoots h d)
    (fun r hr => (mem_pairRoots.mp hr).1)
  rw [card_pairRoots_eq_prod hd hsf] at hbound
  exact hbound

end FormalDerivativeParity
