import FormalDerivativeRiemann.KummerBombieriGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 矩形单项式族与碰撞不等式化简（逻辑块 S83）

取 `ι=Fin m × Fin K`、`j(i)=i.1`、`a(i)=i.2.val`，并令
`V=(m−1)d+m(K−1)`（`K>0`）。则：

* `|ι|=mK`，且 `(j_i,a_i)` 两两不同；
* 所有 `w_i=jd+m a_i≤V`，所有列基线 `kd≤V`；
* `P=f·t+V` 时，碰撞指数不等式在 `g≥1` 下等价于

`V−g+1+f(g−1) < (mK−f)(t−g+1)`。

当 `K≈f/m+O(d+g)` 时，`mK−f=O(m(d+g))`，因此可通过增大固定余量
满足该式，而不把 `V` 抬高到 `f` 的量级以上。
本块只做族与算术化简，不替后续 `p^r` 选择宣称整塔一致界。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 矩形族的统一权重上界。 -/
def kummerRectV (m d K : ℕ) : ℕ := (m - 1) * d + m * (K - 1)

/-- 矩形族中每个单项式的权重不超过 `V`。 -/
theorem kummerWeight_rect_le {m d K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (i : Fin m × Fin K) :
    kummerWeight (F := F) d m i.1.val (X ^ i.2.val) ≤ kummerRectV m d K := by
  unfold kummerWeight kummerRectV
  simp only [Polynomial.natDegree_X_pow]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right d (Nat.le_pred_of_lt i.1.isLt))
    (Nat.mul_le_mul_left m (Nat.le_pred_of_lt i.2.isLt))

/-- 矩形族覆盖所有列基线。 -/
theorem kummerBase_rect_le {m d K : ℕ} (hK : 0 < K) (k : Fin m) :
    k.val * d ≤ kummerRectV m d K := by
  unfold kummerRectV
  have hm1 : k.val ≤ m - 1 := Nat.le_pred_of_lt k.isLt
  exact (Nat.mul_le_mul_right d hm1).trans (Nat.le_add_right _ _)

/-- 矩形族的参数对单射。 -/
theorem kummerRect_injOn (m K : ℕ) :
    Set.InjOn (fun i : Fin m × Fin K => (i.1.val, i.2.val))
      (↑(Finset.univ : Finset (Fin m × Fin K))) := by
  intro i _ j _ h
  apply Prod.ext
  · apply Fin.ext
    exact congrArg Prod.fst h
  · apply Fin.ext
    exact congrArg Prod.snd h

/-- 矩形族基数。 -/
theorem card_kummerRect (m K : ℕ) :
    Fintype.card (Fin m × Fin K) = m * K := by
  simp [Fintype.card_prod]

/-- 碰撞指数的等价化简（`g≥1`、`t≥g−1`、`P=f*t+V`）。 -/
theorem kummerCollision_exp_of_bounds {m d t f V P g K : ℕ}
    (hg : 1 ≤ g) (ht : g ≤ t) (hVg : g ≤ V)
    (hP : P = f * t + V) (hfK : f ≤ m * K)
    (h : V - g + 1 + f * (g - 1) < (m * K - f) * (t - g + 1)) :
    P - g + 1 < m * K * (t - g + 1) := by
  have hg1 : 1 ≤ g := hg
  have hB : t = (t - g + 1) + (g - 1) := by
    have hgt : g - 1 ≤ t := (Nat.sub_le _ _).trans ht
    omega
  have hft : f * t = f * (t - g + 1) + f * (g - 1) := by
    conv_lhs => rw [hB]
    rw [Nat.mul_add]
  have hmul : m * K * (t - g + 1)
      = f * (t - g + 1) + (m * K - f) * (t - g + 1) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hfK]
  have hPg : g - 1 ≤ P := by
    rw [hP]
    exact (show g - 1 ≤ g by omega).trans (hVg.trans (Nat.le_add_left _ _))
  have hVsub : V = (V - g + 1) + (g - 1) := by
    have := hVg
    omega
  have hPsub : P - g + 1 = P - (g - 1) := by omega
  have hVsub' : V - g + 1 = V - (g - 1) := by omega
  have hTsub : t - g + 1 = t - (g - 1) := by omega
  rw [hPsub]
  rw [hP, hft, hmul]
  have hVsplit : V = (V - g + 1) + (g - 1) := hVsub
  rw [hVsplit]
  omega

/-- **矩形族的 Bombieri 点数出口**。 -/
theorem exists_collision_rect_and_card_le
    {m d t f q' V P g K Ag e q p E j : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (htdim : (m - 1) * d ≤ t)
    (hg : 2 * g = (m - 1) * (d - 1)) (hAg : 2 * Ag = m * (m - 1))
    (hf : f = m * q' + 1) {D : F[X]} (hDle : D.natDegree ≤ d)
    (hK : 0 < K) (hVeq : V = kummerRectV m d K) (hP : P = f * t + V)
    (hPdim : (m - 1) * d ≤ P)
    (hexp : P - g + 1 < m * K * (t - g + 1))
    (he : e = m * q + 1) (ht_e : t < e)
    (hE : e = p ^ E) (hj : f = p ^ j)
    (hcard : Fintype.card F = p ^ (E + j))
    (hD0 : D ≠ 0) (hD : D.natDegree = d)
    [Fact p.Prime] [CharP F p]
    {R : Finset F} (hRcard : R.card = m) (hRroot : ∀ ζ ∈ R, ζ ^ m = 1) :
    (kummerAffineCurvePoints m D).card ≤ t + e * V + d := by
  have hV : ∀ i : Fin m × Fin K,
      kummerWeight (F := F) d m i.1.val (X ^ i.2.val) ≤ V := by
    intro i
    rw [hVeq]
    exact kummerWeight_rect_le hm hK i
  have hbase : ∀ k : Fin m, k.val * d ≤ V := by
    intro k
    rw [hVeq]
    exact kummerBase_rect_le hK k
  exact exists_collision_and_card_le (ι := Fin m × Fin K)
    (m := m) (d := d) (t := t) (f := f)
    (q' := q') (V := V) (P := P) (g := g) (A := Ag) (e := e) (q := q)
    (p := p) (E := E) (j := j) hm hd1 hco htdim hg hAg hf hDle
    (fun i => i.1) (fun i => i.2.val) hV hbase hP hPdim
    (by rw [card_kummerRect]; exact hexp) he ht_e hE hj hcard
    hD0 hD (kummerRect_injOn m K) hRcard hRroot

end Kummer
end FormalDerivativeRiemann
