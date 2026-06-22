import FormalDerivativeRiemann.KummerDeltaBoundGen

set_option maxHeartbeats 4000000
set_option autoImplicit false

/-!
# 一般 Kummer 单项式权重的分离与严格递增（逻辑块 S76）

`w(j,a)=j·d+m·a`。若 `gcd(m,d)=1`、`j,k<m`，且
`w(j,a)=w(k,b)`，模 `m` 得 `jd≡kd`，由互素消去得 `j=k`，进而 `a=b`。
因此不同 `(j,a)` 的权重不同；按权重排序时天然严格递增。

这使得辅助函数 `W≠0` 的最高项可以直接在“非零系数”的有限集合中选取，
不需要构造 `Nat.nth` 权重枚举。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial

variable {F : Type*} [Field F]

/-- 权重等式推出列指标相同。 -/
theorem fin_eq_of_kummerWeight_X_pow_eq {m d a b : ℕ}
    (hm : 0 < m) (hco : Nat.Coprime m d) {j k : Fin m}
    (h : kummerWeight (F := F) d m j.val (X ^ a)
      = kummerWeight (F := F) d m k.val (X ^ b)) : j = k := by
  have h' : j.val * d + m * a = k.val * d + m * b := by
    simpa [kummerWeight] using h
  have hja : (j.val * d + m * a) % m = (j.val * d) % m := by
    rw [Nat.add_comm]
    exact Nat.mul_add_mod m a (j.val * d)
  have hkb : (k.val * d + m * b) % m = (k.val * d) % m := by
    rw [Nat.add_comm]
    exact Nat.mul_add_mod m b (k.val * d)
  have hmod : (j.val * d) % m = (k.val * d) % m := by
    rw [← hja, ← hkb, h']
  have hcong : Nat.ModEq m (j.val * d) (k.val * d) := hmod
  have hjkmod : Nat.ModEq m j.val k.val :=
    Nat.ModEq.cancel_right_of_coprime hco hcong
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt k.isLt] using hjkmod

/-- 权重等式同时推出指数相同。 -/
theorem a_eq_of_kummerWeight_X_pow_eq {m d a b : ℕ}
    (hm : 0 < m) (hco : Nat.Coprime m d) {j k : Fin m}
    (h : kummerWeight (F := F) d m j.val (X ^ a)
      = kummerWeight (F := F) d m k.val (X ^ b)) : a = b := by
  have hjk : j = k := fin_eq_of_kummerWeight_X_pow_eq hm hco h
  subst k
  have h' : j.val * d + m * a = j.val * d + m * b := by
    simpa [kummerWeight] using h
  exact Nat.mul_left_cancel hm (Nat.add_left_cancel h')

/-- 不同单项式的权重不同。 -/
theorem kummerWeight_X_pow_ne_of_pair_ne {m d a b : ℕ}
    (hm : 0 < m) (hco : Nat.Coprime m d) {j k : Fin m}
    (hpair : (j, a) ≠ (k, b)) :
    kummerWeight (F := F) d m j.val (X ^ a)
      ≠ kummerWeight (F := F) d m k.val (X ^ b) := by
  intro h
  apply hpair
  exact Prod.ext (fin_eq_of_kummerWeight_X_pow_eq hm hco h)
    (a_eq_of_kummerWeight_X_pow_eq hm hco h)

end Kummer
end FormalDerivativeRiemann
