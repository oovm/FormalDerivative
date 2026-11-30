# formal-derivative-elementary

基础问题证明包。

以可检查的命题验证核心包的表达能力，覆盖：

| 模块 | 内容 |
|------|------|
| `FormalDerivativeElementary.Factorization` | 唯一分解与素数权重延拓的桥接 |
| `FormalDerivativeElementary.FactorialValuation` | Legendre 阶乘赋值公式与十进制尾零 |
| `FormalDerivativeElementary.PowerObstruction` | `k` 次幂的赋值刻画与幂障碍 |
| `FormalDerivativeElementary.IntegerDerivationZero` | 整数上满足 Leibniz 律的加法映射 |
| `FormalDerivativeElementary.CompatibilityCounterexample` | 数值配平与关系稳定性的反例 |
| `FormalDerivativeElementary.EulerMultiplicity` | Euler 导子迭代与重数 |

## 依赖

通过 Lake 本地路径依赖 `../formal-derivative`，与核心包锁定同一 Lean 与 mathlib 版本。

## 构建

```powershell
lake build
```

## 许可

CC0 1.0 Universal，见仓库根 `License.md`。
