# formal-derivative-elementary

形式导数的基础定理、一般推论、算例与反例。使用 `import FormalDerivativeElementary` 引入全部结果，也可以只导入所需模块。跨包迁入的定理保留原有的 Lean 声明名。

以可检查的命题验证核心包的表达能力，覆盖：

| 模块 | 内容 |
|------|------|
| `FormalDerivativeElementary.Factorization` | 唯一分解与素数权重延拓的桥接 |
| `FormalDerivativeElementary.FactorialValuation` | Legendre 阶乘赋值公式与十进制尾零 |
| `FormalDerivativeElementary.PowerObstruction` | `k` 次幂的赋值刻画与幂障碍 |
| `FormalDerivativeElementary.IntegerDerivationZero` | 整数上满足 Leibniz 律的加法映射 |
| `FormalDerivativeElementary.CompatibilityCounterexample` | 数值配平与关系稳定性的反例 |
| `FormalDerivativeElementary.EulerMultiplicity` | Euler 导子迭代与重数 |
| `FormalDerivativeElementary.ArithmeticFunction.LogDerivative`、`LogDerivativeSupport` | 从卷积导子得到 ζ 的对数导数，并刻画素数幂支撑 |
| `FormalDerivativeElementary.ArithmeticFunction.Selberg`、`TruncatedSum` | 双权重的 Selberg 恒等式与有限求和 |
| `FormalDerivativeElementary.Relations.FreeLogExample` | 关系 `xy = 1` 上的商导子、Laurent 实现和非零性 |
| `FormalDerivativeElementary.FunctionField.RiemannInequalityUnconditional` | 有理函数域有限扩张上的 Riemann–Roch 空间、次数、余维及相应的 Riemann 不等式 |

## 依赖

通过 Lake 本地路径依赖 `../formal-derivative`，与核心包锁定同一 Lean 与 mathlib 版本。

## 构建

```powershell
lake build
```

## 许可

CC0 1.0 Universal，见仓库根 `License.md`。
