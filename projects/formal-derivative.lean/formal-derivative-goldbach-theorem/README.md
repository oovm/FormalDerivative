# formal-derivative-goldbach-theorem

奇偶屏障统一实验包，单向依赖核心包 `formalDerivative`。

以每个素数权重都为 `1` 的广义对数 `Ω` 给配对分级：`Ω n = 1` 当且仅当 `n` 是素数，
于是直方图在 `(1, …, 1)` 处的系数精确等于素数目标计数。固定和、固定差与多坐标
实例共用这一套有限样本接口，各自保留自己的量词。

| 模块 | 内容 |
|------|------|
| `FormalDerivativeParity.Grading.Omega` | `Ω` 的乘法加性、素数辨认与 Euler 导子 |
| `FormalDerivativeParity.Families.Finite` | 有限样本、权重、目标质量与素数质量 |
| `FormalDerivativeParity.Grading.Profile` | 次数直方图、`(1, …, 1)` 系数与 Liouville 投影 |
| `FormalDerivativeParity.Sieve.LocalData` | 有限素数集上的局部整除观测 |
| `FormalDerivativeParity.Sieve.Indistinguishable` | `(47, 49)` / `(59, 61)` 与符号投影反例 |
| `FormalDerivativeParity.Estimates.PrimeAlmostPrime` | `A + B`、`A - B` 的有限恒等式与条件性传递 |
| `FormalDerivativeParity.Problems.Goldbach` | 固定和、逐 `N` 目标质量正性 |
| `FormalDerivativeParity.Problems.TwinPrimes` | 固定差、目标质量增长与无界性等价 |
| `FormalDerivativeParity.Problems.AdmissibleTuples` | `{0, 2, 4}` 局部障碍与 `{0, 2, 6}` 可容许 |

## 构建

```powershell
lake build
```

`FormalDerivativeParity/Checks/` 提供小窗口计算与公理审计入口。

## 范围

本包只记录有限恒等式、有限计算、观测反例与条件性传递。它不证明强哥德巴赫猜想、
孪生素数猜想或一般筛法不可能性；有限碰撞也不冒充经典渐近筛法的奇偶屏障定理。

## 许可

CC0 1.0 Universal，见仓库根 `License.md`。
