# formal-derivative

通用形式导数核心包。

以广义对数形式映射 `ℓ` 为主体，提供：

| 模块 | 内容 |
|------|------|
| `FormalDerivative.Foundation.LogMap` | 对数形式映射的定义与基本性质 |
| `FormalDerivative.Foundation.PrimeMonoid` | 正整数定义域与素数索引 |
| `FormalDerivative.Foundation.UniversalLog` | 整数有限支撑的万有值域 |
| `FormalDerivative.Foundation.F1` | 一元域乘法对象、待定加法规格与加法完成 |
| `FormalDerivative.Instances.Valuation` | 素数赋值 `v_p` |
| `FormalDerivative.Instances.PrimeCount` | 素因子计数 `Ω` |
| `FormalDerivative.Instances.RealLog` | 正实数上的实对数 |
| `FormalDerivative.Instances.ArithmeticDerivative` | `D n = n * w n` 特化 |
| `FormalDerivative.Algebra.*` | 幺半群代数上的权导子、Euler 导子、迭代与高阶结构 |
| `FormalDerivative.Relations.*` | 加法补充、稳定理想与商导子 |
| `FormalDerivative.ArithmeticFunction.*` | 卷积导子、形式对数导数、Mangoldt |

模块按层次组织：`Foundation` 与 `Instances` 建立定义，`Algebra`、`Relations`、
`ArithmeticFunction` 在其上构造。实对数等较重模块不进入默认门面 `FormalDerivative.lean`，
需要时显式导入。

## 构建

```powershell
lake build
```

`FormalDerivative/Checks/` 提供导入完整性与公理审计入口。

## 许可

CC0 1.0 Universal，见仓库根 `License.md`。
