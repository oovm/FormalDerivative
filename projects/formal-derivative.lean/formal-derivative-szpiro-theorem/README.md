# formal-derivative-szpiro-theorem

Szpiro 猜想研究包，`formal-derivative-fermat-theorem` 的**上级理论包**。

## 与 fermat 包的上下级关系

- 数学上是包含关系：Szpiro 六倍界 ⟹ 有效 abc ⟹ 费马大定理（函数域部分），
  a 推出 b 则 a 是 b 的上级结论——Szpiro 理论包含并推出费马理论；
- 架构上依赖方向是下级引入上级：本包（上级）只依赖核心包，
  `formal-derivative-fermat-theorem`（下级）可以 `require formalDerivativeSzpiro`
  引入本包结论推出费马特例并衍生自己的结论；
- 边界规则：本包永远不得 import `FormalDerivativeFermat.*`（b 不属于 a，
  上级不依赖下级）；费马大定理的研究内容留在下级包，本包只放
  Szpiro/有效 abc 主线；两包共享的除子基础设施统一在核心包
  `FormalDerivative.Algebra.FunctionFieldPole`。

## 目标

- 首个里程碑：把 Mordell 曲线 `A^3 - B^2 = D` 的六倍界接到核心包的 Mason 主定理（函数域 abc）上，得到函数域版 Szpiro 型界；
- 整数侧主线：构造成本由导体 `N` 控制的配平权重，使权重 abc 不等式 `c <= R(M_w(a)+M_w(b))` 特化为 Szpiro 型不等式。

## 红线

- 权重上界不得预设判别式已受导体控制，避免循环论证；
- 公理输出仅允许 `propext` / `Classical.choice` / `Quot.sound`，由 `Checks/Axioms.lean` 审计。

## 现状

- `Checks/FunctionField.lean`：核心包函数域 Mason 链的公理审计，本包的底座；
- `Bootstrap.lean`：六倍界 bootstrap 引擎（纯次数算术，`1/3 + 1/2 = 5/6 < 1` 的系数余量）；
- `MordellSixFold.lean`：**Mordell 方程六倍界（多项式模型，特征零）**——互素 `A, B ∈ F[X]`，
  `D = A³ − B² ≠ 0` 不全常数时 `deg D ≤ 6 · deg rad(D) − 6`，由 `polynomial_mason_charZero`
  实例化到三元组 `(A³, −B², D)` 后喂入引擎；公理输出仅三标准公理；
- `GeneralField.lean`：**一般函数域 Szpiro 骨干**——`mason_classical_unconditional` 实例化到
  Mordell 三元组 `(u³, −v², w)`（任意亏格两图框架），逐点最小阶、极点界
  `poleDeg w ≤ −minOrd` 与支撑分解 `spreadSup ≤ rU + rV + rW`，合成
  `szpiro_backbone : poleDeg w ≤ rU + rV + rW + 2g_a − 2`；
- `Multiplicity.lean`：**导数约束高重数**（蓝图第 3 条记录）——`divRadical(A³−B²)`
  整除 Wronskian `W(A³, −B²)`，`deg D = deg rad D + deg divRad D`，
  故 `deg D ≤ deg rad D + 3 deg A + 2 deg B`：高重数位只由导数看见，不在根基支撑里；
- `MordellReduction.lean`：mathlib Weierstrass 对接（蓝图第 2 条第一步）——
  `y² = x³ − 3Ax + 2B` 的 `Δ = 12³·(A³−B²)`、`c₄ = 12²·A`、
  `p ≥ 5` 时纤维椭圆 ⟺ `p ∤ A³−B²`、坏位处本原输入下 `c₄ ≠ 0`；
- 一般函数域（任意亏格）的尖锐六倍界需要导体线丛桥接：两图除子口径下零点与极点各计一次，
  系数和 `2/3 + 1 = 5/3 > 1`，朴素 bootstrap 失效，这是本包的核心研究缺口。

## 构建

```
lake build
```
