# formal-derivative-szpiro-theorem

Szpiro 猜想研究包，`formal-derivative-fermat-theorem` 的**上级包**。

## 与 fermat 包的上下级关系

- 数学上是包含关系：Szpiro 六倍界 ⟹ 有效 abc ⟹ 费马大定理（函数域部分），
  费马理论是 Szpiro 理论的特例推论；
- 架构上是上下级依赖：本包 `require formalDerivativeFermat`，直接复用下级包的
  除子基础设施（`poleDegree`、`trueDivisorFinsupp_*`、高度界链）与本包自己的
  六倍界引擎；
- 边界规则：本包可以 import `FormalDerivativeFermat.*`，fermat 包永远不得
  import 本包；所有与费马大定理有关的研究内容留在下级包，本包只放
  Szpiro/abc 主线。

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
- 一般函数域（任意亏格）的尖锐六倍界需要导体线丛桥接：两图除子口径下零点与极点各计一次，
  系数和 `2/3 + 1 = 5/3 > 1`，朴素 bootstrap 失效，这是本包的核心研究缺口。

## 构建

```
lake build
```
