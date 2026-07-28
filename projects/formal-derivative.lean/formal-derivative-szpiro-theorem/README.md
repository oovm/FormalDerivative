# formal-derivative-szpiro-theorem

Szpiro 猜想研究包。所有与费马大定理有关的研究保留在 `formal-derivative-fermat-theorem`，两包互不混装。

## 目标

- 首个里程碑：把 Mordell 曲线 `A^3 - B^2 = D` 的六倍界接到核心包的 Mason 主定理（函数域 abc）上，得到函数域版 Szpiro 型界；
- 整数侧主线：构造成本由导体 `N` 控制的配平权重，使权重 abc 不等式 `c <= R(M_w(a)+M_w(b))` 特化为 Szpiro 型不等式。

## 红线

- 权重上界不得预设判别式已受导体控制，避免循环论证；
- 公理输出仅允许 `propext` / `Classical.choice` / `Quot.sound`，由 `Checks/Axioms.lean` 审计。

## 现状

- `Checks/FunctionField.lean`：核心包函数域 Mason 链的公理审计，本包的底座；
- Szpiro 专题主定理：待在本包内展开。

## 构建

```
lake build
```
