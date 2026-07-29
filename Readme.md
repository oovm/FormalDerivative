# FormalDerivative

形式导数（formal derivative）理论的 Lean 4 形式化。

以满足 $ℓ(a * b) = ℓ(a) + ℓ(b)$ 关系的广义对数形式映射 $ℓ : M → A$ 为主体，定义 F₁ 形式导数。

把整数乘法导数、素数赋值、幺半群代数上的 Euler 导子与多项式偏导作为它的实例或对照，
使这些构造在同一套定义下可以互相检视，而不是各自平行定义。

## 内容

```text
projects/
  formal-derivative.lean/
    formal-derivative/              # 通用核心包
    formal-derivative-elementary/   # 基础问题证明包，单向依赖核心
    formal-derivative-fermat-theorem/ # 费马型方程实验包，单向依赖核心
    formal-derivative-szpiro-theorem/ # Szpiro 猜想实验包，单向依赖核心
```

实验包 `formal-derivative-fermat-theorem` 在 F₁ 基座（三变量自由交换幺半群代数）上
用项目自己的加权形式导数分析费马关系：等权重时关系理想对任意参数稳定、商导子存在，
但导后只是原关系的倍数。它不构成整数费马大定理的证明，也不重复 mathlib 的 Mason–Stothers。

实验包 `formal-derivative-szpiro-theorem` 是 `formal-derivative-fermat-theorem` 的上级包：
数学上 Szpiro 六倍界包含有效 abc 并推出费马大定理，架构上 szpiro 依赖并复用 fermat 的
除子基础设施与高度界链；所有与费马大定理有关的研究内容留在 fermat 包，fermat 不依赖 szpiro。

核心包分层：

| 目录                  | 内容                                       |
|-----------------------|--------------------------------------------|
| `Foundation/`         | 乘法幺半群模型、广义对数形式映射、万有值域 |
| `Instances/`          | 素数赋值、素因子计数、实对数、乘法导数特化 |
| `Algebra/`            | 幺半群代数上的权导子、迭代与高阶结构       |
| `Relations/`          | 加法补充、稳定理想与商导子                 |
| `ArithmeticFunction/` | 算术函数卷积、形式对数导数、Mangoldt       |

## 构建

需要 [elan](https://github.com/leanprover/elan)。各包锁定同一 Lean 与 mathlib 版本，逐个构建：

```powershell
cd projects/formal-derivative.lean/formal-derivative
lake build
```

首次构建会下载 mathlib 依赖与编译缓存。

## 许可

[CC0 1.0 Universal](./License.md)：本工程的全部内容在适用法律允许的最大范围内放弃著作权，向全人类共享。
