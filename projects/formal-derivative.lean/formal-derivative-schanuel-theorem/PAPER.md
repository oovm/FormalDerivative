# 单导子 Ax–Schanuel 定理的 Lean 4 形式化证明

**摘要.** 本文给出特征零、单导子 Ax–Schanuel 定理的一个无条件 Lean 4 形式化证明。设 $K$ 是特征零微分域，导子为 $D$，常数域 $C=\ker D$。若 $x_1,\dots,x_n\in K$ 模 $C$ 在 $\mathbb Q$ 上线性独立，$y_1,\dots,y_n\in K^\times$ 满足 $Dy_i=y_iDx_i$，则

$$
\operatorname{trdeg}_C C(x_1,\dots,x_n,y_1,\dots,y_n)\ge n+1 .
$$

证明不使用 `sorry`，也不引入超出 Lean/Mathlib 标准公理的新公理。主线是：对数导数把加法独立翻译成乘法独立；Kähler 微分形式给出 $n$ 个独立方向；非零 $dx_j$ 补出第 $n+1$ 维；最后用超越基与导子证明 Kähler 秩不超过超越次数。经典复指数 Schanuel 猜想仍是开放问题，本文只保留其陈述，不对它作证明。

## 1. 结果

单导子 Ax–Schanuel 定理可以看成 Schanuel 猜想的微分域版本。经典 Schanuel 猜想断言：若 $z_1,\dots,z_n\in\mathbb C$ 在 $\mathbb Q$ 上线性独立，则

$$
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z_1,\dots,z_n,e^{z_1},\dots,e^{z_n})\ge n .
$$

把复指数换成满足 $Dy_i=y_iDx_i$ 的微分方程，把 $\mathbb Q$ 换成常数域 $C=\ker D$，就得到本文的命题。多出的 $1$ 维来自非零导数 $Dx_j$。

**主定理.** 设 $K$ 是特征零微分域，$D$ 是其导子，$C=\ker D$。对 $n\ge1$、$x_i\in K$、$y_i\in K^\times$，若

$$
Dy_i=y_iDx_i\quad(1\le i\le n),
\qquad
\forall q\in\mathbb Q^n:\ \sum_i q_ix_i\in C\Rightarrow q=0,
$$

则

$$
\operatorname{trdeg}_C C(x_1,\dots,x_n,y_1,\dots,y_n)\ge n+1 .
$$

三个细节被固定下来：结论取坐标生成域，而不是整个 $K$；前提是“模常数有理独立”，比普通 $\mathbb Q$-线性独立更强；$n\ge1$ 与 $+1$ 都保留。

## 2. 证明路线

```mermaid
flowchart LR
  A["x 模 C 线性独立"] --> B["对数导数配对"]
  B --> C["y 乘法独立"]
  C --> D["n 个 Kähler 形式 ωᵢ 独立"]
  D --> E["加入 dxⱼ，得到 n+1 个独立形式"]
  E --> F["rank_E Ω ≥ n+1"]
  F --> G["rank_E Ω ≤ trdeg_C E"]
  G --> H["trdeg_C E ≥ n+1"]
```

证明可以分成四步。前两步回答“独立性从哪来”，后两步回答“维数下界如何变成超越次数下界”。

## 3. 形式 $F_1$ 配对：从加法到乘法

对单位 $u\in K^\times$，定义对数导数

$$
\ell_D(u)=\frac{Du}{u}.
$$

若存在 $x\in K$ 使 $Dx=\ell_D(u)$，称 $u$ 可实现。记可实现单位群为

$$
H=\{u\in K^\times\mid \exists x\in K,\ Dx=\ell_D(u)\}\le K^\times .
$$

若 $x,x'$ 都实现 $u$，则 $D(x-x')=0$，故 $x-x'\in C$。因此 $x$ 在 $K/C$ 中的类只依赖 $u$。又因为

$$
\ell_D(uv)=\ell_D(u)+\ell_D(v),
$$

若 $u,v$ 分别由 $x,z$ 实现，则 $uv$ 由 $x+z$ 实现。于是得到群同态

$$
\lambda:H\longrightarrow K/C,\qquad \lambda(u)=[x],
$$

其核恰为常数单位 $C^\times$。因此

$$
H/C^\times\ \hookrightarrow\ K/C .
$$

```mermaid
flowchart LR
  H["可实现单位 H"] -->|"ℓ_D(u)=Du/u"| KC["K/C"]
  CU["常数单位 C×"] -->|"核"| H
  H -->|"商掉核"| Q["H/C×"]
  Q -->|"单射"| KC
```

这就是本文所说的“形式 $F_1$ 乘法配对”：环境域的加法与导子 $D$ 是题目给定的数据；乘法单位承载配对，加法类读取结果。证明不假设每个单位都可实现，也不假设从裸乘法群能恢复整个域的加法。

对给定的 $y_i$ 与 $x_i$，配对关系给出：对每个 $m\in\mathbb Z^n$，

$$
\prod_i y_i^{m_i}\in C^\times
\quad\Longleftrightarrow\quad
\sum_i m_i x_i\in C .
$$

由题设，右边迫使 $m=0$。于是 $y_1,\dots,y_n$ 模 $C^\times$ 乘法独立。这是后续赋值论证的输入。

## 4. 微分形式的独立性

令 $E=C(x_1,\dots,x_n,y_1,\dots,y_n)$。在 Kähler 微分模 $\Omega_{E/C}$ 中考虑

$$
\omega_i=\frac{dy_i}{y_i}-dx_i .
$$

这里 $d$ 是通用微分，$D$ 是题目给定的导子。方程 $Dy_i=y_iDx_i$ 只说明 $\omega_i$ 在 $D$ 上取值为零，并不说明 $\omega_i=0$。核心命题是：$\omega_1,\dots,\omega_n$ 在 $E$ 上线性无关。

证明分两层。

**常系数关系.** 对每个非零整数向量 $a$，用范数与零点阶数构造检测行 $r$，使 $a\cdot r\ne0$，同时消去每条常系数微分关系。因此常系数关系只能为零。

**一般系数关系.** 若 $\sum_i g_i\omega_i=0$，对关系求导仍得到同类的消去关系（Cartan 闭合）：

$$
\sum_i g_i\omega_i=0
\ \Longrightarrow\
\sum_i D(g_i)\omega_i=0 .
$$

对非零系数的支撑大小作最小支撑下降：把最小支撑关系归一化，使某个系数为 $1$；其导数关系的支撑严格更小，与最小性矛盾。于是 $\omega_1,\dots,\omega_n$ 在 $E$ 上线性无关。

## 5. 多出的一维

由 $n\ge1$ 和模常数独立性，可取 $j$ 使 $Dx_j\ne0$。限制导子 $D|_E:E\to K$ 是 $C$-导子。在它上面取值时，所有 $\omega_i$ 都给零，而 $dx_j$ 给出 $Dx_j\ne0$。因此 $dx_j$ 不在 $\omega_1,\dots,\omega_n$ 的张成空间中，联合族

$$
\omega_1,\dots,\omega_n,\ dx_j
$$

在 $E$ 上线性无关。这一步不需要假设 $D(E)\subseteq E$；$K$-值限制导子已经足够。

## 6. 从 Kähler 秩到超越次数

取 $E/C$ 的任一超越基 $B$。证明 $\Omega_{E/C}$ 被 $\{db\mid b\in B\}$ 张成。

```mermaid
flowchart TD
  B["超越基 B"] --> S{"dB 张成 Ω ?"}
  S -->|"否"| P["非零线性泛函 φ 杀死所有 db"]
  P --> D["非零 C-导子 δ 杀死 B"]
  D --> L["δ 杀死 C(B)"]
  L --> A["E/C(B) 可分代数"]
  A --> Z["δ = 0，矛盾"]
  Z --> S
  S -->|"是"| R["rank_E Ω ≤ #B = trdeg_C E"]
```

若 $\{db\}$ 不张成 $\Omega_{E/C}$，存在非零线性泛函 $\varphi$ 杀死所有 $db$。通过

$$
(\Omega_{E/C})^\vee\cong \operatorname{Der}_C(E,E)
$$

得到非零 $C$-导子 $\delta$，它杀死 $B$，从而杀死生成子域 $C(B)$。而 $E/C(B)$ 是代数扩张；特征零使其可分。对任意 $z\in E$，取极小多项式 $p$。由链式法则

$$
0=\delta(p(z))=p'(z)\,\delta(z),
$$

且 $p'(z)\ne0$，故 $\delta(z)=0$。这与 $\delta\ne0$ 矛盾。因此

$$
\operatorname{rank}_E\Omega_{E/C}\le \#B=\operatorname{trdeg}_C E .
$$

这一步只证不等式，不证等式，因此不需要 Mathlib 中缺失的 `finrank Ω = trdeg` 接口，也不需要 `Module.Finite Ω`。

把第 5 节与本节接起来：

$$
n+1\le \operatorname{rank}_E\Omega_{E/C}\le \operatorname{trdeg}_C E .
$$

主定理得证。

## 7. 验证

项目固定使用 Lean `v4.36.0` 与 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在项目目录执行

```text
lake build
```

构建完成，共 5590 个 job。主定理的公理审计输出仅包含

```text
propext, Classical.choice, Quot.sound
```

没有 `sorryAx`，也没有额外的数学公理。

## 8. 与经典 Schanuel 猜想的界线

本文证明的是单导子 Ax–Schanuel 定理，不是复指数 Schanuel 猜想。

- Ax–Schanuel 是微分域命题；复指数情形需要额外的解析输入，不能由本文的代数定理直接推出。
- 本文的常数域是 $\ker D$，可以是任意特征零微分域的常数域，不限于 $\mathbb Q$ 或 $\mathbb C$。
- 经典 Schanuel 猜想在代码中以 `SchanuelConjecture` 的形式保留，与 Formal Conjectures 的公开陈述对齐；它没有被证明，也没有被当作已证使用。

合适的外部表述是：

> 在形式 $F_1$ 的乘法配对框架下，完成了经典单导子 Ax–Schanuel 定理的 Lean 形式化证明。证明以对数导数传递加法与乘法关系，以赋值和留数证明微分独立性，并由导子给出超越次数下界。

## 附录 A：形式陈述

Lean 中的顶层命题（宇宙参数从略）：

```lean
def AxSchanuelSingle : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (D : K → K) (hD : IsDerivation D)
    (n : ℕ) (hn : 1 ≤ n) (x : Fin n → K) (y : Fin n → Kˣ),
    (∀ i, D (y i : K) = (y i : K) * D (x i)) →
    (∀ q : Fin n → ℚ, (∑ i, q i • x i) ∈ constantSubfield D hD → q = 0) →
    (n + 1 : Cardinal) ≤ Algebra.trdeg ↥(constantSubfield D hD)
      ↥(IntermediateField.adjoin ↥(constantSubfield D hD)
        (Set.range x ∪ Set.range fun i => (y i : K)))
```

主定理：

```lean
theorem axSchanuelSingle : AxSchanuelSingle.{u}
```

## 附录 B：主要声明

| 内容 | 声明 | 文件 |
|------|------|------|
| 冻结的顶层命题 | `AxSchanuelSingle` | [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) |
| 经典 Schanuel 陈述（未证明） | `SchanuelConjecture` | [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) |
| 乘法独立 | `multiplicative_independent_of_modConstant` | [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) |
| 配对关系定理 | `relation_iff_of_units` | [Pairing.lean](FormalDerivativeSchanuel/Pairing.lean) |
| 检测行 | `exists_row_detecting_and_annihilating` | [AxRowRelation.lean](FormalDerivativeSchanuel/AxRowRelation.lean) |
| Cartan 闭合与最小支撑下降 | `sum_deriv_smul_eq_zero`、`linearIndependent_of_cartan` | [AxLogIndependence.lean](FormalDerivativeSchanuel/AxLogIndependence.lean) |
| 配对形式的 $E$-线性无关 | `coordPairingForm_linearIndependent` | [AxLogIndependence.lean](FormalDerivativeSchanuel/AxLogIndependence.lean) |
| 联合线性无关 | `coordPairingForm_option_linearIndependent` | [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) |
| Kähler 秩上界 | `rank_kaehler_le_mk_of_isTranscendenceBasis` | [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) |
| 超越次数下界 | `trdeg_coordField_ge_card_add_one` | [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) |
| 主定理 | `axSchanuelSingle` | [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) |

## 参考文献

1. James Ax, *On Schanuel's conjectures*, Annals of Mathematics 93 (1971), 252–268.
2. The Mathlib Community, *Mathlib4*, <https://github.com/leanprover-community/mathlib4>.
3. Google DeepMind, *Formal Conjectures: Schanuel's Conjecture*, <https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/Wikipedia/Schanuel.lean>.
4. Leonardo de Moura and Sebastian Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 28 (2021).
