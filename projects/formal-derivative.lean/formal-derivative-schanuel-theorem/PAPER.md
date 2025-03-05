# 单导子 Ax–Schanuel 定理的 Lean 4 形式化证明

**摘要.** 本文报告 Ax–Schanuel 定理在特征零、单导子情形下的一个无条件 Lean 4 形式化证明。设 \(K\) 是特征零微分域，导子为 \(D\)，常数域 \(C=\ker D\)。对 \(n\ge 1\)、\(x_1,\dots,x_n\in K\)、\(y_1,\dots,y_n\in K^\times\)，若
\[
D y_i=y_iD x_i\quad(1\le i\le n),
\]
且 \(x_1,\dots,x_n\) 模 \(C\) 在 \(\mathbb Q\) 上线性独立，则
\[
\operatorname{trdeg}_C C(x_1,\dots,x_n,y_1,\dots,y_n)\ge n+1.
\]
证明不使用 `sorry`，也不引入超出 Lean/Mathlib 标准公理的新公理。形式化主线是：先用对数导数把模常数的加法独立转成单位群的乘法独立，再用 Kähler 微分形式、赋值与留数证明 \(n\) 个配对形式的线性无关，补上非零 \(dx_j\) 给出第 \(n+1\) 维，最后由超越基与导子得到 Kähler 秩不超过超越次数。经典复指数 Schanuel 猜想仍是开放问题；本文只在代码中保留其陈述，不对它作证明。

## 1. 引言

Schanuel 猜想断言：若 \(z_1,\dots,z_n\in\mathbb C\) 在 \(\mathbb Q\) 上线性独立，则
\[
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z_1,\dots,z_n,e^{z_1},\dots,e^{z_n})\ge n.
\]
Ax 在 1971 年证明的 Ax–Schanuel 定理是其在微分域上的对应物：指数映射被替换为满足 \(Dy_i=y_iDx_i\) 的微分方程，\(\mathbb Q\) 被常数域 \(C=\ker D\) 替换，结论多出 \(1\) 维。单导子情形是这一族定理最基础的形式，也是函数域 Schanuel 型命题的核心。

本文的形式化目标不是复指数情形，而是下述单导子命题。它在 [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) 中被固定为 Lean 命题，在 [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) 中被无条件证明。

主要贡献有两点。

1. **完整的形式陈述与无条件证明。** 命题对任意特征零微分域、任意有限 \(n\ge1\) 成立；常数域就是 \(\ker D\)；结论落在坐标生成域而不是整个 \(K\)。乘法独立、微分形式独立与秩界都从标准前提推出，没有额外假设。
2. **可复用的中间结果。** 其中两条具有独立价值：其一是“对数导数配对”把加法关系与乘法关系互相翻译；其二是“Kähler 秩不超过超越次数”的导子证明，它绕开了 Mathlib 中缺失的 `finrank Ω = trdeg` 接口。

## 2. 形式陈述

固定特征零域 \(K\)、导子 \(D:K\to K\)、常数子域
`constantSubfield D hD = {x | D x = 0}`。坐标域取
\[
E=C(x_1,\dots,x_n,y_1,\dots,y_n)
=\operatorname{adjoin}_C(\{x_i\}\cup\{y_i\}).
\]
Lean 中的冻结陈述如下（宇宙参数省略）：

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

三处细节被有意固定下来。

- 指数方程写作 \(D y_i=y_iD x_i\)，而不是 \(D x_i=D y_i/y_i\)；两者在 \(y_i\ne0\) 时等价，前者更接近 Ax 的原始表述。
- 前提是“模常数有理独立”的展开式
  \[
  \forall q\in\mathbb Q^n,\quad \sum_i q_ix_i\in C\Longrightarrow q=0.
  \]
  它比普通 \(\mathbb Q\)-线性独立更强：不仅排除和为零，也排除和为任意常数。
- 结论取坐标生成域 \(E\) 在 \(C\) 上的超越次数，保留 \(n\ge1\) 与 \(+1\)。若写成整个 \(K\) 的超越次数，就会丢掉对指定坐标的约束。

主定理为

```lean
theorem axSchanuelSingle : AxSchanuelSingle.{u}
```

其证明位于 [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean)，依赖链见第 4 节。

## 3. 证明结构

### 3.1 形式 \(F_1\) 配对：从加法独立到乘法独立

对单位 \(u\in K^\times\)，定义对数导数
\[
\ell_D(u)=\frac{Du}{u}.
\]
称 \(u\) 可实现，若存在 \(x\in K\) 使 \(Dx=\ell_D(u)\)。记可实现单位群为
\[
H=\{u\in K^\times\mid \exists x\in K,\ Dx=\ell_D(u)\}\le K^\times.
\]
若 \(x,x'\) 都实现 \(u\)，则 \(D(x-x')=0\)，故 \(x-x'\in C\)。于是 \(x\) 在 \(K/C\) 中的类 \([x]\) 只依赖 \(u\)。又因为
\[
\ell_D(uv)=\ell_D(u)+\ell_D(v),
\]
若 \(u,v\) 分别由 \(x,z\) 实现，则 \(uv\) 由 \(x+z\) 实现。因此得到群同态
\[
\lambda:H\longrightarrow K/C,\qquad \lambda(u)=[x],
\]
其核恰为常数单位 \(C^\times\)。于是
\[
H/C^\times\ \hookrightarrow\ K/C.
\]
这就是本文所称的“形式 \(F_1\) 乘法配对”：环境域的加法与导子 \(D\) 是题目给定的数据；我们用乘法单位承载配对，用加法类读取结果。证明并不假设每个单位都可实现，也不假设从裸乘法群能恢复整个域的加法。

形式化对应为 [Pairing.lean](FormalDerivativeSchanuel/Pairing.lean) 中的

- `unitLogDeriv`、`realizableUnits`、`pairingClass`；
- `pairingClass_eq_of_deriv_eq`（良定义性）；
- `pairingClass_mul`、`pairingLog`、`pairingLog_ker`；
- `quotientConstantEquivRange`（第一同构，给出上述单射）。

对给定的 \(y_i\) 与 \(x_i\)，关系定理 `relation_iff_of_units` 给出：对每个 \(m\in\mathbb Z^n\)，
\[
\prod_i y_i^{m_i}\in C^\times
\quad\Longleftrightarrow\quad
\sum_i m_i x_i\in C.
\]
由题设，右边迫使 \(m=0\)，于是左边不存在非平凡乘法关系。这正是 [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) 中 `multiplicative_independent_of_modConstant` 的内容，也是后续赋值论证所需的输入。

### 3.2 Kähler 微分形式的独立性

令 \(E=C(x_1,\dots,x_n,y_1,\dots,y_n)\)，在 \(\Omega_{E/C}\) 中考虑
\[
\omega_i=\frac{dy_i}{y_i}-dx_i.
\]
这里需要区分两个符号：\(d\) 是 Kähler 通用微分，\(D\) 是题目给定的导子。方程 \(Dy_i=y_iDx_i\) 只说明每个 \(\omega_i\) 在 \(D\) 上取值为零，并不说明 \(\omega_i=0\)。证明的核心是这 \(n\) 个形式在 \(E\) 上线性无关。

证明分两步。

**常系数关系。** 对每个非零整数向量 \(a\)，利用范数与零点阶数构造检测行 \(r\)。同一个 \(r\) 一方面满足 \(a\cdot r\ne0\)，另一方面消去每条常系数微分关系。这排除了常系数关系。形式化入口是 [AxRowRelation.lean](FormalDerivativeSchanuel/AxRowRelation.lean) 中的 `exists_row_detecting_and_annihilating`，以及 [AxModelRow.lean](FormalDerivativeSchanuel/AxModelRow.lean) 中的 `exists_modelRow_detects`；在 [AxLogIndependence.lean](FormalDerivativeSchanuel/AxLogIndependence.lean) 中由 `exists_rowData` 汇总为后续要用的检测数据。

**一般系数关系。** 对任意 \(g_i\in E\)，若 \(\sum_i g_i\omega_i=0\)，对关系求导仍得到同类的消去关系（Cartan 闭合）：
\[
\sum_i g_i\omega_i=0\ \Longrightarrow\ \sum_i D(g_i)\omega_i=0.
\]
形式化为 `sum_deriv_smul_eq_zero`。随后对非零系数的支撑大小作最小支撑下降：把最小支撑关系归一化，使某个系数为 \(1\)；其导数关系的支撑严格更小，与最小性矛盾。由此 `linearIndependent_of_cartan` 得到 \(\omega_1,\dots,\omega_n\) 在 \(K\) 上线性无关。最后经 Kähler 映射拉回到坐标域，得到 `coordPairingForm_linearIndependent`：\(\omega_1,\dots,\omega_n\) 在 \(E\) 上线性无关。

### 3.3 多出的一维

由 \(n\ge1\) 和模常数独立性，可取 \(j\) 使 \(Dx_j\ne0\)。限制导子 \(D|_E:E\to K\) 是一个 \(C\)-导子。在它上面取值时，所有 \(\omega_i\) 都给零，而 \(dx_j\) 给出 \(Dx_j\ne0\)。因此 \(dx_j\) 不在 \(\omega_1,\dots,\omega_n\) 的张成空间中，联合族
\[
\omega_1,\dots,\omega_n,\ dx_j
\]
在 \(E\) 上线性无关。这一步不需要假设 \(D(E)\subseteq E\)：\(K\)-值限制导子已经足够。形式化为 [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) 中的 `coordPairingForm_option_linearIndependent`。

### 3.4 从 Kähler 秩到超越次数

剩下的问题是：微分维数为什么能给出超越次数下界。取 \(E/C\) 的任一超越基 \(B\)。我们证明 \(\Omega_{E/C}\) 被 \(\{db\mid b\in B\}\) 张成。若不然，存在非零线性泛函 \(\varphi\) 杀死所有 \(db\)。通过
\[
(\Omega_{E/C})^\vee\cong \operatorname{Der}_C(E,E)
\]
得到非零 \(C\)-导子 \(\delta\)，它杀死 \(B\)。于是 \(\delta\) 杀死生成子域 \(C(B)\)。而 \(E/C(B)\) 是代数扩张；特征零使其可分。对任意 \(z\in E\)，取 \(z\) 在 \(C(B)\) 上的极小多项式 \(p\)。由链式法则
\[
0=\delta(p(z))=p'(z)\,\delta(z),
\]
且 \(p'(z)\ne0\)，故 \(\delta(z)=0\)。这与 \(\delta\ne0\) 矛盾。因此
\[
\operatorname{rank}_E\Omega_{E/C}\le \#B=\operatorname{trdeg}_C E.
\]
这一步形式化为 `deriv_eq_zero_of_kills_adjoin`、`deriv_eq_zero_of_isAlgebraic` 与 `rank_kaehler_le_mk_of_isTranscendenceBasis`。它只证不等式，不证等式，因此绕开了 Mathlib 中缺失的 `finrank Ω = trdeg` 接口；同时也不需要 `Module.Finite Ω`。

把 3.3 与 3.4 接起来：
\[
n+1\le \operatorname{rank}_E\Omega_{E/C}\le \operatorname{trdeg}_C E.
\]
形式化为 `trdeg_coordField_ge_card_add_one`，再由 `axSchanuelSingle` 对标准前提签收。

## 4. 形式化与验证

主要声明及其位置如下。

| 内容 | 声明 | 文件 |
|------|------|------|
| 冻结的顶层命题 | `AxSchanuelSingle` | [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) |
| 经典 Schanuel 陈述（未证明） | `SchanuelConjecture` | [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) |
| 乘法独立 | `multiplicative_independent_of_modConstant` | [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) |
| 配对关系定理 | `relation_iff_of_units` | [Pairing.lean](FormalDerivativeSchanuel/Pairing.lean) |
| 检测行 | `exists_row_detecting_and_annihilating` | [AxRowRelation.lean](FormalDerivativeSchanuel/AxRowRelation.lean) |
| Cartan 闭合与最小支撑下降 | `sum_deriv_smul_eq_zero`、`linearIndependent_of_cartan` | [AxLogIndependence.lean](FormalDerivativeSchanuel/AxLogIndependence.lean) |
| 配对形式的 \(E\)-线性无关 | `coordPairingForm_linearIndependent` | [AxLogIndependence.lean](FormalDerivativeSchanuel/AxLogIndependence.lean) |
| 联合线性无关 | `coordPairingForm_option_linearIndependent` | [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) |
| Kähler 秩上界 | `rank_kaehler_le_mk_of_isTranscendenceBasis` | [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) |
| 超越次数下界 | `trdeg_coordField_ge_card_add_one` | [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) |
| 主定理 | `axSchanuelSingle` | [AxTrdeg.lean](FormalDerivativeSchanuel/AxTrdeg.lean) |

项目固定使用 Lean `v4.36.0` 与 Mathlib 提交
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本目录下执行

```text
lake build
```

构建完成，共 5590 个 job。公理审计入口为
[Checks/Axioms.lean](FormalDerivativeSchanuel/Checks/Axioms.lean)；对主定理运行
`#print axioms FormalDerivativeSchanuel.AxTrdeg.axSchanuelSingle`，输出仅包含

```text
propext, Classical.choice, Quot.sound
```

没有 `sorryAx`，也没有额外的数学公理。经典 `SchanuelConjecture` 只作为冻结陈述存在，其证明状态是开放的。

## 5. 与经典 Schanuel 猜想的界线

需要明确：本文证明的是单导子 Ax–Schanuel 定理，而不是复指数 Schanuel 猜想。两者的关系是：

- Ax–Schanuel 是微分域版本的命题；复指数情形需要额外的解析输入（例如指数函数满足 \(D e^z=e^zDz\) 的模型），不能由本文的代数定理直接推出。
- 本文的常数域是 \(\ker D\)，可以是任意特征零微分域的常数域，不限于 \(\mathbb Q\) 或 \(\mathbb C\)。
- 经典 Schanuel 猜想在 [AxStatements.lean](FormalDerivativeSchanuel/AxStatements.lean) 中以 `SchanuelConjecture` 的形式保留，并与 Formal Conjectures 的公开陈述对齐；它没有被证明，也没有被当作已证使用。

因此，合适的外部表述是：

> 在形式 \(F_1\) 的乘法配对框架下，完成了经典单导子 Ax–Schanuel 定理的 Lean 形式化证明。证明以对数导数传递加法与乘法关系，以赋值和留数证明微分独立性，并由导子给出超越次数下界。

这一表述覆盖了本文真正完成的数学，同时保留了与经典复指数 Schanuel 猜想的界线。

## 6. 结语

本文给出了单导子 Ax–Schanuel 定理的无条件 Lean 4 证明。证明的可检查结构由三层组成：对数导数配对把模常数的加法独立翻译成单位群的乘法独立；Kähler 微分形式、检测行与最小支撑下降给出 \(n\) 个形式的线性无关；非零 \(dx_j\) 补上第 \(n+1\) 维；最后用超越基与导子证明 Kähler 秩不超过超越次数。所有步骤均在 Lean 中检查，主定理的公理审计只包含标准公理。

## 参考文献

1. James Ax, *On Schanuel's conjectures*, Annals of Mathematics 93 (1971), 252–268.
2. The Mathlib Community, *Mathlib4*, <https://github.com/leanprover-community/mathlib4>.
3. Google DeepMind, *Formal Conjectures: Schanuel's Conjecture*, <https://github.com/google-deepmind/formal-conjectures/blob/6fbb54f24ccc2e64dcfaffc28c58950e377110d2/FormalConjectures/Wikipedia/Schanuel.lean>.
4. Leonardo de Moura and Sebastian Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE 28 (2021).
