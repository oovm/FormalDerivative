# 实 Gelfond–Schneider 定理：带重数插值行列式与形式权导子

## 摘要

本文给出实 Gelfond–Schneider 定理的一个完整纸面证明：若 $a>0$ 为代数数、$a\ne 1$、$b$ 为实代数无理数，则 $a^{b}$ 超越。方法是把六指数定理的插值行列式升级为**带重数**的版本：在乘法格权重 $\lambda_{mn}=m+nb$ 下，于节点 $t_s=s\log a$ 同时读取函数值直到第 $k^{3}-1$ 阶形式导数值，得到 $N=k^{4}$ 阶行列式 $\delta_k$。算术侧给出 $\log\lvert\delta_k\rvert\geqslant -O(k^{7}\log k)$，解析侧给出 $\log\lvert\delta_k\rvert\leqslant -\tfrac{1}{2}k^{8}\log k+O(k^{8})$，两侧对大 $k$ 矛盾。证明只依赖带重数的指数和零点计数引理与初等解析数论估计，不调用 Baker 定理。作为验收例，$\tau=\log\varphi/\log 2$ 的超越性由 $2^{\tau}=\varphi$ 直接读出，并进一步排除 $u=\log 2$、$v=\log\varphi$ 之间的全部齐次代数关系。

## 1. 引言

上一轮工作已在 Lean 中完成六指数定理及其黄金比出口：$2,\varphi,3$ 乘法独立、$\log 2,\log\varphi,\log 3$ 有理线性无关，出口为 $\varphi^{\tau}$ 与 $3^{\tau}$ 至少一个超越（见 [SixExpGolden.lean](../projects/formal-derivative.lean/formal-derivative-schanuel-theorem/FormalDerivativeSchanuel/SixExponentials/SixExpGolden.lean)）。该出口只给出"至少一个"，无法对 $\tau$ 本身下结论。

实 Gelfond–Schneider 定理补上这一环。它的经典地位无需赘述（见 [@Baker1975; @Waldschmidt2000; @Lang1973]），选它作为下一阶段目标的原因在于：证明所需的新数学——**高阶形式导数直接进入取数域范数的矩阵**——恰好接在六指数路线之后，而一般四指数问题缺少这里用到的关键输入（$b$ 的代数性），因此本定理是检验路线强度的最小完整案例。

本文的结构：第 2 节陈述主定理；第 3 节证明带重数的零点计数引理并推出插值行列式非零；第 4 节建立算术下界；第 5 节建立解析上界并核算阶乘成本；第 6 节完成矛盾；第 7 节给出 $\tau$ 的超越性与齐次关系推论；第 8 节讨论与相邻结果的距离。附录 A 给出 Lean 基线与目标陈述，附录 B 给出验证记录。

## 2. 主定理

**定理 1（实 Gelfond–Schneider）.** 设 $a$ 为代数数，$a>0$，$a\ne 1$；设 $b$ 为实代数无理数。则

$$
a^{b}:=\mathrm{e}^{b\log a}
$$

是超越数。

全文约定：$E=\mathbb{Q}(a,b,\gamma)$，其中 $\gamma$ 为反设中 $a^{b}$ 的代数值；$d=[E:\mathbb{Q}]$；参数 $k\geqslant 2$；行集 $\mathcal{R}=\{(m,n):0\leqslant m,n<k^{2}\}$，列集 $\mathcal{C}=\{(s,j):1\leqslant s\leqslant k,\ 0\leqslant j<k^{3}\}$，二者基数均为 $N=k^{4}$。所有 $O(\cdot)$、$c(\cdot)$ 常数只依赖 $a,b,\gamma$，不依赖 $k$。

## 3. 带重数的零点计数

### 3.1 引理

设 $\lambda_1,\dots,\lambda_N$ 为互异实数，$c_1,\dots,c_N$ 为不全为零的实数，

$$
f(t)=\sum_{i=1}^{N}c_i\,\mathrm{e}^{\lambda_i t}.
$$

$f$ 的实零点按重数计，指存在互异实点 $x_1<\cdots<x_s$ 与正整数 $r_1,\dots,r_s$，使 $f^{(j)}(x_i)=0$ 对一切 $j<r_i$ 成立。

**引理 1（按重数计的零点界）.** 如上 $f\not\equiv 0$，则 $f$ 的实零点按重数计至多 $N-1$ 个。

**证明.** 对 $N$ 归纳。$N=1$ 时 $f=c_1\mathrm{e}^{\lambda_1 t}$ 无零点。设 $N\geqslant 2$ 且结论对 $N-1$ 成立；不妨 $c_i\ne 0$ 对所有 $i$（否则删去零项）。令

$$
g(t)=\mathrm{e}^{-\lambda_N t}f(t)=c_N+\sum_{i=1}^{N-1}c_i\,\mathrm{e}^{(\lambda_i-\lambda_N)t}.
$$

乘以处处非零的 $\mathrm{e}^{-\lambda_N t}$ 不改变零点及其重数。求导得

$$
g'(t)=\sum_{i=1}^{N-1}c_i(\lambda_i-\lambda_N)\,\mathrm{e}^{(\lambda_i-\lambda_N)t},
$$

它是 $N-1$ 项的非零指数和：频率 $\lambda_i-\lambda_N$ 互异且非零，系数 $c_i(\lambda_i-\lambda_N)$ 全非零。设 $g$ 的互异零点为 $x_1<\cdots<x_s$，重数 $r_1,\dots,r_s$。则 $g'$ 在每个 $x_i$ 处有重数 $r_i-1$ 的零点（合计 $\sum_i(r_i-1)$），且由 Rolle 定理在每个区间 $(x_i,x_{i+1})$ 内至少再有一个零点（合计 $s-1$）。这些零点位置互异，故 $g'$ 的零点按重数计至少

$$
\sum_{i=1}^{s}(r_i-1)+(s-1)=\sum_{i=1}^{s}r_i-1
$$

个。对 $g'$ 用归纳假设：$\sum_i r_i-1\leqslant N-2$，即 $\sum_i r_i\leqslant N-1$。$\square$

注意：上一轮 [ZeroCount.lean](../projects/formal-derivative.lean/formal-derivative-schanuel-theorem/FormalDerivativeSchanuel/SixExponentials/ZeroCount.lean) 中 `expSum_zero_count_aux` 处理的是严格递增的互异零点（全部重数为 $1$）；引理 1 是它在重数方向的精确升级，归纳骨架（除一个指数因子、再求导）完全沿用。

### 3.2 插值行列式非零

**推论 2.** 设 $\Lambda=\{\lambda_1,\dots,\lambda_N\}$ 为互异实数，$t_1,\dots,t_K$ 为互异实数，$r_1,\dots,r_K\geqslant 1$ 且 $\sum_s r_s=N$。则 $N\times N$ 矩阵

$$
\bigl[\ \lambda^{\,j}\,\mathrm{e}^{\lambda t_s}\ \bigr]_{\lambda\in\Lambda,\ (s,j)\in\mathcal{C}'}\ ,\qquad
\mathcal{C}'=\{(s,j):1\leqslant s\leqslant K,\ 0\leqslant j<r_s\}
$$

的行列式非零。

**证明.** 若行列式为零，则存在非零行系数向量 $(c_\lambda)_{\lambda\in\Lambda}$ 使 $\sum_\lambda c_\lambda\lambda^{j}\mathrm{e}^{\lambda t_s}=0$ 对所有 $(s,j)$ 成立，即 $g(t)=\sum_\lambda c_\lambda\mathrm{e}^{\lambda t}$ 满足 $g^{(j)}(t_s)=0$ 对一切 $j<r_s$。于是 $g$ 在 $t_s$ 处有重数至少 $r_s$ 的零点，按重数计共 $N$ 个。由引理 1，$g\equiv 0$。但互异指数函数 $\mathrm{e}^{\lambda t}$ 线性无关（否则非平凡关系给出无穷多重零点，与引理 1 矛盾），故所有 $c_\lambda=0$，矛盾。$\square$

## 4. 反设与算术下界

反设 $\gamma=a^{b}$ 代数。在频率集

$$
\Lambda_k=\{\lambda_{mn}=m+nb:0\leqslant m,n<k^{2}\}
$$

上取权重，节点为 $t_s=s\log a$。$b$ 无理保证 $\lambda_{mn}$ 互异：$m+nb=m'+n'b$ 迫使 $(m-m')=(n'-n)b$，由 $b\notin\mathbb{Q}$ 得 $m=m',\ n=n$。矩阵元为形式权导子的取值：

$$
\left.\frac{\mathrm{d}^{j}}{\mathrm{d}t^{j}}\mathrm{e}^{(m+nb)t}\right|_{t=s\log a}
=(m+nb)^{j}\,a^{ms}\gamma^{ns}\in E .
$$

记 $\delta_k=\det M_k$，$M_k$ 为该 $N\times N$ 矩阵。由推论 2（$\mathrm{e}^{\lambda_{mn}s\log a}=a^{ms}\gamma^{ns}$），$\delta_k\ne 0$。

**引理 3（算术下界）.** 存在只依赖 $a,b,\gamma$ 的常数 $C>0$，使一切 $k\geqslant 2$ 满足

$$
\log\lvert\delta_k\rvert\geqslant -C\,k^{7}\log k .
$$

**证明.** 取整数 $q\geqslant 2$ 使 $qa,\ qb,\ q\gamma$ 均为 $O_E$ 中代数整数。对每个矩阵元，因 $j\leqslant k^{3}-1$ 且 $(m+n)s\leqslant 2k^{2}\cdot k=2k^{3}$，有

$$
q^{3k^{3}}\,(m+nb)^{j}a^{ms}\gamma^{ns}
=\bigl[q(m+nb)\bigr]^{j}(qa)^{ms}(q\gamma)^{ns}\cdot q^{\,3k^{3}-j-(m+n)s}\in O_E ,
$$

其中 $q(m+nb)=qm+n(qb)$ 是代数整数。对 $M_k$ 的 $N$ 行各乘 $q^{3k^{3}}$，得

$$
\eta:=q^{3k^{3}N}\delta_k\in O_E,\qquad \eta\ne 0 .
$$

于是 $\lvert\operatorname{N}_{E/\mathbb{Q}}(\eta)\rvert\geqslant 1$，从而 $|\eta|\geqslant B^{-(d-1)}$，其中 $B=\max_{\sigma\ne\operatorname{id}}|\sigma(\eta)|$。对任一嵌入 $\sigma$，按 $|\det|\leqslant N!\,\mu^{N}$（$\mu$ 为最大元的绝对值）：

$$
\log|\sigma(\eta)|
\leqslant 3k^{3}N\log q+N\log N+N k^{3}\log\!\bigl(C_1k^{2}\bigr)+N k^{3}C_2 ,
$$

其中 $C_1=1+\max_\sigma|\sigma(b)|$，$C_2=\max_\sigma\bigl(\log^{+}|\sigma(a)|+\log^{+}|\sigma(\gamma)|\bigr)$。代入 $N=k^{4}$ 得 $\log B=O(k^{7}\log k)$。最后

$$
\log|\delta_k|\geqslant -3k^{7}\log q-(d-1)\log B\geqslant -C\,k^{7}\log k .\qquad\square
$$

这一步与上一轮六指数证明中统一清分母、取范数的办法（[SixExpNumberField.lean](../projects/formal-derivative.lean/formal-derivative-schanuel-theorem/FormalDerivativeSchanuel/SixExponentials/SixExpNumberField.lean)、[DetNormLower.lean](../projects/formal-derivative.lean/formal-derivative-schanuel-theorem/FormalDerivativeSchanuel/SixExponentials/DetNormLower.lean)）完全同构；新增成本只有 $(m+nb)^{j}$ 的高度，量级 $O(k^{3}\log k)$ 每元，乘 $N$ 行后为 $O(k^{7}\log k)$。

## 5. 解析上界

### 5.1 消失阶

把节点线性地收缩到原点：定义整函数

$$
F(x)=\det\bigl[\ \lambda_{mn}^{\,j}\,\mathrm{e}^{\lambda_{mn}\,s\,x}\ \bigr]_{(m,n)\in\mathcal{R},\ (s,j)\in\mathcal{C}} ,
\qquad F(\log a)=\delta_k .
$$

按列 Taylor 展开：第 $(s,j)$ 列为 $\sum_{i\geqslant 0}\frac{x^{i}s^{i}}{i!}\,w_{j+i}$，其中 $w_p=(\lambda^{p})_{\lambda\in\Lambda_k}\in\mathbb{C}^{N}$。由行列式的多线性，

$$
F(x)=\sum_{\mathbf{i}}\frac{x^{|\mathbf{i}|}}{\prod_{\mathcal{C}} i_{s,j}!}\Bigl(\prod_{\mathcal{C}} s^{\,i_{s,j}}\Bigr)\det\bigl[w_{\,j+i_{s,j}}\bigr],
$$

求和跑遍 $\mathbf{i}:\mathcal{C}\to\mathbb{N}_{\geqslant 0}$。若两个列 $(s,j)\ne(s',j')$ 满足 $j+i_{s,j}=j'+i_{s',j'}$，则对应两列 $w$ 相同，行列式为零。故非零项中 $p=j+i_{s,j}$ 取遍 $N$ 个互异非负整数，其和至少 $0+1+\cdots+(N-1)=\binom{N}{2}$，于是

$$
|\mathbf{i}|=\sum_{\mathcal{C}} i_{s,j}\geqslant\binom{N}{2}-\sum_{\mathcal{C}} j
=\frac{k^{8}-k^{4}}{2}-k\cdot\frac{k^{3}(k^{3}-1)}{2}=\frac{k^{8}-k^{7}}{2}.
$$

**引理 4（消失阶）.** $\operatorname{ord}_{0}F\geqslant T$，$T=\dfrac{k^{8}-k^{7}}{2}$。

这正是"普通指数行列式在节点重合时至少 $\binom{N}{2}$ 阶消失"的带重数版本：$\binom{N}{2}$ 扣除各列已占用的导数阶 $\sum_{\mathcal{C}}j=\tfrac{1}{2}(k^{7}-k^{4})$ 后的净阶。

### 5.2 Cauchy 估计与阶乘成本

**引理 5（解析上界）.** 存在绝对常数 $c>0$（可取 $c=\tfrac{1}{3}$）与只依赖 $a,b$ 的 $C'$，使一切充分大的 $k$ 满足

$$
\log|\delta_k|\leqslant -c\,k^{8}\log k+C'k^{8}.
$$

**证明.** 写 $F(x)=x^{T}G(x)$，$G$ 整。取 $R=k/2$（$k$ 大时 $R\geqslant|\log a|$），Cauchy 估计给出

$$
|\delta_k|\leqslant\Bigl(\frac{|\log a|}{R}\Bigr)^{T}\max_{|x|=R}|F(x)| .
$$

在 $|x|=R$ 上，$|\lambda_{mn}|\leqslant C_1k^{2}$，$|\mathrm{e}^{\lambda_{mn}sx}|\leqslant\mathrm{e}^{C_1k^{3}R}$，故 $|\det|\leqslant N!\,\bigl((C_1k^{2})^{k^{3}}\mathrm{e}^{C_1k^{3}R}\bigr)^{N}$，取对数：

$$
\log\max_{|x|=R}|F|\leqslant k^{4}\cdot 4\log k+O(k^{7}\log k)+k^{7}R
=\tfrac{1}{2}k^{8}+O(k^{7}\log k).
$$

而 $T\log\frac{|\log a|}{R}=-\frac{k^{8}-k^{7}}{2}\log k+O(k^{8})$。合并：

$$
\log|\delta_k|\leqslant -\tfrac{1}{2}k^{8}\log k+O(k^{8}),
$$

取 $c=\tfrac13$ 吸收低阶项即得。$\square$

**阶乘成本核算.** 这是本路线最需要复核的一笔账。上面直接展开的写法里，Taylor 系数带 $\frac{1}{i!}$，只缩小各项，不产生成本。若改用"先取普通取值行列式、再用 Cauchy 提取各列导数"的等价路线，则提取第 $j$ 阶导数列每列付出 $j!$，总计

$$
\prod_{s=1}^{k}\prod_{j=0}^{k^{3}-1} j!\leqslant\exp\Bigl(k\cdot k^{3}\cdot k^{3}\log k\Bigr)=\exp\bigl(O(k^{7}\log k)\bigr),
$$

仍低于主项 $\exp\bigl(\tfrac12 k^{8}\log k\bigr)$。两条路线中这笔成本都落在同一个 $\delta_k$ 的同一侧估计内，矛盾不受影响。

## 6. 矛盾与定理的证明

**定理 1 的证明.** 反设 $a,b,\gamma=a^{b}$ 全代数。引理 3 与引理 5 给出

$$
-C\,k^{7}\log k\leqslant\log|\delta_k|\leqslant -c\,k^{8}\log k+C'k^{8},
$$

对充分大的 $k$ 右侧为负且绝对值以 $k^{8}\log k$ 增长、左侧只以 $k^{7}\log k$ 衰减，矛盾。故 $\gamma$ 超越。$\square$

## 7. 黄金比应用

**推论 6.** $\tau=\dfrac{\log\varphi}{\log 2}$ 是超越数。

**证明.** 上一轮已证 $2,\varphi$ 乘法独立（[SixExpGolden.lean](../projects/formal-derivative.lean/formal-derivative-schanuel-theorem/FormalDerivativeSchanuel/SixExponentials/SixExpGolden.lean) 的 `two_phi_three_mul_indep`），故 $\tau$ 无理：若 $\tau=p/q\in\mathbb{Q}$，则 $q\log\varphi=p\log 2$，即 $\varphi^{q}2^{-p}=1$，迫使 $p=q=0$，与 $\tau\ne 0$ 矛盾。又 $2^{\tau}=\mathrm{e}^{\tau\log 2}=\mathrm{e}^{\log\varphi}=\varphi$ 代数。若 $\tau$ 代数，则对 $a=2,\ b=\tau$ 用定理 1 得 $2^{\tau}$ 超越，矛盾。故 $\tau$ 超越。$\square$

**推论 7（齐次关系排除）.** 令 $u=\log 2$，$v=\log\varphi$。对每个非零齐次多项式 $H\in\overline{\mathbb{Q}}[X,Y]$，

$$
H(u,v)=u^{\deg H}\,H\bigl(1,\tau\bigr)\ne 0 .
$$

**证明.** $H$ 齐次给出 $H(X,Y)=X^{d}H(1,Y/X)$。若 $H(u,v)=0$，则 $H(1,\tau)=0$；而 $H(1,X)\in\overline{\mathbb{Q}}[X]$，由 $\tau$ 超越（推论 6）必有 $H(1,X)\equiv 0$，从而 $H\equiv 0$，矛盾。$\square$

对二元 Schanuel 目标，推论 7 的含义是精确的：小组现在可以排除 $u,v$ 之间**全部齐次代数关系**。此前关心的 $uv=c$（$c\ne 0$）是下一层非齐次关系，不在本定理覆盖之内。

## 8. 与相邻结果的关系

- **六指数定理.** 六指数删去一列后只剩节点数优势，无法对单个数下结论；本证明保留全部列并叠加导数数据，代价是需要 $\delta_k\ne 0$（推论 2），而这恰由带重数零点引理提供。
- **四指数猜想.** 本证明中代数性输入用了两次：$\gamma$ 代数使**所有阶**导数值 $(m+nb)^{j}a^{ms}\gamma^{ns}$ 仍落在固定数域 $E$ 内并受共轭控制；$b$ 代数使权重 $m+nb$ 的共轭增长可估计。一般四指数问题没有这类补偿条件，攻开放问题时必须为第 4 节的清分母—范数一步寻找替代输入。
- **Baker 定理.** 本证明与推论 6 均不调用 Baker 定理；$\tau$ 的超越性由 $2^{\tau}=\varphi$ 与定理 1 直接读出。

## 9. 结论

下一阶段的第一道题已完成：零点计数从"$N-1$ 个互异零点"升级为"按重数计至多 $N-1$ 个"（引理 1），并在具体矩阵 $[(m+nb)^{j}a^{ms}\gamma^{ns}]$ 上核算了两侧预算——算术侧 $-O(k^{7}\log k)$，解析侧 $-\tfrac12 k^{8}\log k+O(k^{8})$——矛盾成立，实 Gelfond–Schneider 定理得证，$\tau=\log\varphi/\log 2$ 的超越性与 $\log 2,\log\varphi$ 的齐次关系排除作为推论落地。

```mermaid
flowchart LR
  A[assume gamma algebraic] --> B[confluent matrix M_k, N=k^4]
  B --> C[det nonzero by multiplicity zero count]
  C --> D[arithmetic: norm in E, log delta >= -O(k^7 log k)]
  C --> E[analytic: ord_0 F >= (k^8-k^7)/2, Cauchy, log delta <= -c k^8 log k]
  D --> F[contradiction for large k]
  E --> F
  F --> G[Gelfond-Schneider]
  G --> H[tau = log phi / log 2 transcendental]
  H --> I[no homogeneous relation between log 2 and log phi]
```

## 附录 A：Lean 基线与目标陈述

本轮为纸面证明，未开新 Lean 模块。基线形式化在 Lean 4 + Mathlib [@Mathlib] 上维护。已机器核查的基线（原文符号不变）：

```lean
-- SixExponentials/ZeroCount.lean：互异零点版（待升级）
theorem expSum_zero_count_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) :
    ∀ (μ c : ι → ℝ), s.Nonempty →
      (∀ i ∈ s, ∀ j ∈ s, μ i = μ j → i = j) →
      (∀ i ∈ s, c i ≠ 0) →
      ¬ ∃ t : Fin s.card → ℝ, StrictMono t ∧
        ∀ k, expSumOn s μ c (t k) = 0

-- SixExponentials/SixExpGolden.lean：上一轮黄金比出口
theorem golden_ratio_transcendental :
    Transcendental ℚ (phi ^ (Real.log phi / Real.log 2)) ∨
      Transcendental ℚ ((3 : ℝ) ^ (Real.log phi / Real.log 2))
```

下一轮形式化的目标陈述（对应引理 1 与推论 6）：

```lean
/-- 目标：按重数计的零点界。 -/
theorem expSum_zero_count_withMultiplicity :
    ∀ (μ c : Fin N → ℝ) (x : Fin s → ℝ) (r : Fin s → ℕ),
      (∀ i j, μ i = μ j → i = j) → (∀ i, c i ≠ 0) →
      (∀ l j, j < r l →
        iteratedDeriv j (fun t => expSum (μ) (c) ) (x l) = 0) →
      (∑ l, r l) ≤ N - 1

/-- 目标：τ 超越。 -/
theorem tau_transcendental :
    Transcendental ℚ (Real.log phi / Real.log 2)
```

## 附录 B：验证记录

- 本文证明自含：引理 1、推论 2、引理 3–5 均给出完整论证，不依赖未证断言。
- 基线构建与公理审计沿用既有记录：`formal-derivative-schanuel-theorem` 包 `lake build` 通过，`Checks/Axioms.lean` 审计仅依赖标准三公理（`propext, Classical.choice, Quot.sound`）；本轮未改动 Lean 源码，未重新运行构建。
- 两侧预算的指数核对：$N=k^{4}$，行/列基数 $k^{2}\cdot k^{2}=k\cdot k^{3}=k^{4}$；净消失阶 $\binom{N}{2}-\sum_{\mathcal{C}}j=\frac{k^{8}-k^{7}}{2}$；算术侧每元高度 $O(k^{3}\log k)$ 乘 $N$ 行为 $O(k^{7}\log k)$；解析侧主项 $-\frac12 k^{8}\log k$ 与 $+k^{7}R$（$R=k/2$）合并为 $-\frac12 k^{8}\log k+O(k^{8})$。矛盾对充分大 $k$ 成立。

## 参考文献

见 [references.bib](./references.bib)。

- [@Baker1975] A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975.
- [@Waldschmidt2000] M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer, 2000.
- [@Lang1973] S. Lang, *Introduction to Transcendental Numbers*, Addison–Wesley, 1973.
- [@Mathlib] The Lean Community, *The Lean Mathematical Library*, CPP 2021.
