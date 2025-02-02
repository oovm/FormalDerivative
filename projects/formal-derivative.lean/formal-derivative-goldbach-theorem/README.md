# formal-derivative-goldbach-theorem

奇偶屏障统一实验包，单向依赖核心包 `formalDerivative`。

以每个素数权重都为 `1` 的广义对数 `Ω` 给配对分级：`Ω n = 1` 当且仅当 `n` 是素数，
于是直方图在 `(1, …, 1)` 处的系数精确等于素数目标计数。固定和、固定差与多坐标
实例共用这一套有限样本接口，各自保留自己的量词。

| 模块 | 内容 |
|------|------|
| `FormalDerivativeParity.Grading.Omega` | `Ω` 的乘法加性、素数辨认与 Euler 导子 |
| `FormalDerivativeParity.Grading.Graded` | 抽象因子分级、`lambda` 投影与加权 Euler 导子 |
| `FormalDerivativeParity.Grading.PolynomialOmega` | 首一多项式的 `Ω`、`lambda` 与分级实例 |
| `FormalDerivativeParity.Families.Finite` | 有限样本、权重、目标质量与素数质量 |
| `FormalDerivativeParity.Families.GradedPair` | 加法配对的共享计数接口 |
| `FormalDerivativeParity.Grading.Profile` | 次数直方图、`(1, …, 1)` 系数与 Liouville 投影 |
| `FormalDerivativeParity.Sieve.LocalData` | 有限素数集上的局部整除观测 |
| `FormalDerivativeParity.Sieve.Indistinguishable` | `(47, 49)` / `(59, 61)` 与符号投影反例 |
| `FormalDerivativeParity.Estimates.PrimeAlmostPrime` | `A + B`、`A - B` 的有限恒等式与条件性传递 |
| `FormalDerivativeParity.Estimates.PrimeIntervalGrading` | 素数区间分级与陈氏截断 |
| `FormalDerivativeParity.Estimates.BalancedSemiprime` | 平衡半素数的导数辨认与范围记账 |
| `FormalDerivativeParity.Problems.Goldbach` | 固定和、逐 `N` 目标质量正性 |
| `FormalDerivativeParity.Problems.TwinPrimes` | 固定差、目标质量增长与无界性等价 |
| `FormalDerivativeParity.Problems.AdmissibleTuples` | `{0, 2, 4}` 局部障碍与 `{0, 2, 6}` 可容许 |
| `FormalDerivativeParity.Problems.PolynomialQuadratic` | 首一二次多项式的判别式判据 |
| `FormalDerivativeParity.Problems.PolynomialExample` | `𝔽₅[T]` 正反例、判别式分离与重因子对照 |
| `FormalDerivativeParity.Problems.PolynomialFrobenius` | Frobenius 符号、判别式特征与 Vandermonde 恒等式 |
| `FormalDerivativeParity.Problems.PolynomialGoldbach` | 多项式情形的次数记账与二元归约 |
| `FormalDerivativeParity.Problems.PolynomialGoldbachLocal` | 固定域次数窗口、局部可容许性的判别、𝔽₂ 上任意高次数的“或”条件反例 |
| `FormalDerivativeParity.Problems.QuadraticSumModel` | 二次固定和的不可约对精确计数与三次负例 |
| `FormalDerivativeParity.Problems.CubicSumModel` | 三次固定和：非立方密度与不可约对的正下界 |
| `FormalDerivativeParity.Problems.AlmostAllEven` | 整数表示的第二节矩恒等式与条件性正比例判据 |
| `FormalDerivativeParity.Problems.LogDerivRecovery` | 对数导数恢复 Euler 因子、整性障碍与特征 `p` 歧义 |
| `FormalDerivativeParity.Problems.PowerRecovery` | 局部重数整除与幂恢复、范数障碍 |
| `FormalDerivativeParity.Problems.DivisibilityIndependence` | 整除事件的相关性、固定和相容性与 CRT 陪集 |
| `FormalDerivativeParity.Problems.PowerRecoveryCriterion` | 候选根理想、主性与单位的精确幂恢复判据及两个障碍 |
| `FormalDerivativeParity.Problems.DivisibilityCounts` | 首一样本的精确整除计数、独立性与固定和 CRT 计数 |
| `FormalDerivativeParity.Problems.FractionalPowerCriterion` | 分式理想上的候选根、主性与单位幂判据（任意数域） |
| `FormalDerivativeParity.Problems.ExtensionNormReadings` | 扩域的分歧指数比较、范数接口与 `ℚ(i)` 对照 |
| `FormalDerivativeParity.Problems.SUnitLogReading` | `ℚ(√5)` 的 `S`-单位实嵌入对数读数 |
| `FormalDerivativeParity.Problems.DedekindZetaReadings` | 理想 `log N` 读数、幂贡献与范数聚合信息损失 |
| `FormalDerivativeParity.Estimates.FixedSumFibering` | 固定和半素数余项按较小素因子的无重复分组恒等式 |
| `FormalDerivativeParity.Estimates.FixedSieveBound` | 固定模数 `3·5·7` 筛的逐偶数上界（常数比例节省） |
| `FormalDerivativeParity.Estimates.SquarefreeRootClasses` | 平方自由模数 `x(N-rx)≡0` 的局部与 CRT 根类计数 |
| `FormalDerivativeParity.Estimates.GRHInterface` | Dirichlet GRH、AP 误差界与带符号类读数接口（条件性对照） |
| `FormalDerivativeParity.Estimates.RemainderWeights` | 素数/半素数余项权重分解、105 筛节省量与正性判据 |
| `FormalDerivativeParity.Estimates.CRTDecomposition` | 按剩余类分解的 CRT 记账：主项、带符号误差与例外项接线 |
| `FormalDerivativeParity.Estimates.ParityGenerating` | 截断生成函数 `G_N(1)`、`G_N(-1)` 读数与奇偶正性判据 |
| `FormalDerivativeParity.Sieve.ResidueCounting` | 区间剩余类计数：整块与尾部，误差不超过根类个数 |
| `FormalDerivativeParity.Sieve.DifferenceRoots` | `n(n+h)` 的局部根数、CRT 乘积与余项 `|R_d| ≤ ρ_h(d)` |
| `FormalDerivativeParity.Sieve.DifferencePairSieve` | 差对样本 `{n(n+h)}` 上的 `BoundingSieve` 实例与局部密度 |
| `FormalDerivativeParity.Sieve.SelbergMainTerm` | 显式截断 Selberg 权、格上 Möbius 反演与主项 `= 1/G` |
| `FormalDerivativeParity.Sieve.DifferencePairBound` | 误差项估计与筛后上界 `siftedSum ≤ L/G + 2z^12` |
| `FormalDerivativeParity.Sieve.DifferencePairCount` | 筛后样本与真实差对计数对接，得 `D_X(h) ≤ L/G + 2z^12` |

## 构建

```powershell
lake build
```

`FormalDerivativeParity/Checks/` 提供小窗口计算与公理审计入口。

## 范围

本包只记录有限恒等式、有限计算、观测反例与条件性传递。它不证明强哥德巴赫猜想、
孪生素数猜想或一般筛法不可能性；有限碰撞也不冒充经典渐近筛法的奇偶屏障定理。

正整数与首一多项式共享 `Ω`、`lambda` 与 Euler 导子接口，这只说明分级投影的
代数事实；它不说明两边有同样强的筛法屏障。二次判别式判据已经形式化，
一般次数的 Frobenius 符号与判别式特征关系尚未形式化。整数侧不假设存在
判别式捷径；固定次数增大 `q` 与固定 `q` 增大次数也不互相替代。

## 主线停点

导子主线的确切位置：在既定窗口中，`2 G_N'(0) = G_N(1) − G_N(-1)` 读出了素数余项的
权重，但没有证明它为正。原初加法留空；指定单个偶数 `N` 的正性仍未解决。
将来若有形式公理推出的新约束，或有独立算术输入能对同一个 `N` 证明
`G_N(-1) < G_N(1)`，才有理由重启。在此之前，保留这个缺口就是准确的研究结论。

## 差对筛：经典解析数论对照（非主线）

`Sieve/` 下的六个模块给出序列 `n (n + h)` 上的 Selberg 筛。它回答的是
“一个大区间里有多少偶数可表示”，不是“事先指定的那个 `N` 是否可表示”；
证明只用局部根数、Selberg 权与二阶矩，拿掉形式导数整条论证原样成立，
因此归为**经典解析数论对照**，不计入 `F₁`–形式导数主线。

已形式化（全部无条件、无附加假设）：

* 余项 `|R_d| ≤ ρ_h(d)` 是纯整数计数（`card_dvd_mul_add_sub_le`），
  不需要素数分布，也不需要对模数作平均；
* 主项是**恒等式** `mainSum (Λ² w) = 1/G`（`mainSum_selbergW`），
  其中 `G = Σ_{d | P(z), d ≤ z} g(d)` 为显式有限和；
* 误差项 `errSum ≤ 2 z^12`（`errSum_selbergW_le`），故
  `siftedSum ≤ (B - A + 1)/G + 2 z^12`（`siftedSum_le`）；
* 与真实窗口差对计数对接（`diffCount_le_of_sieve`）：
  `D_X(h) ≤ (X - h - (X+1)/2 + 1)/G + 2 z^12`。

**纸面路线，未计作 Lean 交付、也不在排期内**：令
`B(h) = ∏_{p | h, p > 2} p/(p−1)`，用两个受限调和和
（`(a, 2h) = 1` 与 `b` 奇）按 `d = rad(ab)` 分组可得
`G ≥ (log z)² / (16 B(h))`；再展开 `B(h)²` 得 `Σ_{h ≤ X} B(h)² ≪ X`；
取 `z = ⌊X^{1/24}⌋` 后可将 `diffCount_le_of_sieve` 拼成无条件
`Σ_{|h| ≤ X} D_X(h)² ≪ X³/(log X)⁴`，接上 `positive_proportion_of_moments`
与窗口素数供给 `#P_X ≫ X/log X`，得到“每个大区间里正比例偶数各有许多表示”。
这条路线不需要 Mertens 定理或 Bombieri–Vinogradov，但**本轮没有实现**，
也不作为下一轮交付；本包仍不声称整数哥德巴赫进展。

## 纸笔结果：四元素数陷阱不存在

换掉只读数的 Euler 导子：在自由乘法模型上取偏导
`∂_q[m] = v_q(m)[m/q]`，删除因子后再用题目给定的加法补回 `N`，即得
新分解 `(m/q, N − m/q)`。一个“陷阱”指：存在偶数 `N` 与四个互不相同、
都与 `N` 互素的奇素数 `S = {a<b<c<d}`，使得对每个 `p ∈ S` 都有
`N − p ∈ S·S`（允许 `q = r`）。若存在，则从任意 `(p, N−p)` 出发，
对合数端任取偏导，素数端始终留在 `S` 内，永远到不了双素数。

**定理.** 这样的 `(N, S)` 不存在。

记 `R_p = N − p`，则 `R_a > R_b > R_c > R_d` 且 `R_p − R_q = q − p`。

*引理 1（三元素数）.* 不存在 `{a<b<c}` 的三元陷阱。
证明：`a ∤ R_a`、`b ∤ R_b`、`c ∤ R_c` 给出
`R_a ∈ {b², bc, c²}`、`R_b ∈ {a², ac, c²}`、`R_c ∈ {a², ab, b²}`。
- 若 `R_a = c²`：`R_b < c²` 只能取 `a²` 或 `ac`。前者给 `(c−a)(c+a) = b−a`，
  后者给 `c(c−a) = b−a`；两式左边都 `> c > b−a`。
- 若 `R_a = bc`：`R_b` 只能取 `a²` 或 `ac`。前者给 `b(c−1) = a(a−1)`，
  左边 `≥ b² > a² >` 右边；后者给 `c(b−a) = b−a`，即 `c = 1`。
- 故 `R_a = b²`，即 `a(c−1) = b(b−1)`。此时 `R_c < R_a = b²` 直接给出
  `R_c ∈ {a², ab}`；又 `R_b < b²` 迫使 `R_b ∈ {a², ac}`，而 `R_b = a²`
  会给出 `b(b−1) = a(a−1)` 即 `b = a`，故 `R_b = ac`。于是 `R_c ≤ ab`，
  `R_b − R_c ≥ a(c−b) > c−b`，与 `R_b − R_c = c−b` 矛盾。

*引理 2.* 四个余项中至多一个被 `d` 整除；否则 `d ∣ R_p − R_q = q − p`
而 `0 < |q − p| < d`。

*引理 3.* 恰有一个 `R_p` 被 `d` 整除，且 `p ≠ d`、`R_p = d·x` 中 `x ≠ d`。
证明：若一个也没有，则四个余项全在 `{a,b,c}·{a,b,c}` 内，
`{a,b,c}` 构成三元陷阱，与引理 1 矛盾。若 `p = d`，同样得到
`R_a, R_b, R_c ∈ {a,b,c}²`，再用引理 1。若 `R_p = d²`，它是最大乘积，
故 `p = a`，于是 `R_d = d² − (d−a) = d(d−1) + a > c²`，迫使 `R_d ∈ d·S`，
与“恰有一个”矛盾。

*主证明.* 按 `p` 分类，每类用一次“余项不能含自己的下标”和一次大小比较。

- `p = a`。`R_a = dx`，`x ∈ {b,c}`。若 `x = b`，则
  `R_c = a + db − c` 不含 `c`、`d`，故 `R_c ≤ b²`，即 `d < b + c/b`；
  与 `d ≥ c + 2` 合并得 `c(b−1) < b² − 2b`，即 `c < b`，矛盾。
  若 `x = c`，则 `R_d = d(c−1) + a ≥ (c+2)(c−1) + a > c²`，
  迫使 `d ∣ R_d`，与唯一性矛盾。
- `p = b`。`R_b = dx`，`x ∈ {a,c}`。若 `x = c`，则
  `R_c = c(d−1) + b ≤ b²`，得 `d ≤ b`，矛盾。若 `x = a`，则 `R_b = ad`，
  于是：
  - `R_c` 不含 `c, d`，故 `R_c ∈ {a², ab, b²}`；而
    `R_c − ab = a(d−b) − (c−b) > 0`（因 `d ≥ c+2`、`a ≥ 3`），故 `R_c = b²`。
  - 因而 `R_a = R_c + (c−a) = b² + c − a`；又
    `bc − R_a = (b−1)(c−b) − (b−a) > 0`，故 `b² < R_a < bc`。
  - 但 `R_a` 不含 `a, d`，只能取 `b², bc, c²`，矛盾。
- `p = c`。`R_c = dx`，`x ∈ {a,b}`。若 `x = a`，则
  `R_b ∈ {a², ac, c²}`，前两种给 `d < a`、`d < c`，第三种给
  `R_a = c² + (b − a) > c²`，矛盾。若 `x = b`，则 `R_b ∈ {a², ac, c²}`：
  `a²` 给 `d ≤ a`；`ac` 要求 `b ∣ c(a−1)`，但 `b` 素数且
  `b ∤ c`、`b ∤ (a−1)`；`c²` 给 `b ∣ c−1`，写 `c = kb+1` 后同样得出
  `R_a = c² + (b − a) > c²`。三者也均矛盾。

三类穷尽，引理得证。这个结论只排除一种四元素的小规模障碍：它说明
“每一步都合法却永远到不了双素数”不能由四个素数的封闭集实现，**不**说明
偏导链一定能走到双素数，也不涉及 `N` 是否本来就有哥德巴赫表示。
本结果纯纸笔，未写 Lean；搜索验证只用于定向，不作为证明。

## 纸笔结果：二阶混合导子的固定和判据

**边际有损的具体样本.** 取 `N = 46`。甲批 `3+43`、`21+25`，乙批 `7+39`、`11+35`：
两批的每一端分别都是两素数、两半素数，两端奇、互素、和为 46，但甲有两个有序
双素数表示、乙没有。联合生成式

    P_甲 = 2uv + 2u²v²,   P_乙 = 2uv² + 2u²v,   P_甲 − P_乙 = 2uv(1−u)(1−v)

在 `u = 1` 或 `v = 1` 处归零：被抹掉的是**配对关系**，不是某一边的精度。
本例只判定“取边际”有损，不冒充完整整数纤维，也不宣称所有筛法失效。

**混合项.** 令 `E_u = u∂_u`、`E_v = v∂_v`。在两端次数都属于 `{1,2}` 的窗口内

    [uv]P = ((2 − E_u)(2 − E_v)P)(1,1),

右端总质量与两个单端导子都只用边际，唯一需要联合数据的项是 `(E_uE_vP)(1,1)`；
上例中甲为 10、乙为 8，差 2 恰是有序双素数表示数之差。它指出缺的是哪个数，
但仍是“读数”，不是“为何为正”。

**一阶障碍.** 左右各一套素数变量 `X_ℓ, Y_ℓ`，`X_{ab} = X_aX_b`（右同），
`V_N = span{X_aY_b : a + b = N}`。任一保持该多项式代数的导子满足乘积法则
`D(X_aY_b) = D(X_a)Y_b + X_aD(Y_b)`。若像中出现双素数单项式 `X_uY_v`：
左端给 `X_u | D(X_a)Y_b`，故 `b = v`；右端给 `a = u`；再由 `u + v = a + b = N`
得两端都相等。**故一阶导子不能把非双素数分解搬到双素数分解**，与权重无关。
（上次的“路径”能走通，是因为偏导之后另做了“补回 `N`”的加法投影。
一般多项式系数不妨碍结论：和条件迫使系数下标等于求导下标，作用退化为恒等。）

**二阶正例.** `N = 28 = 13 + 3·5`，`L = X_23 ∂_{X_13}∂_{Y_3}` 把 `13+15` 送到 `23+5`，
且 `L(V_28) ⊆ V_28` 无需事后投影：非零输入须 `a = 13i`、`b = 3j`、`13i + 3j = 28`，
正整数解唯一 `(i,j) = (1,5)`；`23 = 13 + (3−1)·5` 先于素性检验定义。

**判据.** `p ≠ q` 素数，`r` 素数（允许 `r = q`），`N = p + qr`，`h = N − r`，
`L = X_h ∂_{X_p}∂_{Y_q}`。

1. `L(V_N) ⊆ V_N` 当且仅当 `r ≤ p`。证明：能被 `L` 打中的输入恰为
   `(pi, qj)`，其中 `i = 1 + qt`、`j = r − pt`（`t ≥ 0`，`j > 0`）；
   输出为 `(hi, j)`，和为 `N` 当且仅当 `j = ri`，即 `t = 0`。可行的 `t`
   集合是 `{0, 1, …, ⌊(r−1)/p⌋}`，为 `{0}` 当且仅当 `r ≤ p`。
   `r = q` 时 `∂_{Y_q}Y_{q²} = 2Y_q`，系数 `2` 必须保留。
2. 若 `r > p` 且 `p ∤ h`，则不存在总阶 `≤ 2`、多项式系数、不做事后投影的
   线性微分算子 `D` 同时满足 `D(V_N) ⊆ V_N` 与 `D(X_pY_{qr}) = c·X_hY_r`
   （`c ≠ 0`）。证明：
   - 比值检查。把 `D` 的每一项写成 `X_αY_β·∂_{X_m}∂_{Y_n}`（或更低阶），
     作用于 `(p, qr)` 后出现 `X_hY_r` 要求 `αp/m = h`、`βqr/n = r`。
     由 `p ∤ h` 得 `m = p`、`α = h`；由 `m, n` 为素数得 `β = 1`、`n = q`。
     低阶项无解：零阶要求右下标乘子 `1/q`，左偏一阶要求 `qr = r`，
     右偏一阶要求 `p = h`。故 `D = cL + D'`，`c ≠ 0`，且 `D'` 在 `(p, qr)`
     处不给 `X_hY_r` 贡献。
   - 第二输入 `(p(1+q), q(r−p)) ∈ V_N`（`r > p` 保证为正）。`L` 把它送到
     `(h(1+q), r−p)`，其和 `= qN ≠ N`，系数
     `v_p(p(1+q))·v_q(q(r−p)) ≥ 1`。同一比值检查表明除 `L` 外没有项能产生
     这个单项式，故泄漏无法被抵消，`D(V_N) ⊄ V_N`，矛盾。

于是“二阶算子既维持整条固定和纤维、又实现指定转移”的充要条件就是 `r ≤ p`，
恰好是 `L` 自身可行的范围；`r > p` 时的所谓转移只能靠额外的加法投影。
这**没有**证明 `h = N − r` 是素数，也没有把判据升到三阶。
未决的 `p ∣ h` 情形对哥德巴赫目标可以放下：`h = p + (q−1)r > p`，故此时 `h`
必为合数，本来就不是素数端。

## 纸笔结果：固定和树上的守恒律与边界恒等式

**树.** 从 `(1,1)` 出发，节点 `(a,b)`（互素正整数对）长两个子节点 `(a, a+b)`、
`(a+b, b)`；反向只需从较大数减去较小数（Stern–Brocot），故每个有序互素对恰出现
一次。节点和 `a+b` 沿路径严格递增。树先于任何素性判断定义，只用通常加法。

**守恒律.** 取实值乘法对数 `ℓ`（`ℓ(xy)=ℓ(x)+ℓ(y)`），`D(n)=nℓ(n)`。令
`m(a,b)=1/(ab)`，`J(a,b)=ℓ(a)−ℓ(b)`。则
`1/(aN)+1/(Nb) = 1/(ab)`，`J(a,N)+J(N,b)=J(a,b)`（`N=a+b`）。
按概率 `b/N`、`a/N` 走左右子节点时，`M=J/m` 是鞅：
`(b/N)M(a,N)+(a/N)M(N,b)=M(a,b)`。结点到达概率恰为 `m(a,b)=1/(ab)`
（对 `(1,1)` 归纳：`m(a,N)=m(a,b)·b/N`），这解释了为什么下面边界增量不带权。

**方差恒等式.** 两子节点 `M` 值之差为 `N[D(a)+D(b)−D(N)]`，两点分布方差为
两概率之积乘差的平方，故

    m(a,b)·Var(M_next | a,b) = (D(a)+D(b)−D(N))².

它给“导子对加法不配平”一个独立含义：恰是分叉产生的能量；即使没有任何素数表示
也成立。

**边界恒等式.** 沿每条路径在 `a+b` 首次 `≥ H` 时停，`B_ℓ(H)=E[M²_τ]`。停点集为
`{a,b < H ≤ a+b, (a,b)=1}`。阈值从 `N` 升到 `N+1` 时，只有恰好落在 `a+b=N` 的
节点再分叉一次，故

    B_ℓ(N+1) − B_ℓ(N) = Σ_{a+b=N, (a,b)=1} (D(a)+D(b)−D(N))².

数值核对（`N=6, ℓ=v_2`）：`B(6)=276`、`B(7)=348`，差 `72 = 2·6²` ✓。
这一层只覆盖互素对；双素数表示中被漏掉的唯一形式是 `N=2p` 的对角项。

**极化与检验.** 取两套权重 `ℓ_j = Σ_p c_{j,p} v_p`，`Φ_j = D_j(a)+D_j(b)−D_j(N)`。
由上式，`Σ Φ₁Φ₂ = ½[ΔB_{ℓ₁+ℓ₂} − ΔB_{ℓ₁} − ΔB_{ℓ₂}]`：混合和恰是两个边界增量之差。
单个 `p` 内部没有交叉项（`a,b,N` 两两互素，故至多一个被 `p` 整除，
`Φ_p² = a²v_p(a)² + b²v_p(b)² + N²v_p(N)²` 全是单端量）；跨素数项存活。
`p,q ∤ N` 时展开得

    Σ_{a+b=N, (a,b)=1} Φ_pΦ_q = 2Σ a²v_p(a)v_q(a) + 2Σ ab·v_p(a)v_q(b),

第二类是真正左右交叉的项（`p | a, q | b`，或对称），第一类是同端内两个不同
素数坐标的乘积。

**检验结果（修正后，正反两面）.** 前一稿说“层和不含素数分布信息”是错的；
事实更强。

*正面：完整极化矩阵读出每个大素数互补端的全部赋值.* 取素数 `q` 满足
`N/2 < q < N`。则 `q ∤ N`，且 `1, …, N−1` 中唯一的 `q` 的倍数是 `q` 自身，
故 `Φ_q` 只在 `(q, N−q)` 与 `(N−q, q)` 两对上非零，值都是 `q`；两对自动互素。
于是对每个素数 `p ≠ q`、`p ∤ N`，

    G_{pq} = 2q(N−q)·v_p(N−q).

又 `q > N−q`、`gcd(N−q, N) = 1`，所以 `p = q` 与 `p | N` 的坐标本来为零：
公式给出 `N−q` 的**全部**赋值，从而给出 `Ω(N−q)`，也就逐个辨认出非对角
双素数表示 `(N−q, q)`。例：`N = 22, q = 19` 给 `G_{3,19} = 114 = 2·19·3·1`；
`q = 7` 不适用（`≤ N/2`，`v_7` 在两对以上非零，列不再是两点的和）。
单个权重确实能隔离一个双素数对：`ℓ = v_19` 在 `N = 22` 层只选中 `3+19`
及其交换——但这是靠“一端等于大素数 `q`”，另一端是否为素数仍要由列公式另判。

*负面：读出这些列仍然只是读取赋值.* `G` 的定义是层和，抵消成两对是**事后**
用 `q` 的算术得到的；鞅恒等式与边界守恒律没有独立地迫使任何一列满足
`Ω(N−q) = 1`。正半定性只给 `|G_{pq}|² ≤ G_{pp}G_{qq}`，而真实矩阵比任意
半正定矩阵多出的正是上面的列公式，列公式本身就是在读因式分解。

对角表示 `N = 2p` 单列：该对 `(p,p)` 不在互素层内，上面的列公式不覆盖它。

**收窄后的否定.** 正确的说法不是“列判据不能由任何公理推出”，而是：

- 精确的列判据要写准求和范围。对素数 `q ∈ (N/2, N)`，令
  `C_q(N) = (1/(2q(N−q)))·Σ_{p 素, p∤N, p≠q} G_{pq}(N)`，则 `C_q(N) = Ω(N−q)`。
  被排除项不能省略：`G_{qq} = 2q²`；`p | N` 时 `G_{pq} = −2qN·v_p(N)`，
  矩阵元本身不为零。等价表述是：`N` 有哥德巴赫表示当且仅当 `N/2` 是素数，
  或某个上述 `q` 使 `C_q(N) = 1`。等价只说明列判据足以推出哥德巴赫，
  **不**说明它不能由某组公理推出。
- 抽象鞅规则不够，理由是反模型：保留原树、原分支概率、原停点；父值为 `M`、
  左右概率为 `s,t` 时，令两个子值为 `M+tu`、`M−su`，任意 `u` 都保持条件均值。
  在指定层 `a+b=N` 取 `u=0`，则守恒律、极化公式、边界望远镜全部成立，
  而该层增量恒为零。该模型不保 `ℓ_p = v_p` 的算术解释，故不否定完整形式导数路线。
- 层间并非无耦合：真实配平缺陷 `Φ_D(a,b) = D(a)+D(b)−D(a+b)` 满足
  `Φ_D(a,b) + Φ_D(a+b,c) = Φ_D(b,c) + Φ_D(a,b+c)`（逐项抵消）。
- “其余输入只能来自筛法”同样未证明。

**结论.** 完整极化矩阵保留了辨认双素数表示所需的信息；一般鞅守恒律不足以迫使
这种表示存在；加入真实赋值和乘积法则后，本实验没有得到正性，也没有证明正性
不可推出。缺失的是对真实算术取值的约束。

## 真实赋值的跨层下界

**支撑条件.** 偶数 `M` 的互素层里两个加数都是奇数。故若 `p > M/3` 为奇素数且
`p ∤ M`，`1, …, M−1` 中的奇数倍只有 `p`（`2p` 是偶数，`3p > M`）。于是 `Φ_p`
只在 `(p, M−p)`、`(M−p, p)` 两对上非零，值均为 `p`。

**匹配矩阵.** 对固定 `h`，取
`P = {奇素数 p : N/3 < p < N−2h, p ∤ N(N−h)(N−2h)}`（对三个层都满足上述支撑条件）。
在 `P` 上定义 `A_M`：对角为零，非对角取 `G_{pq}(M)/(2pq)`。由支撑条件，
`A_M(p,q) = 1` 当且仅当 `p+q = M`，其余为零；每行至多一个 1。

**逐项不等式.**

    A_{N−h} · A_{N−2h} · A_{N−h}  ≤  A_N.

证明：左边在第 `p` 行若非零，三次匹配依次把它送到
`p ↦ N−h−p ↦ p−h ↦ N−p`，每一步都要求终点在 `P` 内且匹配成立；
路径唯一（中间点被两端唯一确定），故左边每项是 0 或 1，且非零时 `p+(N−p)=N`，
落在右边的 1 上。左边不需要读 `G(N)`。例：`N = 50, h = 2`，48 层有 `19+29`、
`17+31`，46 层有 `29+17`，链 `19→29→17→31` 给出 50 层的 `19+31`。

**两个当场可得的限制.**

- `h = 2` 不普适：若四个节点都 `> 3`，`p` 与 `p−2` 同为素数迫使 `p ≡ 1 (mod 3)`，
  `N−p` 与 `N−p−2` 同理，故只能命中 `N ≡ 2 (mod 3)`。
- 覆盖界：中间层有 `m` 条边、外层在 `P` 上有 `u` 个未匹配顶点，则至少产生
  `max(0, m−u)` 条目标边（一个未匹配顶点至多破坏中间层一条边）。此界可能为零。

**未决问题.** 固定 `N`、允许 `h` 变化时，能否只用目标层之前的数据证明匹配重叠
（即各 `h` 的未匹配端点不能同时按最坏方式排列），从而对某个明确的 `N` 族给出
严格正下界；验收只允许用目标层之前的数据，从已知的 `N = p+q` 倒挑 `h` 不算。
目前已得的是固定 `N`、固定 `h` 的跨层下界，尚未证明它对所有偶数非零。

## 许可

CC0 1.0 Universal，见仓库根 `License.md`。
