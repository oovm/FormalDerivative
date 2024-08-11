/-
根模块：考拉兹实验包，单向依赖核心包 `formalDerivative`。

模块按层组织：`Word` 建立分支词的组合数据（前缀和、加一重数权、迭代与实现谓词），
`Marked` 在带标记的仿射表达上读出两种形式导数，`Realization` 证明每个正指数词恰好
由一个奇剩余类实现，`Descent` 给出整类下降判据。
-/
import FormalDerivativeCollatz.Word
import FormalDerivativeCollatz.Marked
import FormalDerivativeCollatz.Realization
import FormalDerivativeCollatz.Descent
