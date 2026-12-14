/-
根模块：考拉兹实验包，单向依赖核心包 `formalDerivative`。

模块按层组织：`Word` 建立分支词的组合数据（前缀和、加一重数权、迭代与实现谓词），
`Marked` 在带标记的仿射表达上读出两种形式导数，`Realization` 证明每个正指数词恰好
由一个奇剩余类实现，`Descent` 给出整类下降判据，`Families` 交付一对结果：
可证明下降的分支族与任意久不下降的分支族。
-/
import FormalDerivativeCollatz.Word
import FormalDerivativeCollatz.Marked
import FormalDerivativeCollatz.Realization
import FormalDerivativeCollatz.Descent
import FormalDerivativeCollatz.Families
import FormalDerivativeCollatz.OddPacking
import FormalDerivativeCollatz.OrbitBudget
import FormalDerivativeCollatz.Escape
import FormalDerivativeCollatz.BranchBlock
import FormalDerivativeCollatz.BlockCount
import FormalDerivativeCollatz.RepeatCost
import FormalDerivativeCollatz.Shortcut
import FormalDerivativeCollatz.BranchMoment
import FormalDerivativeCollatz.ShortcutEnvelope
import FormalDerivativeCollatz.VisitCount
import FormalDerivativeCollatz.ReciprocalMass
import FormalDerivativeCollatz.OddClock
import FormalDerivativeCollatz.OddVisitSeries
