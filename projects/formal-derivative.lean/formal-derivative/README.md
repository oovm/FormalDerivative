# formal-derivative

`import FormalDerivative` 引入形式 F₁ 的乘法对象、广义对数、幺半群代数上的权导子、Leibniz 律、迭代与高阶结构，以及加法关系、稳定理想和商导子。默认入口只包含陈述这些结构所需的模块。

基础定理、一般推论及算例从同级包 `FormalDerivativeElementary` 导入。卷积对数导数、Selberg 恒等式、截断求和、自由对数的 Laurent 实例和 Riemann–Roch 空间推论现由该包导出。具体权重与尚在迁移的函数域模块可按模块名显式导入。

## 构建

```powershell
lake build
```

`FormalDerivative/Checks/` 提供导入完整性与公理审计入口。

## 许可

CC0 1.0 Universal，见仓库根 `License.md`。
