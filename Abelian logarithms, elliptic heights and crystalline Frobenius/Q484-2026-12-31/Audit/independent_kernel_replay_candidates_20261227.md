# Q484远端独立kernel replay候选清单

更新时间：2026-12-27 UTC

本清单只整理本地记录中已有严格编译/回执、但尚未取得独立内核回放证据的候选。所有Lean命令必须在GCE02执行。本机不运行Lean，不把旧回执当作回放结果。

## 优先候选

### 1. N47

- 记录：`work/audit/F47.md`、`work/audit/N47strict.md`
- 已有回执：`TraceActual`、`TraceTopology`，均记录退出0/True；回执摘要`6020df5d`、`37f92d40`。
- 直接前驱：同一椭圆曲线实例、`hd`自同态秩上界、Weil/complement/changeCoords/dim输入。
- 回放前检查：确认同一曲线与迹核实例，核对`hd`和N48输入一致，确认导入入口及完整依赖闭包。
- 回放产物：单文件RC、`.olean`、`#print axioms`、联合导入、独立内核日志及哈希。
- 风险：当前记录明确指出实际实例与`hd`仍是数学接合缺口，未满足时不得回放后接回。

### 2. N48

- 记录：`work/audit/F47.md`
- 已有回执：`DescentActual`、`NormActual`、`DescentJoin`，摘要`1d4e0c0a`、`e4ee56ef`、`7f45dfc7`。
- 直接前驱：五次域、局部映射、点与迹核识别必须在同一次调用中一致。
- 回放前检查：核对`normKernel_unitSupport_actual`的嵌入、域自同态、局部扩张次数5及实际五次域实例。
- 回放产物：同N47。
- 风险：旧表对范数像的描述需更新，参数一致性尚未由真实权威树证明。

### 3. N50

- 记录：`work/audit/F47.md`
- 已有回执：`Appendix25/Actual`、`ScalePass`、`PlaneExists484`，摘要`0226bc32`、`e99c7066`、`b0d29580`。
- 直接前驱：`n7PositiveExtension`、`ATG58Boundary71Plane25`、`SJPlaneN7`实例及同版下游调用。
- 回放前检查：沿`Actual`最短路线核对附录定义、谱点、平面导入和下游接合。
- 回放产物：同N47。
- 风险：F批未提供单独原文覆盖验收，回放通过不自动等于正文接回。

## 暂不列为已通过候选

- `B09`仅有待回放记录，尚未取得严格通过回执，保持pending。
- `N51`缺Perimeter/Conclusion/Raw单列回执，不满足优先候选条件。
- `N18–N22`的F批交接存在实际几何输入缺口，先补前驱再安排回放。

## 远端执行模板

1. 在GCE02权威树核对源码、工具链、依赖锁和冻结版本哈希。
2. 独立隔离目录运行单文件编译并生成`.olean`。
3. 执行直接下游调用与联合导入。
4. 运行`#print axioms`及独立kernel replay，保存开始/结束UTC、RC、日志SHA-256。
5. 由唯一写端审核签收。任何前驱不一致时标记待核，禁止接回或增加覆盖率。
