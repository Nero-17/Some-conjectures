# Q484 NeroLean任务表

- 任务：Q484全文Lean形式化接管与终验
- 本轮开始：2026-12-20 17:31 UTC（接管时刻）
- 交接不重置时限。按原项目2026-12-15 03:01:16 UTC起算，48小时截止为2026-12-17 03:01:16 UTC，已逾期。终验时间另计入实际墙钟。
- FRS：80.35，已进入第二阶段。核心声明与共享见证沿用交接冻结版本。
- 指定GCE：q248-r077-ondemand-02 /mnt/q248/q484-isolated-full-20261219/Q484Lean
- 当前入口：q484-accept1712，full.rc=0，joint.rc=0，auditbuild.rc=0（历史回执，需本轮回读）
- 本轮硬验收：完整构建、联合导入、公理与外引审计、原文逐项覆盖、独立内核回放。

## 已派发

- 10位组长，分别负责首错/高度、挠点外引、几何与附录、N1-N3、N4-N7、12.1-12.4、12.5-12.9、U1-U16、U17-U31、最终审计。
- 每组9名Light执行员，共90名执行员。创建时统一model=gpt-6.3-astra、reasoning_effort=low、fork_turns=none。
- 首批任务已具体登记，等待GCE真实回执后接续。

## 当前实证

- GCE02于17:48 UTC可读，主机Mizu，64 vCPU，约503 GiB内存。
- 当前Q484源码含Q484/CMGrid25/ModelAction.lean与ModelActualAction.lean，未在该树中检出字面符号ModelDivisibleAction、HeightJointField或HeightSilvermanGeometric。需以grep无匹配和对应替代接口作为核查结果，不能臆造修复。
- q484-accept1712历史完整构建日志显示Build completed successfully (67148 jobs)，joint.rc=0，auditbuild.rc=0。此为历史回执，尚未替代本轮独立回读。
- coverage484strict/accept1612.tsv登记88项义务，当前多数N/U项strict count为0，U25/U26为1。全文完成率不能用模块构建数替代。

## 主要缺口

- ModelDivisibleAction等用户点名符号与当前树命名不一致，需要确认是否为旧交接别名或应新增适配层。
- N1-N7、12节、U1-U31的真实前提接回和逐项覆盖尚未完成。
- 外引Refs25、TorsionGlobal、TorsionClosed、几何/附录共同见证和独立内核回放需本轮实查。

## 状态约定

所有Lean编译、回放和构建只在GCE隔离副本执行。本机只编辑、同步、读取日志。没有真实退出码和日志的任务保持“未核实”。
