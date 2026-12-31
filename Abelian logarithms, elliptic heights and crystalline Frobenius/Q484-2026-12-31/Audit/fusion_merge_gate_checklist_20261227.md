# Q484 Fusion合并闸门逐项检查表

只读审计表，未修改正式树、账本或唯一写端。任何一项缺证据都保持“待核”。

## 通用闸门

- [ ] 候选属于冻结版本，记录版本标识与清单SHA256。
- [ ] `paper_source`、原文位置、完整目标命题、量词、参数范围和等号条件已回填。
- [ ] 源码绝对路径、`source_sha256`已回读。
- [ ] 依赖闭包、版本和每项依赖哈希已回读。
- [ ] `frozen_types`、共同见证和参数实例化记录齐全。
- [ ] 严格验算命令、主机、UTC起止和RC=0回执齐全。
- [ ] `.olean`及result/receipt哈希已回读。
- [ ] 直接下游调用已实际执行并有回执。
- [ ] 状态完整经过`finish -> pending_review -> review -> reconnect`。
- [ ] 唯一writer身份、lease、写锁释放和review签收已核实。
- [ ] 公理审计、外引条件审计、独立kernel replay和clean rebuild均完成。
- [ ] 仅在全部勾选后标记“可接合”，否则保持“待核”。

## N50（29项）

- 当前状态：`ready_for_unique_writer_review`，不计正式覆盖。GCE02最新回读未补齐逐项三元哈希，严格覆盖仍为9/88。
- 已知环境证据：冻结环境`ecf08c09…`、Lean可执行文件`db7f5590…`、外引审计包`99c5713c…`。这些不能替代逐项验收。
- [ ] GCE02回读每项`.olean`SHA、严格RC、receipt SHA。
- [ ] 逐项paper-source和精确target crosswalk已从冻结JSON回读。
- [ ] 每项source/olean/result哈希齐全。
- [ ] 每项直接下游、父链签收和reconnect齐全。
- [ ] 29项逐项审计完成后，才能更新覆盖率。
- 下一闸门：补齐逐项crosswalk、直接下游、parent-chain review/reconnect、`#print axioms`、独立kernel replay和clean rebuild。

## B09

- 候选源码：`/mnt/q248/q484-isolated-full-20261219/nero14/experiment/quad18/w1/A/out/inbox/B09/a10d262893309940cce2ce4dbc49abde5b5adfb3a9309d1fbf04efc0a129f422.lean`
- 当前状态：已有候选源稿及路径，仍待核，未计正式覆盖。
- [ ] `paper_source`已回填。
- [ ] source、olean、receipt/result哈希已回读。
- [ ] writer身份、账本回读和直接下游回执齐全。
- [ ] 联合导入、公理/外引审计、独立kernel replay和clean rebuild完成。
- 下一闸门：由唯一写端以冻结版本重验该源稿，补齐直接下游和完整review链后才可接合。

## C19-Gap

- artifact SHA256：`8ac5685d7236a10ec409a3570578eacb72886cc1330011f7878e0f6db88b8019`
- 冻结版本：`ecf08c09b4336e366eef3e5fb8ea7e98883495af271f839cffa923337dd9f6f8`
- 上游依赖：`columnJointRows_strictAB`及其olean闭包。
- 直接下游顺序：先C19-Inc三倍预算接合，再C19-Rank/Exponent分支。
- 当前状态：候选任务已固定，但GCE02最新只读回读因DNS解析失败未取得实时账本，仍待核。
- [ ] GCE02账本确认无active lease后才可claim。
- [ ] 上游source/olean/dependency哈希已回读。
- [ ] C19-Inc和C19-Rank/Exponent两个下游均有RC=0回执。
- [ ] 唯一writer review、reconnect、公理审计、kernel replay和clean rebuild完成。
- 下一闸门：先恢复GCE02只读连接并核无active lease，再回读上游闭包哈希与C19-Inc/C19-Rank/Exponent实际RC=0回执。

## GeometricAssembly.toSources

- 当前状态：部分覆盖候选，未计入9/88之外的严格分子。
- 已核对：`toSources`结构及`fw_baseDim`共同见证。
- [ ] 从GCE02读取`fw_components`完整声明、证明、量词和外引条件。
- [ ] 核对`GeometricSources`、`TorsionConcrete`冻结版本哈希、单文件编译、直接下游和唯一writer签收。
- [ ] 完成公理/外引审计、独立kernel replay和clean rebuild。
- 下一闸门：GCE02当前回读因DNS失败未完成，恢复连接后先补上述字段，再判断是否可接合。

## 当前判定

- N50：待核。
- B09：待核。
- C19-Gap：待核，首先需要确认GCE02无active lease。
