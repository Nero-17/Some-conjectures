# Q484 Clean-Rebuild Checklist（GitHub-free local records）

更新时间：2026-12-27 UTC  
用途：为Q484在授权GCE02上的最终干净重建、独立回放和恢复验收提供单一核对清单。本文只整理本地记录，不执行Lean、不连接远端、不修改正式账本或主树。

## 1. 权威范围与安全边界

- 项目：Q484
- 权威开发树：`/mnt/q248/q484-isolated-full-20261219/Q484Lean`
- 主机：`q248-r077-ondemand-02`
- 干净重建必须使用GCE02上的新隔离目录，不能复用旧`.lake`、旧`.olean`、旧回放目录或共享可写缓存。
- 正式树、唯一写入者、账本、租约和在途稿件先只读核对。未确认旧写端退出、锁释放和租约状态前，不得启动接合或重建。
- 本地工作区只保存清单、日志索引和哈希记录。Lean、Lake、内核回放和任何形式化执行只能在GCE02进行。

## 2. 冻结版本与输入指纹

在远端建立`manifest`，逐文件记录相对路径、字节数、SHA-256、来源目录和文件类型。至少包含：

- `Q484.lean`及全部项目源码
- `lean-toolchain`
- `lakefile.toml`或`lakefile.lean`
- `lake-manifest.json`
- 论文覆盖表、冻结声明、允许外引清单和本轮验收配置
- 直接输入模块及其源文件，例如当前记录中的`N1Boundary.lean`
- 已批准的严格验算策略、回执和依赖摘要

已知环境指纹，须在GCE02重新回读并逐项比对：

- Lean版本：`4.36.0`
- 配置版本哈希：`ecf08c09b4336e366eef3e5fb8ea7e98883495af271f839cffa923337dd9f6f8`
- Lean可执行文件SHA-256：`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`
- 已核依赖样例：`GramSchmidtOrtho.olean` SHA-256 `3040a7e057dc300668240e1cfad26d17a7e317f605a29645ee8494b3293ccea7`
- N1Boundary当前记录源哈希：`41b3ff182b3981ef28e1e4e5e7f8a7e12a20e6c22324bd05cb1b843501032127`
- Fusion基础设施记录哈希仅用于流程核对，不作为数学证明证据：
  - `bridge.py`: `7400aa9632fbaa2b0542439cfe0d7011fc187bcee500bfc9baf034e7649a743f`
  - `pool.py`: `4721c58ee7416ae662c6be2bb34592d81cc59ece12971833631781bd6a993c0c`
  - `lanes.py`: `cae4e049e2ea69e65a106c81d77a7b3d21b0fb437359bb19acdad3b4e41ee006`

若远端回读值与上述记录不一致，停止重建，保留差异清单并回到版本核对阶段。

## 3. 工具链与依赖锁核验

- 回读`lean-toolchain`全文及SHA-256。
- 回读`lakefile.toml`或`lakefile.lean`全文及SHA-256。
- 回读`lake-manifest.json`全文及SHA-256。
- 记录Mathlib、Batteries、Qq、Aesop、Plausible、ProofWidgets、ImportGraph、LeanSearchClient及标准库的版本、提交SHA和实际路径。
- 确认依赖闭包没有指向本机路径、旧项目路径、临时目录或未锁定版本。
- 记录`git rev-parse HEAD`、工作树状态和分支信息。若本地记录没有可用Git提交，使用冻结源码manifest作为版本锚点，不自行推断提交号。

## 4. 隔离目录与输出规则

建议远端目录：

```text
/mnt/q248/q484-clean-rebuild-<UTC>/source
/mnt/q248/q484-clean-rebuild-<UTC>/build
/mnt/q248/q484-clean-rebuild-<UTC>/logs
/mnt/q248/q484-clean-rebuild-<UTC>/receipts
/mnt/q248/q484-clean-rebuild-<UTC>/manifest
```

- `source`只放冻结源码和锁文件。
- `build`使用隔离的构建输出和缓存，不链接主树的可写缓存。
- `logs`保存stdout、stderr、命令文本、环境摘要和时间戳。
- `receipts`保存返回码、生成文件列表、`.olean`哈希、联合导入回执和审计结果。
- `manifest`保存源文件、依赖和产物哈希表。
- 每个阶段生成独立批次ID。禁止覆盖旧日志或复用旧批次目录。

## 5. 推荐执行顺序（远端）

1. 记录UTC开始时间、主机名、绝对目录、磁盘字节/inode、运行进程和唯一写入者状态。
2. 创建干净隔离目录并复制冻结源码。
3. 生成源文件manifest并回读核对数量、路径、字节数和SHA-256。
4. 核对工具链和依赖锁，确认版本一致。
5. 执行项目实际完整入口。优先使用项目规定的完整构建命令。若项目入口明确要求单文件，再使用对应的`lake env lean`命令。
6. 保存完整stdout/stderr，记录开始/结束UTC、返回码和日志SHA-256。
7. 收集所有生成的`.olean`及相关产物，记录相对路径、字节数和SHA-256。
8. 在同一冻结版本执行联合导入，保存入口、模块清单、返回码和日志哈希。
9. 执行公理与外引审计，逐项记录实际公理集合、外引版本、适用条件和参数代入。
10. 在独立回放目录执行完整内核回放。R0–R3只能算辅助回放。只有R4整包回放可进入最终闸门。
11. 完成干净恢复构建。恢复构建必须从已核验源码及锁定依赖重新取得，不借用旧工作目录或旧编译产物。
12. 结束时回读所有回执、锁状态、进程状态和磁盘占用，确认没有遗留写端或后台任务。

## 6. 每批强制证据字段

每个构建、联合导入、审计、回放和恢复批次都必须记录：

`batch_id | host | utc_start | utc_end | command | source_commit_or_manifest | toolchain | lake_lock_sha256 | input_manifest_sha256 | modules | return_code | olean_paths | olean_sha256 | stdout_sha256 | stderr_sha256 | axioms | external_assumptions | skipped_items | replay_scope`

字段缺失时标记为“待核”，不能以历史回执或批次登记代替。

## 7. 失败处理与恢复

- 任一版本、依赖、哈希、写权限、锁、磁盘或进程核验失败，立即停止后续写入，保留现场。
- Lean失败保留首错、完整日志、源码SHA、命令和返回码。只修复隔离副本，修复稿使用新的源SHA和新的批次ID。
- 依赖漂移时不得继续复用旧`.olean`。重建依赖闭包后重新执行受影响批次。
- 发现旧FastStream、旧merger或未知后台进程时，只读记录PID、父进程、工作目录、锁和租约。未经确认不得终止。
- 磁盘达到风险阈值时停止大型复制和批量创建。只清理已证明可再生成、无租约、无独有源码或证据的内容，并记录清理前后字节、inode和释放量。
- 远端不可达时不把未执行的命令写成回执。记录故障时间、错误文本、已尝试恢复路径和剩余缺口，待连接恢复后从版本核验阶段继续。
- 任何失败批次不得覆盖成功批次。历史`q484-accept1712`及旧回放只能作为背景，不能替代本轮同版证据。

## 8. 最终放行条件

只有以下条件全部满足，才可将干净重建标记为通过：

- 88项原文义务逐项有paper_source、target、deps、acceptance、unique_writer、source_sha256和proof_receipt。
- 同版完整构建退出0，日志和产物哈希齐全。
- 全项目联合导入退出0。
- 公理与外引审计逐项完成。
- R4独立内核回放在干净环境退出0，覆盖范围完整。
- 从冻结源码和锁定依赖完成干净恢复构建。
- 账本、唯一写入者、租约和锁状态回读一致。
- 所有命令、时间、主机、版本、哈希、失败和恢复动作可独立复核。

当前本地记录显示严格覆盖为9/88，六个终验闸门为0/6。该状态不能改写为全文完成，直到上述证据链补齐。

