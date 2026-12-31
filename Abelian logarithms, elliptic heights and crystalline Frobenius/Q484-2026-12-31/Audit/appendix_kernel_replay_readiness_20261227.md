# Q484附录Kernel Replay准备记录

## 范围

U25、U26、N50、N51四项。本文仅记录回放准入和证据缺口，不代表任何一项已通过终验。

## 统一准入清单

1. 冻结源码、`lean-toolchain`、`lakefile`、依赖锁及逐文件SHA-256。
2. 隔离目录中的单模块编译、直接下游导入和根文件联合导入均返回RC=0。
3. 记录`.olean`及日志SHA-256，保存实际命令、主机、UTC起止时间。
4. 执行独立kernel replay，并记录完整依赖闭包、`#print axioms`输出和外引清单。
5. 外引逐项写明出处、版本、定理号、适用条件、参数实例化和回执。
6. 通过唯一写端完成`review→release→reconnect`，核对writer、verifier、merger、租约和锁。
7. 从干净隔离目录重建，禁止借用旧构建产物作为通过依据。

## 当前状态

| 项目 | Kernel replay | 公理/外引 | Clean rebuild | Review-release-reconnect | 结论 |
|---|---|---|---|---|---|
| U25 | 未执行 | 未核 | 未执行 | 未核 | pending |
| U26 | 未执行 | 未核 | 未执行 | 未核 | pending |
| N50 | 未执行 | 未核 | 未执行 | 未核 | pending |
| N51 | 未执行 | 未核 | 未执行 | 未核 | pending |

## 阻塞证据

本轮未能进入GCE02远端目录。`gcloud compute ssh`在控制面出现`compute.googleapis.com`或`oauth2.googleapis.com`DNS解析失败，部分直连尝试返回SSH拒绝。因而没有新的远端RC、`.olean`、kernel replay、axiom输出或clean rebuild证据。未运行本机Lean，未修改正式源码、账本、租约或唯一写端。

## 恢复动作

恢复GCE02连通后，按U25→U26→N50→N51逐项执行隔离编译、直接下游、根导入、kernel replay、公理/外引审计和clean rebuild，最后再办理受控reconnect。任一环节缺证据时保持`pending`。
