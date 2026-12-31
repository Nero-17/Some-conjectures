# N49→U5增量映射核查

结论：缺口1和2未闭合。

已查文件：
- `EarlyN5FullBasisStation49.lean`，仅有基变换、站矩阵和秩重排。没有N49原文行号到U5站`t`的函数。
- `EarlyN5ShiftColumn49.lean`，仅给移位列的抽象`w,z,i,j`接口，没有U5站次或`waveBit`表。
- `ShiftU5Bits/rebuild1/ShiftU5Bits.lean`，定义`u5ReadTest`和`u5ReadError`。其中`e : Fin(m*s) ≃ Fin m × Fin s`，位读取为`y (e.symm ((e i).1,j))`，编码为`(retainedBitEquiv s).symm w`。这确定了同一`e`和digits编码规则，仍没有N49行r的有限表。
- `U5TerminalCount167.lean`，仅证明`(jetIndices d J \ jetIndices d (J-T)).card = choose...`及站次数上界。没有N49行到`jetIndices`元素的映射。

可确定映射：U5站参数使用`e.symm`，站内位使用`(e i).1`和`(e i).2`，digits使用`retainedBitEquiv`的逆映射。空站由Finset差集或空求和保留。

精确缺口：
1. 缺少N49每行r到`t=(station,bit)`的显式函数或有限表。
2. 缺少每行的z、`digits t z`和`waveBit`值。
3. 缺少N49行数与`jetIndices d J`或`U5TerminalCount167`参数J,T,d的对应关系。
4. 缺少同一sigma/τ与逐行权重w的联合见证。

准入判定：仅来源接口可复用，N49RawMinRows仍不能接入正式批次。
