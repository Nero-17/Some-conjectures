
## 2026-12-30补充：N49RawMinRows来源与当前可接合范围

历史源码已核对：`N49RawMinRows_5cbf1f9a2225e30d.lean` SHA256=`5cbf1f9a2225e30dc931c04bdd49bb65b3dec69d5b54a333a73f349b88a7c270`，备份当前版`N49RawMinRows.lean` SHA256=`1c2a0b0e5a0af07014777ee86f337e332140bcc6b0855d0eaf639df165f516f1`。定理给出N49最小行线性无关与张成空间相等。

`Compression/FullStation.lean`的`full_grid_station`可把U5索引`t : Fin(m*s) × Bool`拆成`r=((finProdFinEquiv (m:=m)(n:=s)).symm t.1).2.val`，并提供`full_translation_rank`的`w,u`界。`FullStation`和`N49RawMinRows`目前没有同一参数实例、同一sigma/τ、同一站序和同一行集合的连接。可采纳的最小桥接仍需显式给出

`rowToT : N49Row → Fin(m*s) × Bool`

及其满射/计数、`a,w`的具体取值、`digits`与`waveBit`等式、权重和σ保持、空站分支和读出误差投影。

## 2026-12-31 GCE02候选接口回读

GCE02的`public-snapshot-1229/remote/Drafts/Working`中已找到四个此前未定位到的U5候选接口和一个N49选择接口：

- `Q484.Shift.u5FullLabelCard`，源码SHA256=`1866faafe5c15a175886894d297e252c8a0077d70d75d441a79fb9609432ea5f`，给出标签基数与总标签空间计数。
- `Q484.Sampling.shiftU5MonomialCard`，源码SHA256=`b9c49825e63910565972153286039679970c885e8cedb2a017336e65d97a98b0`，给出`JetIndex`基数。
- `Q484.Sampling.shiftU5ProperCoords`，源码SHA256=`e618ef927a5af207b14aae615600725362bad80116ecb352d10b59579b76e1ae`，给出proper坐标和全空分支计数。
- `Q484.Sampling.shiftU5ScaleLog`，源码SHA256=`40f932e31b61adcf7bab9d8c9b9a117023af584d830845d0a02f469adc774905`，给出U5包络对数级增长。
- `Q484.Curve.n49JointEntrySelection`，源码SHA256=`7081e2e77907c995344e3bd02169fa03c8257876a707cfc7be8e552349b1ac07`，由全局单射选择构造矩阵并保持代数独立性。

这些候选接口缩小了U5计数和N49矩阵构造的缺口。它们仍未接入权威`Q484Lean`，也没有生产审核回执，不能计入严格覆盖率。剩余关键桥接仍是`rowToT`、逐行`digits/waveBit`、共同权重或σ见证、RawMinRows误差投影、空站与端点分支。

另一个候选文件`JMapBridgeN49SelectedFamilyDefect_620b000464d6a8f0.lean`（SHA256=`620b000464d6a8f011a5c7f5c754af41059af2c021eb4a9f6e8da2534946bb25`）已经把`n49JointEntrySelection`、`n49RawMinRows`和`n49SharedPlaneDimension`串成统一接口，得到共享子空间`W`及精确余维

`∑ j, Fintype.card (B j) * (a j - w j)`。

这把桥接缺口进一步缩小为具体实例化`B`和线性等价`e`，以及该余维与U5权重/σ代价、读出误差和端点分支的对应。该文件仍是候选，不能计入正式覆盖率。

## 2026-12-31 00:46–00:49 UTC｜U5候选接口补充

GCE02只读回读确认三项候选接口存在，但均未达到正式接回条件：

- `U5StationDirect169` SHA256 `5fef72b211bde217cd3a285ff4d25b3096b82ccb0bff9a4e57b5b3f37dcb2e38`，提供单站点秩缺陷上界。
- `U5StationRank169` SHA256 `b4f39dc2d44ef5f9c7ba3afa2a87b80dd22c1e6615d4dff8c404aca910409b1c`，提供站点秩与零维度分支。
- `U5ReadoutSplit172` SHA256 `b29a787835520229607fc80b1e534fc1eb07a547d1e206645688387e1bf48ac1`，提供物理见证、索引等价、频率嵌入和左逆条件。

三项审核均为`eligible=false`且缺`witnesses`。它们可作为N49→U5桥接的候选接口，暂不能计入正式覆盖或生产接回。

## 2026-12-31 00:50 UTC｜U5ActualBasisJoin接口

`U5ActualBasisJoin`源码SHA256 `23680f8bb9e5e4e835fcdab654587f446e2846a4acbdd0ed02ffaddbb17f7585`。该卡把U5的四类计数接口合并为一个精确基数恒等式，显式使用`S.index=m`、`m*S=N^(d^k)`、proper selection集合`P`及`p=(1+dL)^k-(dL)^k`。审核范围仍是`Author preparation only`，缺strict pass、physical `.olean`、strict receipt和verified consumer。

可作为N49→U5桥接的计数端，但尚缺把N49选择函数`select`、矩阵块`B,e`、缺陷子空间`W`与该U5产品基逐字段绑定的证明。

## 2026-12-31 00:55 UTC｜候选组合映射设计（纸面，不计正式覆盖）

U5侧可先固定以下等价链：

1. `properOptionIndex`把含空位的proper selection集合`P`等价到`(fullSelectionIndices ...)ᶜ`。
2. `properCollapsedIndex`和`collapsedEquiv`把proper selection与collapsed box索引对齐。
3. `properDegreeIndex`把`JetIndex d J`等价到有限维度受限多重指标。
4. `mappedIndex (targetEquiv N e) S`把`S`中的标签映射到`Λ=S.map(targetEquiv N e)`。
5. `u5RegisterBasisEquivalence`把U5物理索引空间与`U5ActualBasisJoin`的乘积基空间等价。

因此，N49桥接的可行接口应采用`U5RegisterBasisEquivalence`提供的物理索引作为目标集合，再用有限集合等价诱导自由模块线性等价，最后把`n49SelectedFamilyDefect`的`e`解释为该线性等价。仍需显式给出：

- N49的`select : (Σ j, Fin (w j) × Fin (a j)) ↪ S`如何经`mappedIndex`落到U5标签因子。
- 每个N49站点`j`对应U5乘积中的哪个因子，以及`w j,a j`与`d,k,L,J,J'`的具体值。
- `W`在U5物理空间中的共同保留子空间和其`σ/weight`见证。
- `n49RawMinRows`的逐行界如何转成`U5StationRank169`或`U5ActualSplit180`的rank界。

这条路线比直接猜`rowToT`更可靠，因为U5侧的索引等价已经有源码和固定哈希，当前缺口集中在N49选择与线性化，而不是U5基数重算。

### 逐字段冻结模板

- `E`：U5物理索引上的自由`L`模块，索引集合由`u5RegisterBasisEquivalence`左侧给出。
- `e`：先由`u5RegisterBasisEquivalence`得到有限索引等价，再诱导自由模块之间的线性等价。
- `J`：待冻结的N49站点类型，不能直接把`T`或`Fin k`当作站点，必须与论文中的站点量词逐项对应。
- `B j`：站点`j`的U5乘积纤维。
- `a j`：站点`j`的完整坐标维数。
- `w j`：`select`选出的代数独立行数，需由原文的实际行选择给出。
- `select`：从N49的`Σ j, Fin (w j) × Fin (a j)`到同一代数独立输入族的注入，之后经`mappedIndex`和U5物理索引等价落入U5产品空间。
- `W`：逐站span条件对应的共同保留子空间，必须与U5的`fullGridLeft/fullGridRight`或`u5RegisterJointResult`同一见证绑定。

在这些字段全部由论文实例填实以前，`n49SelectedFamilyDefect`只能作为泛化桥接定理，不能作为Q484主线接回。

## 2026-12-31 00:57 UTC｜独立接口复核

本地checkout没有`U5RegisterBasisEquivalence`、`n49SelectedFamilyDefect`或`mappedIndex`定义副本。可确认的远端接口是`targetEquiv N e`和`.toAddMonoidHom`，其中`e`应为坐标等价。N49→U5实例化必须提供坐标等价、源族`S`、目标运输、`mappedIndex`、`select`落入`allowedLabels`的证明，以及`select`与两种索引运输相容的交换证明。

决定性缺口仍是`select`函数及其目标类型。没有原文给出的站点量词、`w j/a j`具体值和共同保留子空间见证，不能把`n49SelectedFamilyDefect`或`U5RegisterBasisEquivalence`计入Q484正式覆盖。

## 2026-12-31 01:05 UTC｜N49/U5定义性字段清单

独立复核确认，现有StationGoal交接记录没有N49Row或U5专用站点映射。桥接必须补齐N49Row完整类型、站点索引及Fin(m*s)边界、U5站点枚举、Bool位编码、映射函数、单射/满射或唯一解码证明、共享预算与trace-data见证、下游调用位置和版本哈希。当前状态为candidate/pending，禁止正式接回。

## 2026-12-31 01:06 UTC｜line534最小桥接缺口

`roundScale`仅有预算上界，`roundFamily`把bits直接用于`2^bits`分母，`Arch/Bits`没有`smoothR`与`R_s,C₂`的对应。不能把上界替代精确`ceil(m·R_s^{C₂})`。必须冻结同实例关系及精确bits，或完成完整单调桥接并同步核对Round、height、D、D²见证。

## 2026-12-31 01:12 UTC｜N49→U5桥接字段合同

以下合同只描述实现所需的现有数学对象，不宣称这些对象已经存在。任何字段未从Q484原文、冻结接口或已核验源码取得前，保持`pending`。

| 字段 | 必须内容 | 验收证据 |
|---|---|---|
| `row_index` | N49行的有界索引，明确属于`Fin(m*s)`还是等价类型 | 原文量词与边界证明 |
| `row_target` | N49行对应的完整目标类型 | 源码声明或原文定义 |
| `u5_station` | U5站点枚举或构造值 | U5源码中的构造函数与哈希 |
| `u5_bit` | `Bool`或等价位对象及其数学含义 | 位编码定义和逆向解码 |
| `row_to_u5` | 从N49行到`(u5_station,u5_bit)`的函数 | 函数签名、定义域和输出类型 |
| `decode_left/right` | 映射的双向正确性 | 左逆、右逆或唯一性证明 |
| `select_image` | `select`确实落入`allowedLabels` | 逐元素成员证明 |
| `mappedIndex_compat` | 映射与`mappedIndex`及`targetEquiv`交换 | 可复核的交换等式 |
| `weight_witness` | N49逐行权重与U5共同权重的对应 | 同一实例的权重等式 |
| `defect_space` | N49的`W`对应U5共同保留子空间 | 子空间等价或线性同构 |
| `station_goal` | StationGoal的factorization、bounds、budget、trace-data见证 | 交接报告和版本哈希 |
| `downstream` | 至少一个真实U5下游调用 | 调用文件、提交哈希、严格回执 |

实现顺序固定为：先冻结`row_index/row_target`，再确定`u5_station/u5_bit`和`row_to_u5`，随后证明双向正确性与`select_image`，最后接入权重、缺陷子空间和StationGoal。任何顺序跳跃都会把未定义对象伪装成已接合证明，禁止进入正式Lean批次。

当前所有字段均标为`pending`，除`targetEquiv`、`mappedIndex`和U5侧索引等价候选已有源码定位外，其余没有足够证据。该合同用于恢复GCE02后的一次性实现和审计，不计正式覆盖率。

## 2026-12-31 01:38 UTC｜桥接路线更新

权威manifest中已记录四个可复用候选接口：`n49JointEntrySelection`、`n49SelectedFamilyDefect`、`n49EmbeddedJetCost`和`u5ReadError`。优先路线改为冻结一个具体`e : Fin(m*s) ≃ Fin m × Fin s`，补齐gap/change、weight/sigma、端点和空站见证，再把N49缺陷维数与U5读出成本对齐。

这条抽象路线可替代直接构造完整`rowMap`，但仍需权威树导入、源码哈希回读、严格审核和真实下游调用。当前仍为candidate/pending。
