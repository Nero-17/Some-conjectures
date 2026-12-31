# Q484 line534 N49→U5纸面桥接规格

状态：paper-only proposal，未批准，未编译，未写入远端权威树。

## 已有可复用接口

- `Q484.Smooth.RankBudget.rankBudget`
- `Q484.Smooth.CorrectionRound.corrected_entryApprox_diag_round`
- `Q484.Smooth.ResidualBound.residual_entry_bound`
- `Q484.Smooth.StationCost.stationCost_le`
- `Q484.Smooth.WaveTransfer.wave_rank_transfer`
- `Q484.Smooth.WaveRank.waveRank`
- N49侧的`n49JointFiberQuotientBudget`、`n49VaryingFactorFiber`和`n49ProjectionBudget`

## 需要新增的纸面对象

设`N49Row`为N49实际保留行的有限类型，设`U5Terminal := Fin (m₀*s₀) × Bool`。需要冻结

`rowMap : N49Row → U5Terminal`

以及以下性质：

1. `rowMap`与N49的`e`、`index`、`order`和`z`参数一致。
2. 第二坐标与`waveBit`一致，第一坐标与`finProdFinEquiv (m₀,s₀)`一致。
3. `digits`由同一`d : Fin k → ℤ`经`digitLetters m₂ d`生成。
4. `rowMap`的像与`waveIndices x`的索引集合相容，给出有限纤维大小或双射。
5. N49的加权缺块成本
   `∑ j, s j * (a j - min (a j) (m*n))`
   推出`waveRank`需要的秩增量界，不能直接把两者定义为同一数。
6. 空站分支、端点、`σ`、`weight`、`hs`、`hb`和共同`D/D²`见证使用同一manifest实例。

## 目标桥接命题的形状

给定line534共同manifest、N49纤维预算、U5数字字母见证、端点和每行误差秩界，证明：

- `rowMap`可用于`wave_rank_transfer`，
- N49缺块成本控制`waveIndices x`对应的秩损失，
- `corrected_entryApprox_diag_round`与`residual_entry_bound`给出同一`entryApprox`目标，
- `rankBudget`和`stationCost_le`共同推出line534最终误差界。

## 当前缺口

- 原文或现有源码中尚未找到`rowMap`的具体定义。
- 尚未找到唯一的line534参数实例及`instance_hash`。
- U5Bits仍为HOLD，U3仍为rollback_only。
- 共同manifest的端点、秩、原权、height和cost字段没有唯一证据。

该文件只记录准入前的数学接口，不构成批准、证明或完成率提升。

## 2026-12-31 01:31 UTC｜RoundScale精确公式核对

本地源码`Q484.ChartFull.RoundScale.roundScale`给出的实际构造是：

- `R = smoothR m`
- `M = ⌈m·R^(d₀+1)⌉₊`
- `D = C·(M+1)`
- `bits = D·(k + w·⌈log₂ R⌉₊) + 1 + M/2 + 1`

源码证明`bits ≤ m·R^(d₀+3)`，并没有把该`bits`识别为line534所需的精确`ceil(m·R_s^C₂)`。同时`roundFamily`把`bits`直接写入每个系数的公共分母`2^bits`，因此替换bits会改变见证，不能只用不等式改写。

要闭合line534，必须从同一manifest给出：

1. `R_s = smoothR m`的定义等式；
2. `C₂ = d₀+3`或等价指数对应；
3. `ceil(m·R_s^C₂)`与实际bits之间的精确关系；
4. 若两者不相等，必须提供padding或重新构造公共分母的见证；
5. 重新核对height、D和D²是否引用同一bits。

这条核对把line534缺口从“预算不清”缩小为“精确bits与manifest指数未绑定”。

## 2026-12-31 01:38 UTC｜采用抽象N49↔U5桥接路线

权威manifest已记录一组候选接口，可组成比直接`rowMap`更短的桥接路线：

- `Q484.Curve.n49JointEntrySelection`，源码哈希`7081e2e77907c995344e3bd02169fa03c8257876a707cfc7be8e552349b1ac07`，从全局注入生成N49矩阵并给出全局及逐站代数独立性。
- `Q484.Curve.n49SelectedFamilyDefect`，源码哈希`620b000464d6a8f011a5c7f5c754af41059af2c021eb4a9f6e8da2534946bb25`，组合选择、最小行和共享子空间，给出缺陷维数总和。
- `Q484.Curve.n49EmbeddedJetCost`，源码哈希`2d3e8e884eef81adacce9496860bc512b046388cdd8df34fe81513e5ffc5f557`，沿有限索引等价运输N49 cost。
- `Q484.Sampling.u5ReadError`，源码哈希`42329d7cb35286aafb804cc74461fb3ee50b96dbea6a19aca7ca48979addba53`，使用`e : Fin(m*s) ≃ Fin m × Fin s`和`retainedBitEquiv`处理U5读出。

该路线的核心实例化对象变为一个具体冻结的索引等价`e`、gap/change见证、共同weight/sigma数据，以及端点和空站分支。它仍需证明N49缺陷和U5读出成本是同一实例，但不再要求先凭空构造完整`rowMap`。

当前状态：候选接口均未导入权威树，仍无strict receipt和verified consumer。该路线只降低桥接复杂度，不改变正式覆盖率。

## 2026-12-31 01:45 UTC｜抽象桥接最小定理形状

在不引入额外数学假设的前提下，后续实现只需冻结以下对象：

- `e : Fin (m*s) ≃ Fin m × Fin s`，用于U5读出和N49有限索引运输；
- N49全局选择及其逐站代数独立性见证；
- `gap`与`change`见证，使`n49EmbeddedJetCost`能运输总缺陷；
- 同一实例的`weight`、`σ`、端点和空站数据；
- U5的`retainedBitEquiv`及读出误差目标。

目标桥接命题的最小结构是：

1. 由`n49JointEntrySelection`得到矩阵和逐站独立性；
2. 由`n49SelectedFamilyDefect`得到缺陷子空间`W`及其维数；
3. 由`n49EmbeddedJetCost`沿`e`运输缺陷成本；
4. 由`u5ReadError`将同一成本映射到U5读出误差；
5. 用共同`weight/σ`、端点和空站见证证明两侧目标表达式相同；
6. 将结果交给line534的`rankBudget`和`stationCost_le`。

任何一个对象缺失时，桥接只能停留在candidate/pending，不能创建Lean声明或接回主树。该形状已写入纸面规格，待GCE02恢复后按源码签名逐字段核对。

## 2026-12-31 01:56 UTC｜CoordinateSplit与PrincipalScale对齐

本地源码进一步核对出：

- `CoordinateSplit.coordinate_split`把`bits`定义为`P+U+(2*U+2*M+T+1)+4`，并证明`(bits:ℝ)≤W`，其中`W=m·smoothR(m)^(E+1)`。
- `PrincipalScale.principalScale`对`gridBits U E₀ A₀`证明`P+U+(2*U+2*M+T+1)+4≤bits`。
- 两个定理的下界表达式一致，说明line534的公共分母bits可以沿同一`P,U,M,T`链绑定到CoordinateSplit的上预算。

当前能严格写出的纸面结论是：在同一实例下，`bits≤m·smoothR(m)^(E+1)`，从而`bits≤ceil(m·R_s^(E+1))`。精确等式仍未证明，继续采用“至多ceil(...)位”的上预算表述，避免把上界误写为精确位数。

## 2026-12-31 02:08 UTC｜PaperScale共同见证冻结

现有`Q484.Scales.PaperScale.identity_scale`已经给出`∃ D, PaperScale id D`。line534共同实例可采用：

- `D_id := Classical.choose Q484.Scales.PaperScale.identity_scale`
- `hD_id := Classical.choose_spec Q484.Scales.PaperScale.identity_scale`
- `scale_id := ⟨id, D_id, hD_id⟩`

`principalScale scale_id`、`principalAssembly scale_id`和`principalReady scale_id`随后共享同一`M=id`、同一`D_id`和同一`bits`链。该冻结只记录已有源码提供的见证，没有新增假设。剩余纸面闸门集中在共同manifest批准、N49↔U5实例和U5生产审核链。

## 2026-12-31 02:32 UTC｜target_physical_split调用链绑定核对

本地源码已定位真实调用链：`PositiveSection/LetterPhysicalInstalled.lean`调用`Stopping.target_physical_split`，并显式传入

`M,h,e,S,coord,idx,τ,v,hv,ζ,hζ,q,hq,χ,hχ,D,hDM,hB,hM,hD,hJ,orb,row,col,hdv,hall,hz,hm,hx,hb,hn,hk,hedge,hB₀,ε,δ`。

`TargetPhysicalSplit.lean`随后把低秩分支交给`target_shift_rank`，交叉分解交给`globalJointInverse/globalBlocks`，异常分支交给`target_phase_rank`和`target_letter_common19`。因此target_physical_split并非缺少下游实现，剩余工作是把这组实际调用参数逐项映射到冻结line534 manifest的同名对象和共同见证。

当前判定：调用链已证实，manifest实例映射仍pending，未计正式覆盖。

## 2026-12-31 02:44 UTC｜target_physical_split参数映射表

`letterPhysicalInstalled`给出了完整的实例化骨架，可直接作为line534绑定模板：

- `m₀ = seq a`，`R = smoothR m₀`，`J = m₀·⌈R⌉^(k+65)`，`N = m₀^k`，`L = jetOrder m₀`；
- `β = Fin ⌈X(m₀)^3⌉₊`，`ε = (1/2)^(cutoff/4)`，`δ = (1/2)^(cutoff/8)`；
- `M,h,e,S,coord,idx`是目标矩阵、方向函数、标签等价、标签子群、坐标等价和行列索引；
- `v,ζ,q,χ,D`及其`hv,hζ,hq,hχ,hDM`是字符、单位根、频率双射、乘法角色和逆矩阵见证；
- `orb,row,col`是被动块、行和列的三项等价；
- `B,hM,hD,hB₀,hbound`是矩阵和字母界，`hb,hn,hk,hedge,hδ,hbig`是坏站、维数、正性、边界和误差条件。

这些对象全部已经出现在实际调用中。line534剩余工作不再是发现参数，而是把每个对象绑定到manifest同一实例的源码哈希、共同`D_id`、`bits`和外引条件。该映射表不宣称已通过Lean。

## 2026-12-31 02:58 UTC｜LetterPhysicalInstalled逐字段绑定

本地源码核对了`LetterPhysicalInstalled.lean`与`TargetPhysicalSplit.lean`的完整签名。冻结映射如下，均引用当前源码哈希：

- `LetterPhysicalInstalled.lean` SHA256 `44C22841C86B3093A1A5130D93D24B42AE6C6F2639C6F0DA7A0A2B01A6BDC651`。
- `TargetPhysicalSplit.lean` SHA256 `24654B47623334D86D25894DAA2906780CE86260683FD7CB03B1140BBBB844A0`。
- `m₀ := seq a`、`R := smoothR m₀`、`J := m₀ * ⌈R⌉₊^(k+65)`、`N := m₀^k`、`L := jetOrder m₀`。
- `β := Fin ⌈X m₀^3⌉₊`、`cutoff := ⌈precision 0 m₀ (aux a) * R^((d₀+1:ℕ):ℝ)⌉₊`、`ε := (1/2)^(cutoff/4)`、`δ := (1/2)^(cutoff/8)`。
- `x`在调用中取`m₀`，`B₀`取字母界，`bad`取坏站数，`hb`、`hn`、`hedge`、`hbig`分别对应坏站、站点基数、边界和大`J`条件。
- `M,h,e,S,coord,idx,τ,v,hv,ζ,hζ,q,hq,χ,hχ,D,hDM,hM,hD,orb,row,col,hdv,hall,hz,hm,hJ,hqmul,hχmul,active`均由同一调用上下文传入，没有二次构造。
- `hB'`在实际调用中由`zero_le_one.trans hB₀`提供，`hH`由`hr.1`提供，`hε`和`hδ₀`分别由幂定义和正性证明提供。
- `target_physical_split`的下游仍为`target_shift_rank`、`globalJointInverse/globalBlocks`、`target_phase_rank`和`target_letter_common19`。

这一步完成了源码层的参数对照。仍未完成manifest实例哈希绑定、N49↔U5具体索引等价和U5Bits生产审核，因此不计正式覆盖率。

## 2026-12-31 03:06 UTC｜U5RegisterBasisEquivalence候选映射

GCE02只读回读发现候选文件`U5RegisterBasisEquivalence.lean`，其源码构造了可供line534桥接使用的显式有限基等价。当前状态仍是candidate，未导入权威树、未取得strict receipt、未形成verified consumer。

候选源文件：`private-inventory-20261230-2lsrah99/source/drafts/nero-fusion/candidates-20261225/shiftu-1229/u5/U5RegisterBasisEquivalence.lean`。

候选映射组件：

- `properOptionIndex`
- `properCollapsedIndex`
- `properDegreeIndex`
- `mappedIndex (targetEquiv N e) S`
- `shiftQ h N`
- `retainedBoxEquiv`
- `allowedLabelEquiv`
- `collapsedEquiv`

候选结论先冻结为：U5的proper basis product与N49型full basis product之间存在有限类型等价，并给出相应基数等式。要接入line534，仍需逐字段绑定同一`e : Fin (m*s) ≃ Fin m × Fin s`、同一weight/σ、端点与空站分支，以及N49缺陷成本到U5读出误差的等式或双向界。未完成这些绑定前，不把该候选计入正式覆盖率。

与U5Bits审核链的关系：该候选只属于纸面桥接和来源核对，不改变U5Bits当前HOLD/identity-only状态。U5Bits恢复只允许三位原审核员按原身份受控回归，先撤销旧同名远端冲突，再建立新租约，完成真实start/stop、账本锚点回读和四级审核签名。

## 2026-12-31 02:09 UTC — 远端候选源码回读后的接口收敛

已从GCE02只读回读并核对两份候选源码：

- `N49RawMinRows.lean`，SHA256=`1c2a0b0e5a0af07014777ee86f337e332140bcc6b0855d0eaf639df165f516f1`。其精确接口为`n49RawMinRows (a w : J → ℕ) (M : ∀ j, Matrix (Fin (w j)) (Fin (a j)) L) (h : AlgebraicIndependent F (...)) (j : J)`，结论是前`min (a j) (w j)`行线性无关且张成全部选定行空间。
- `U5RegisterBasisEquivalence.lean`，SHA256=`81cd92664060b4c3e4e8ee9d560778c7296edbab2395251a2b047bc88560ccde`。其精确接口给出一个由`allowedLabels`、`RetainedBox`、`FullGrid`、`JetIndex`和`S`映射组成的总等价，并给出相应`Nat.card`公式。

桥接结论：

1. `n49RawMinRows`可以作为N49选定矩阵的局部线性无关与span接口。
2. `u5RegisterBasisEquivalence`可以提供U5端的总索引等价与基数守恒接口。
3. 两者之间仍缺一个具体实例化层，至少要给出`Fin(d^k)`到U5站点/波/位索引的显式映射、`w j`与U5保留波数量的等式、共同`weight/sigma`见证、空站与端点分支，以及一个权威下游消费者。
4. 在这些字段出现前，不能把候选源码编译通过视为N49→U5桥接完成，也不能计入82项正式覆盖。

本次只读回读未修改GCE02权威树，未运行Lean。

## 2026-12-31 02:22 UTC — 五个桥接接口的精确类型核对

远端候选源码已完整回读。可复用关系如下：

- `n49JointEntrySelection`把`select : (Σ j, Fin (w j) × Fin (a j)) ↪ S`转换为矩阵`M`，并保留全局及逐站点`AlgebraicIndependent`。
- `n49RawMinRows`从该矩阵得到`finrank(span rows)=min (a j) (w j)`，结论是前`min`行线性无关并张成选定行空间。
- `n49SelectedFamilyDefect`需要一个线性等价
  `e : E ≃ₗ[L] (∀ j, B j → Fin (a j) → L)`，并给出
  `finrank L (E ⧸ W) = ∑ j, Fintype.card (B j) * (a j - w j)`。
- `n49EmbeddedJetCost`另外需要站点重标等价`e : ι ≃ κ`、逐站点差值等式`a i-r i=b (e i)-t (e i)`以及矩阵变换`L*P=1`、`Q*R=1`和`sectionTwelveStack`交换式，才能把两侧加权缺陷总和相等。
- `u5ReadError`固定U5坐标等价`e : Fin (m*s) ≃ Fin m × Fin s`，并用`e`把`retainedPhase`和`waveBit`重排到读出产品中。

最小实例化方案现已明确：

1. 取`J`为U5站点类型，`B j`为该站点的区块类型，`a j`为总行/位坐标数，`w j`为保留波数。
2. 用`u5RegisterBasisEquivalence`的总等价构造或验证`E`的坐标分解，并从其中提取`Fin(m*s)`到`Fin m × Fin s`的具体`e`。
3. 证明`n49SelectedFamilyDefect`中的`E`与U5读出环境相同，且`B j`的基数就是U5缺块重数。若不是单位权，必须额外给出权重下界和重数公式。
4. 将`n49EmbeddedJetCost`的`ι≃κ`取为N49站点到U5站点的显式重标，并逐项给出`a-r=b-t`与四个矩阵交换证据。
5. 将`u5ReadError`中的`e`、`waveBit`、`retainedPhase`与上述站点/区块映射绑定，再指定至少一个真实下游消费者。

因此当前缺口已从“缺桥接”收敛为五类可验证字段：`J/B/a/w`具体实例、`E`线性等价、站点重标`ι≃κ`、权重/重数对应、U5读出下游调用。候选源码仍未进入权威树，本文仍处于纸面准入阶段。

## 权威树反证核对（2026-12-31 02:31 UTC）

从GCE02权威树读取到：

- N49Join.lean SHA256 74DE2819A4C45C8BB0386AC51645B3526A5FDA373A6693051982B35F7F8DE606，当前只见double_hit_select_block，未调用U5或五个候选桥接接口。
- FusionN49.lean SHA256 2686E81EE0454C9F1C567D03DF000030388123755C375D19C431222F297A3E17，内容只有import N49Join。
- 因此候选接口尚未进入权威树，也没有真实U5下游消费者。N49→U5桥接仍处于paper-only，正式覆盖保持0/82。

## 权威树U5盘点（2026-12-31 02:33 UTC）

GCE02正式树source/tree/Q484Lean内执行find . -type f -iname "*u5*"没有结果。正式树没有U5命名模块，因此U5接口和N49→U5桥接都仍在draft或实验目录，不能计入正式覆盖。

## 2026-12-31 02:42 UTC｜线性等价与集合等价的类型缺口

本地回读候选源码后确认：

- u5RegisterBasisEquivalence只提供一个Nonempty的有限类型Equiv，类型涉及U5的label、retained box、grid和jet坐标产品。
- n49SelectedFamilyDefect要求的是线性等价e : E ≃ₗ[L] (∀ j, B j → Fin (a j) → L)。
- 两者不能直接互相替代。当前缺少从U5坐标产品到N49的向量空间E的具体线性结构、标量域L、块类型B和坐标维数a的构造，以及该线性等价保持权重/σ和端点分支的证明。
- 这把N49→U5桥接的关键缺口精确收敛为“有限集合Equiv到线性Equiv的提升”及其下游见证，而不是简单导入候选文件。

因此候选u5RegisterBasisEquivalence不能单独闭合n49SelectedFamilyDefect，正式覆盖仍为0/82。
