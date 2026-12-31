# Q484外引清单与调用条件（只读审计）

更新时间：2026-12-26 UTC。来源为本地Q484工作区已有审计记录和冻结索引，未运行Lean、未访问网络、未修改正式树。本文件把论文自身形式化所调用或拟调用的外部黑箱分开登记。没有原始出处、精确声明和版本证据的项目保持“待核”，不计入正式覆盖率。

## 环境与验收口径

- 审计主机：`q248-r077-ondemand-02`，Lean 4.36.0。
- 冻结配置SHA256：`ecf08c09b4336e366eef3e5fb8ea7e98883495af271f839cffa923337dd9f6f8`。
- Lean可执行文件SHA256：`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`。
- 外引通过条件：记录原始出处、版本、定理号或页码、完整Lean声明、对象与量词、所有假设、调用位置、参数实例化、源码和依赖哈希、唯一写端签收、直接下游回执、公理审计与独立回放。

## 已有精确接口或调用线索

### HeightSilvermanGeometric

- Lean接口线索：`SilvermanGeometric.symmetric`，下游转换为`SymmetricHeight A`，调用链为`geometricArgsFromSilverman`→`geometricArgs`→`geometricIntroductionJoin25`。
- 当前纸面声明：`K`为Field且NumberField，`A`为AbelianVariety K。存在射影嵌入`e`、统一二次高度`h`及与点无关常数`C`。对代数闭包点`z`，存在坐标`b`、局部开集条件、数域`F`、K-代数嵌入`σ`和齐次坐标`x`，满足归一化坐标比以及`|h_aff(x)/[F:Q]-h(z)| ≤ C`。
- 必须核对：数域绝对值归一化、阿贝尔簇光滑射影条件、对称充足极化、canonical height归一化、点所在有限扩张、常数是否依赖`K/A/L`、模型与地方项、局部开集条件。
- 直接依赖黑箱：`periods`、`MilneFiniteFlat`、`BostDimension`、Fan–Wan扭点纤维计数、`ActionCDLower`、`milneGoodModel`、normalization/étale，以及本条Silverman接口。
- 状态：`SilvermanGeometric.symmetric`转换引理有源码线索，但原始文献、定理号、版本、参数实例化和完整调用回执缺失。**待核，不能放行。**

### HeightJointField / N17

- 作用：联合场高度接口，向`HeightSilvermanGeometric`及N17主结论传递高度、扩张次数和共同见证。
- 冻结骨架：先固定数域`K`、有限扩张`L/K`及`[L:K]`，再固定参数和极化，最后量化可容许点或点组。高度必须区分绝对对数高度、canonical height和局部高度，所有扩张修正显式出现。
- 必须核对：原文量词顺序、常数依赖(`K`、`L`、维数、模型、Frobenius阶或极化)、`[L:K]=1`退化、塔式扩张、零维/单位元/扭点边界、良好约化和共同见证。
- 状态：完整Lean类型签名、原文定理位置、精确常数和源码哈希缺失。**纸面冻结，待原文回填。**

### Fan–Wan torsion estimate

- Lean线索：`powerTorsionSource_of_FW_cosets`。
- 纸面输入：`K`为Field+NumberField，`L`为Field+CharZero+IsAlgClosed，`A`、`s`、`d`、`k`及闭非空`Z`，并假设`dim Z≤d`。输出为存在统一`C`，对所有`N>0`和coset代表`b`，相应N次幂纤维有限且基数不超过`C·N^(2d)`。
- 记录出处线索：Fan–Wan，p.80，Lemma 19.2之前，`fw.txt`行4867–4872，`formal/External.md`行104。
- 必须核对：原文版本、页码、符号对应、闭集不可约分支、`coset`到identity coset的特化、常数依赖、特征零与代数闭包条件。
- 状态：只完成接口线索和identity-coset特化，未重证交集估计，版本和全分支覆盖缺失。**待核。**

### MilneFiniteFlat / milneGoodModel

- 作用：几何模型、有限平坦性与良好约化条件，作为`geometricArgsFromSilverman`的显式黑箱。
- 当前证据：仅在`height_refs_audit.md`中列为接口名称，未找到原始作者、题名、版本、定理号或完整Lean声明。
- 必须核对：模型所在基域、有限平坦态射的精确性质、良好约化集合、是否要求正规/光滑/射影、与`A`及极化的参数映射、有限例外集如何进入共同见证。
- 状态：**待核，不能计入覆盖。**

### BostDimension

- 作用：由几何对象或高度数据导出维数界，作为`geometricArgsFromSilverman`的显式输入。
- 当前证据：仅有名称和调用类别，无原始出处、版本、定理号、完整声明或参数实例化。
- 必须核对：维数对象、基域和扩张依赖、常数、正性/充足性假设及与Silverman高度的归一化。
- 状态：**待核。**

### ActionCDLower

- 作用：几何/动力作用下的下界接口，列于`geometricArgsFromSilverman`八类外部前提中。
- 当前证据：仅有名称，缺出处、声明、版本、参数和调用位置。
- 必须核对：作用对象、下界量、正性条件、Frobenius参数及共同见证是否对所有迭代步统一。
- 状态：**待核。**

### Refs25

- 作用：`geometricIntroductionJoin25`及相关N25接合的外引接口。
- 当前证据：本地索引明确“未发现原始出处/版本/定理号”，调用位置尚未定位。
- 必须核对：原文编号25的出处、完整声明、对象、量词、参数范围、等号条件、调用实参与直接下游。
- 状态：**待核。**

### TorsionGlobal / TorsionClosed

- 作用：扭点全局界和闭性接口，供`HeightJointField`、`Refs25`、`GeometricAssembly`及附录接合。
- 已知内部辅助线索：`fwGlobalDimension`处理Field间基变换下Krull维不增，`fw_baseDim`给`dim(fwClosed A s k Z)≤d`，依赖`fwFiniteType`、`closedImmersionDimension`等。
- 必须核对：原命题对象、拓扑（Krull/profinite/adelic或其他）、有限性对象、基域/维数/几何CM排除、极化、高度、导子和扩张次数界。闭性不能单独替代有限性。
- 状态：内部维数传递有线索，外引的`TorsionDimension`、`OpenDimension`等及论文对应定理未核实。**待核。**

### Crystal comparison / JointCrystal

- Lean线索：`Q484.JointCrystal.cm_bertrand_coordinate_transport`，候选前驱`MarkActual.cm_marking_bijective`。候选源码哈希`CCBEF459BB9D107B313C94DC829938B1B3B8C9403C665E2A898200B11D63B321`，审单哈希`79FBBF11DB3300D687C0165715493ECF20E1F272150EC0917C099372FA3F637A`。
- 必须核对：晶体/坐标对象、标记双射、Bertrand transport的方向、标量域、索引完整性、前驱源码和依赖闭包哈希、直接下游调用及原文页码。
- 状态：存在候选与审单哈希，GCE单文件验算、完整量词、原文覆盖和外引出处仍待核。**部分线索，不能计正式覆盖。**

### Sha / 调节子（Tate–Shafarevich相关）

- 作用：Q484中若调用Sha有限性、调节子或BSD型外引，必须作为独立黑箱登记，不能由高度或扭点接口推得。
- 当前本地证据：未找到对应完整Lean声明、原始出处、版本、定理号、调用位置和参数实例化。不能把项目背景中的Sha结论自动映射到Q484。
- 必须核对：阿贝尔簇/椭圆曲线对象、基域、秩或L函数阶、Sha有限性假设或结论、调节子定义、极化和高度归一化、是否依赖外部BSD/Tate定理。
- 状态：**待核。**

## 组合接口与统一缺口

`geometricArgsFromSilverman`当前可见的八类外引为：`periods`、`MilneFiniteFlat`、`BostDimension`、Fan–Wan torsion纤维计数、`SilvermanGeometric`、`ActionCDLower`、`milneGoodModel`、normalization/étale。只有`symmetric`转换引理有内部转换线索，其余仍是显式黑箱。任何通过这些参数构造的`Sources`、`GeometricAssembly`或`Appendix Actual`结论都应标记为“在所列外引前提下完成论文自身形式化”，不能标记为无外部假设完成。

## 待补证据清单

1. 从GCE02冻结源码逐项导出完整定理名、Lean类型、源码路径和SHA256。
2. 对每个外引补原始出处、版本、页码/定理号和适用条件。
3. 记录调用点的实参映射、扩张次数、极化、模型、共同见证和直接下游。
4. 独立核对`#print axioms`、单文件回执、联合导入、内核回放和唯一写端签收。
5. 对Fan–Wan、Milne、晶体比较、Sha/调节子分别建立独立证据卡，避免用名称匹配或批次通过替代逐项核验。

