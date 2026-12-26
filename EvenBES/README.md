# Even edge counts in the quadratic Brown–Erdős–Sós problem

## 修订稿与复核入口

解压后用浏览器打开 `START.html`，可以离线阅读。导读使用浏览器原生 MathML 排版。网页已经生成，只有从 Markdown 重新生成导读时才需安装 Pandoc 3 并运行 `python3 reading.py`。

建议先读 [英文主稿](EvenBES-Revised.pdf) 和 [中文修订说明](EvenBES-Revision-Notes-zh.pdf)。后者第 5、6 页按两页备忘录的顺序答复十一项意见。第 8 页说明 Lean 验证范围。第 9 页介绍 [独立补篇](EvenBES-Templates.pdf)。正文与补篇分别成文，可分开使用。

| 文件 | 用途 |
| --- | --- |
| [英文主稿源文件](EvenBES-Revised.tex) | 独立编译。文献在文件末尾，无需外部图片或 BibTeX |
| [补篇源文件](EvenBES-Templates.tex) | 所有整数 k ≥ 2 的有限系统取等条件、计数和严格差距 |
| [四边与六边的两个构造](SmallCases.md) | 同一个删除步骤证明可容许性。英文短证直接数出 18 与 165，附 Lean 对照 |
| [说明源文件](EvenBES-Revision-Notes-zh.tex) | 中文 XeLaTeX 版本 |
| [论文与证明对照](claims.html) | 离线查阅 30 个正文结果和 4 个补篇结果，支持按节、关键词和证明路线筛选 |
| [十一项意见定位](replies.html) | 按备忘录顺序跳转到对应的英文段落和证明项，另附 [数据](replies.tsv) 与 [SyncTeX 核对记录](logs/lines.log) |
| [第 4 节的两条递推](counts.html) | 改变层数和标记数，看标记、删除、反演如何给出同一行。另有[固定理想的推广](counts.html#invert)和英文短证 |
| [第 7、8、10、11 节的对应关系](Weights.zh.md) | 逐层选取、相容模型、点对权重和根边扣重，含 72 个主工程声明链接，另附逐层计算的验证 |
| [36 项补充核查](extras/index.html) | 引理 8.2 的两个取等例，第 10 节任意同层枚举的双向对应，以及逐次计费得到的极限 |
| [原始对照表](claims.tsv) | 245 处对照、234 个不同 Lean 定理。含原稿与修订稿页码 |
| [Lean 声明索引](logs/index.html) | 从实际类型切换到源码，查看公理、调用者和证明路径 |
| [原证明图](logs/proof.svg) · [修订证明图](logs/alternative.svg) · [补篇图](logs/templates.svg) | 选取关键节点。单击节点可查看声明。图上的连线可压缩多步依赖 |
| [全部实际类型和公理](logs/display/all-types.log) · [独立题面检查](logs/independent/check.log) | 不依赖网页功能的纯文本记录 |
| [公理差异表](logs/display/closure.tsv) · [直接追踪证书](logs/trace.log) | 分别保留 Lean 的原始结果与沿引用继续追踪的结果 |
| [原始计算](logs/checkers.log) · [分步计算](logs/increment6-checkers.log) · [导出比较](logs/increment6-comparison.log) | 原扩展证书由五个程序通过。将小参数计算拆开后，六个程序全部通过 |

解压后保持相对路径，直接用浏览器打开上述网页即可，无需服务器。支持 JavaScript 的浏览器可检索。在禁用脚本的环境中可用表格和纯文本。PDF 链接中的页码由浏览器的 PDF 阅读器处理。

## 如何理解证明对照

- 原主定理 `BES.theorem11Standalone` 给出以二维递推定义的极限。修订证明 `BES.Revision.alternateStandalone` 用标记极大元的双射和无除法递推。二者的实际类型都展开了极值条件和极限值，不含项目常量。
- 正文仍给出二维递推。新旧递推的一致性在独立题面 `Independent.revisedVerified` 中再检查一次。补篇的主结论见 `BES.Templates.allFacts` 和 `Independent.templatesVerified`，不参与原证明或修订主证明。
- 原、新指实际出现在对应主定理的依赖闭包中。某项能单独证明，不等于主证明用了它。补篇过滤项单独按补篇根声明判断。详见 [原闭包](logs/main.tsv)、[新闭包](logs/alternative.tsv)、[补篇闭包](logs/templates.tsv)。[逐项直接依赖](logs/references.tsv) 还含编译器生成的中间声明。
- 对照表的文字说明指出等价改写、加强版、分步实现或不同路线。编号与 Lean 声明并非一一对应。第 2 节的文献引用经纸面核对，Lean 另证用到的特例。历史陈述、文献优先权和自然语言表述与数学对象的对应关系另作纸面核对。
- 有限模板取等指边数除以两倍的被见证点对数恰等于极限。它与某个有限阶的原极值问题是否精确取等是两个问题。补篇不主张首创性。
- 原 TeX 的作者栏为空，修订稿照留。主稿仍标明 AI 参与及原通信的范围。编辑署名时可直接填写 `\author{...}`，无需改标题命令。页码和对照表针对随附定稿。

## 逐个处理请求是否改变结果

第 10 节允许同层任意次序，主工程用有限集合计数。[额外验证](Weights.zh.md#part-7)给出真正逐项赋值的列表递推。先定根的像和各处两点的配对规则。用不同枚举得到的[逐层记录](extras/index.html#BES.Order10.compareRuns)相同，反过来[任何相容模型](extras/index.html#BES.Order10.realizeModel)都可这样实现。额外跨份点对采用同一个选择函数。计入这项后，[逐点费用](extras/index.html#BES.Order10.paidEq)也相同。

[逐层处理的极限定理](extras/index.html#BES.Order10.sequentialLimit)适用于 12m 且 m ≥ 2。这正是使用第 10、11 节的范围。上界重新经过实际扫描的记录和块恢复。下界沿用修订证明。包含这批结果的两种导出各有 1,723 个根定理，前 1,687 项的证书字节保持不动。参见[类型与公理](extras/types.log)、[依赖路径](extras/paths.log)及[原六边证明](extras/checks.log)和[分步证明](extras/checks6.log)的检查记录。

## 为什么打包时还要排除冲突

当 k = 8 时，取七点上的五条边 abc、bxy、cxy、auv、xuv。任意两边至少用四点。前三边恰用五点。其他三边若只取了最后两边中的一条，就在至少四个旧点上增加 u、v。若两条都取，则在 a、x、u、v 上至少再增加两点。每个点至少出现两次，故任意四边都用七点。可见这个系统可容许。

点对 bu 没有至多四边的紧见证。它不在影子中，覆盖 b 和 u 的两边至多交一点，唯一的紧三边集不含 u，四边集都不紧。另取一份相同系统，只把它的 a、b 分别与原来的 b、u 重合。两份仅有 bu 这个共同点对，所以两份的保留点对集不交。不过，第一份全部五边和第二份前三边恰用 7 + 5 − 2 = 10 个点，构成禁形。

[Obstruction.naiveFails](logs/index.html#BES.Obstruction.naiveFails) 核查了这两份系统与八条边。第 2 节的引文给出排除冲突所需的结论。工程中的 [Sampling.packing](logs/index.html#BES.Revision.Sampling.packing) 另行证明此情形，其中的[匹配定理](logs/index.html#BES.Greedy.matching)控制跨份冲突。

## 标记法还可以算哪些量

正文只列出总数和首列的简式。固定初始理想后，仍可标记它外面的极大元。二项反演给出任意一列，第 0 列给出总数递推。于是只要两个初始理想大小相同，指定扩张大小和初始理想外极大元数后，扩张数仍相同。原二维递推在给后代数作逐步估计时更直接，因而没有在英文正文中另加这段推导。

见[可交互的算例及推导](counts.html#invert)、[十条引理和定理](independent/Inversion.lean)、[实际类型及公理](logs/independent/inversion.log)。这十条结论随扩展证书检查，均不作为两条主证明、英文补篇或三项独立题面的前提。计算从空理想出发时用一次空集，即大小 0 时总数为 1。原数组 F 的第 0 行按题面约定为零，二者只在正的理想大小处作比较。

## 旧稿的九项证明义务

[Assembly.conditional](logs/index.html#BES.Assembly.conditional) 是原工程保留的组装定理。早期的九项条件中，前五项已经在组装时有直接证明，后四项是 [Assembly.Inputs](logs/index.html#BES.Assembly.Inputs) 的字段。点开表中的声明可核对范围。

| 原证明义务 | 已证明的内容 |
| --- | --- |
| [Assembly.universal](logs/index.html#BES.Assembly.universal) | 偶数 k ≥ 8 的一般点对上界，额外保留见证长度大于 2 的点对项。 |
| [Assembly.six](logs/index.html#BES.Assembly.six) | k ≥ 12 且 6 整除 k 时，边数的 11 倍至多为全部点对数的 4 倍。 |
| [Assembly.twelve](logs/index.html#BES.Assembly.twelve) | k = 12 时，边数的 92 倍至多为全部点对数的 31 倍。 |
| [Assembly.construction](logs/index.html#BES.Assembly.construction) | k ≥ 24 且 12 整除 k 时，给出一个有 2D + 1 条边的系统，以及一个包含所有半长见证点对的 6D + 2 元点对集。 |
| [Assembly.residual](logs/index.html#BES.Assembly.residual) | 同一范围的有限上界。此接口使用见证长度至多 k 的点对，不能把这一行直接当作半长支撑的结论。 |
| [Construct.reduction](logs/index.html#BES.Construct.reduction) | 原极值密度收敛到可容许系统密度的上极限。 |
| [Construct.packing](logs/index.html#BES.Construct.packing) | 任意非空可容许系统的打包比值不超过这个上极限。 |
| [Construct.lemma32](logs/index.html#BES.Construct.lemma32) 取 d = 3 | 处理不被 3 整除的偶数。 |
| [Construct.lemma32](logs/index.html#BES.Construct.lemma32) 取 d = 4 | 处理模 12 余 6 的情形。 |

[Construct.mainInputs](logs/index.html#BES.Construct.mainInputs) 给出后四项，[Construct.throughAssembly](logs/index.html#BES.Construct.throughAssembly) 据此证明原接口的主定理。直接路线中，[Construct.profitable](logs/index.html#BES.Construct.profitable) 给出删去坏族之前的有限抽样，[Construct.packAll](logs/index.html#BES.Construct.packAll) 给出对所有充分大阶数的下界，[Construct.direct](logs/index.html#BES.Construct.direct) 完成合并。可分别查阅 [原证明的独立陈述](logs/index.html#BES.theorem11Standalone) 与 [修订证明的独立陈述](logs/index.html#BES.Revision.alternateStandalone)。

## 怎样读公理表

导入模块后，Lean 4.36.0 会读取缓存的公理表。对 6,663 个项目声明的 39,456 条直接引用反复传递这些公理，直至结果不再改变。这样有 11 个声明增加了三种标准公理中的一项或数项，涉及三个归纳类型、四个构造子和四个自动生成项。1,674 个手写定理或引理的清单全部不变。点开 [Inputs](logs/index.html#BES.Assembly.Inputs) 可以并排查看两种输出。

[最小例子](logs/diagnostic.log) 只导入 Lean 的 Init。同一构造子在定义文件里列出 Classical.choice，导入后打印为空。归纳类型引用构造子，构造子的类型又引用归纳类型。这种环使得一次遍历记录的中间值可能小于反复传递所得的集合。这里报告语法上的依赖，不推断哪条公理在逻辑上不可删去。沿证书中的证明项重算，5,962 个项目声明及其 36,245 条直接项目引用逐一吻合。公理差异表中的 11 个差异项有 10 个进入导出，余下的 `BES.Six.OK.congr_simp` 未被导出根使用。两个主定理、补篇总定理及三个独立题面的结论在导出文件中都只追踪到 propext、Classical.choice 和 Quot.sound。未对英文语句作机器语义判定。

## 只检查主定理和推论

另从基本证书中取出[九个结论](focus/theorems.txt)。它们是定理 1.1 的两条证明、推论 1.2 的五个断言及两行算例。按类型和证明项追溯到 47,111 个声明，包含库。再保留完整的归纳类型声明组和所需依赖，得到 [47,912 个声明](focus/names.tsv)。原证书的两条上界、两条下界和无冲突匹配定理都在其中。没有取用 `Tile.cert6`、它的私有证明或补篇的总定理。[逐项对照](focus/terms.log)还确认，旧版的条件组装定理和假设结构都没有进入这九项的证明。

[选取记录](focus/selection.log)与[六个程序的重放记录](focus/checks.log)分别列出依赖和检查结果。九个结论的类型与证明项直接沿用原字节。两条主证明均未替换任何步骤。这项复核只涉及上述九项及所需声明。六边小参数计算的检查结果另列在下节。

## 小参数计算为何保留两个版本

把 61 条边组成的构造记成一张表，依次添入 30 个菱形。旧工程在 [Tile.cert6](logs/index.html#BES.Tile.cert6) 中一次核查整张表。Lean 内核和另外四个程序都接受含这个证明的原始扩展证书。第六个程序 `con-ron` 在资源不足时被终止，未对这份证书作出判定。两条主证明都没有用到这个六边问题的特例。

另一份证明每加一个菱形只数首次出现的点对。它用同一列顶点、同一检查条件，给出同一个定理。[英文短证](SmallCases.md)解释为何先加六次 7，再加二十四次 5。[分步版证书](logs/increment6-checkers.log)通过上述六个程序。两个版本都检查 1,687 个根定理，类型逐个一致，换了证明项的只有六边模板的 `BES.Tile.cert6`。另有一个定义的绑定变量显示名不同，详见[结构对照](logs/increment6-comparison.log)。完整包保留两个版本的可运行复验。

## 编译论文与复算数字

可在装有 Python 3.11、Bash 和常用 TeX Live 宏包的系统中执行下列命令。脚本在本目录的 `build/` 中写入新文件。

```bash
sha256sum --quiet -c SHA256SUMS
bash build.sh
# 如还需编译中文说明
bash build.sh --notes
```

英文稿和补篇使用 pdfLaTeX。中文说明使用 XeLaTeX、Noto Serif CJK SC、Noto Sans CJK SC、DejaVu Sans 与 DejaVu Sans Mono。三个文件均可单独编译。脚本编译三遍，比较后两遍的交叉引用文件，检查末次日志。直接编译单个英文源文件只需 pdfLaTeX。

[数值复算](check_counts.py) 只用 Python 标准库。它直接生成前五层理想，用两套递推计算到第 60 层，另核对初始大小和列号均在 0 到当前行号之间的全部 77,531 个反演值，还检查有限算术与边界。这些有限测试不能代替一般证明。[目录检查](manuscript.py) 对照贴合本版的结果清单、文献、交叉引用、声明类型及闭包，按定稿运行。修改正文后如只需排版，可单独运行 TeX。

如另装 PyMuPDF 1.26 或更新版本，在相同 TeX 环境下重编三份 PDF 后还可以比较全部文字、目标、链接、书签和每页的 144 dpi 渲染。

```bash
python3 verify_pdf.py . build
```

不同字体或宏包版本可能改变分页和字形。这项精确比对用于复核原版，不能作为数学验证。[排版复查](logs/pdf.log) 和 [同版式交叉排版](logs/layouts.log) 另附。

## 两个压缩包

论文包包含三份 PDF、源文件、排版与复算脚本、说明与可独立阅读的证明索引。完整 Lean 包同时包含以上内容、源工程、完整证明证书、两次独立构建的日志和复验脚本。两包任选其一即可阅读。原稿和合作者的私人备忘录未另行打包。输入版本和许可说明见 [材料来源](THIRD_PARTY.md)。

## Lean 4 工程

### 建议先读哪些声明

| 目标 | 入口 |
| --- | --- |
| 独立数学规格 | [IndependentSpec.lean](independent/IndependentSpec.lean)，只导入 Mathlib |
| 规格与工程之间的等价证明、三项检验 | [IndependentCheck.lean](independent/IndependentCheck.lean) |
| 原主证明 | [Paper.lean](Paper.lean)，主要声明为 `theorem11Standalone`、`lower11`、`upper11` |
| 修订证明 | [Revision.lean](Revision.lean)，主要声明为 `alternateStandalone`、`revisedLower`、`revisedUpper`、`revisedLimit` |
| 抽样存在性与打包 | [Profitable.lean](Profitable.lean)、[PackAll.lean](PackAll.lean)、[RevisionSample.lean](RevisionSample.lean)、[RevisionLift.lean](RevisionLift.lean) |
| 匹配与冲突控制 | [匹配证明导读](Matching.zh.md)、[GreedyMatching.lean](GreedyMatching.lean)、[PackDense.lean](PackDense.lean) |
| 有限系统取等与差距 | [TemplateAll.lean](TemplateAll.lean)，主声明为 `allFacts`，另见 `criterion`、`gap`、`unboundedSize` |

独立题面在移去项目路径后单独编译。它在任意有限顶点类型上数每个至多 k+2 点子集内的三元边。证明 `Independent.equivalent` 将其与恰取 k 条互异边的条件对应。有限模板的点对数则用加上点对后仍至多共 j+2 个顶点的判据定义。独立的规格与主证明共用 Lean 和 Mathlib。

原证明的 `BES.Construct.profitable` 与 `BES.Construct.packAll` 已在本工程内构造，修订路线另用 `BES.Revision.Sampling.profitableOutcome` 及 `BES.Revision.Sampling.packing`。两条主证明共享 2,966 个项目声明，涉及冲突匹配、部分构造、上界结构和极限等。另有 699 个声明只出现在原主证明的依赖中，855 个只出现在修订证明的依赖中。这两条路线有共同的数学基础。一般引理可以带条件。直接查看主定理类型和 [闭包](logs/closure.tsv) 可核对这些条件在使用处已经解除。

### 复验结论

- Lean 4.36.0，工具链和 Git 提交分别固定在 [lean-toolchain](lean-toolchain) 与 [lake-manifest.json](lake-manifest.json)。201 个原证明模块逐字节保留，34 个模块实现修订步骤，13 个模块用于单独补篇。总计 248 个证明模块，另有测试、独立规格和反演证明文件。
- 项目中手写具名声明 2322 个，其中定理和引理 1674 个。带编译生成项共 6663 个项目声明。导出以全部手写定理和引理为根，扩展导出加三项独立题面结论及另证的十条反演相关引理和定理，共 1687 个根。未检出 `sorry`、`admit`、自定义公理或 `native_decide`。核验允许的三项标准公理仅有 `propext`、`Classical.choice`、`Quot.sound`。
- [重复名称](logs/generated-duplicates.tsv) 记录 5 个由不同模块各自生成的等式或化简用定理，按常量名只计一次。[总表](logs/declarations.tsv) 中唯一标为 `codegen_unsafe` 的是构造子编号的编译器辅助定义 `BES.Greedy.Tag.ctorIdx._impl`。未发现项目定义或证明引用它，导出检查也排除了不安全定义。
- 原主证明闭包为 3665 项、163 个项目模块，修订主证明为 3821 项、184 个模块。两条主声明的类型中的项目常量数均为零。补篇声明的闭包为 4540 项、207 个模块。[统计](logs/summary.json) 针对本项目，导出统计还包括用到的库依赖。
- [基本导出](logs/export.json) SHA-256 为 `9411a2de6535f618520a2cac43bbf21d64bcc8beb35f4bc4adfc60e33616bc03`。把 [基本证书](certificate/proof.jsonl) 与 [独立题面及反演增量](certificate/independent.append.jsonl) 顺序拼接，所得 [扩展导出](logs/independent/export.json) 的 SHA-256 为 `ebacce73d02ab7a00e07752d2d22f8412dfd82ad133b18eb831a1719465ee9dd`。
- [官方缓存构建](logs/verify-lake.log) 与 [依赖源码构建](logs/verify-source.log) 的基本导出、扩展导出、实际类型、公理表、依赖闭包等 21 项逐字节相同，详见 [比较日志](logs/comparison.log)。另查 [全导入内核重放](logs/kernel-fresh.log)、[基本重放](logs/replay.log) 及 [各声明实际类型检查](logs/display/review.log)。
- 两项重建均只使用本工程提供的 Lean 源码和锁定的工具链及外部依赖。物理机器相同，输出目录、项目缓存和 Mathlib 缓存相互独立。源码方式从锁定的 Git 依赖开始，本地重新编译所用依赖模块，仍使用官方 Lean 二进制发行版。可在 [源码重建过程](logs/source/source.log) 中核查起始状态和模块数。

### 源码重建时的脚本版本

一次[较早的重建](diagnostic/source-wrapper-first.log)中，编译及独立题面检查均已通过，[另行比对](diagnostic/compare-first.log)也得到一致的 21 项输出。但在命令运行期间更新了外层脚本。命令打印通过标记后，Bash 又报告语法错误并以 2 退出。该次运行不计为成功重建。

随后[固定了 299 个输入文件](logs/freeze.log)，其中包括脚本、原始模块、改写与补篇模块、独立规格、预期类型和两段证书。在另一个空目录从依赖源码重新构建，检查整个入口命令的退出码和运行前后的文件指纹。上文的[正式源码日志](logs/verify-source.log)对应这次重建。可在解压目录运行 `sha256sum --quiet -c logs/frozen-input.sha256`，核查包内的 299 份文件和本次输入完全一致。

### 推荐先离线重放

本说明使用 Bash、Python 3.11 或更新版本、GNU coreutils，默认工作目录为解压的 `EvenBES/`。需预装含 `leanchecker`、`leanexport` 的官方 Lean 4.36.0 并使其位于 PATH。使用 elan 时应先装好对应工具链。无需下载 Mathlib 即可离线复验证书。

```bash
bash recheck.sh offline
```

脚本先核验基线及 SHA-256 清单，再检查两个导出的根、版本和公理，最后把扩展导出交给空环境中的 `leanchecker --from-export`。本地若有 Rust 检查器 `nanoda_bin` 会自动再查一遍。复现附带的双重检查可安装 Nanoda 0.4.17，执行

```bash
BES_REQUIRE_NANODA=1 bash recheck.sh offline
```

此模式验证证书。若要验证源码确实产生同一证书，需另做构建。重放文件默认写入单独临时目录，开头会输出路径。可用 `BES_OFFLINE_OUT` 指定一个可写目录。日志含上次检查环境的输出路径，无需在本机创建同名路径。

### 从新目录重建两次并比较

需要 Git 和访问固定依赖仓库的网络。缓存方式另需 Mathlib 缓存。Graphviz 的 dot 用于再生 SVG。两个目标目录均须事先不存在，磁盘应为每次构建预留数 GB。请顺序运行。初次从依赖源码构建可能耗时数小时。内存较小时建议将 `LEAN_NUM_THREADS` 调到 1 并避免并行进行两次重建。

```bash
export LEAN_NUM_THREADS=2
export BES_REQUIRE_NANODA=1
BES_FRESH=1 bash recheck.sh cache ../EvenBES-cache
bash recheck.sh source ../EvenBES-source
bash recheck.sh compare ../EvenBES-cache ../EvenBES-source
```

没有 Nanoda 时可省略设置 `BES_REQUIRE_NANODA` 的一行。只有缓存模式的脚本默认调用基本证书重放。两种构建模式都会导出基本与扩展证书并与交付件逐字节比较。缓存方式启用 `BES_FRESH=1` 时还会对 `TemplateAll` 运行 `leanchecker -v --fresh`。完整输出在对应新目录的 `EvenBES/run/` 中。上述检查不会修改随附源文件和日志。

### 补充复核与错误样本

随附 [检查程序](kernels.py) 可逐一调用 Linux 版 Lean 4.36.0 附带的六个程序。默认一次运行一个。先用独立小例子核实接口，再检查期望指纹的扩展证书。

```bash
python3 kernels.py control
python3 kernels.py check leanchecker nanoda_bin leanchecker-paranoid lean4lean con-leche
# 也可只选几个程序
python3 kernels.py check leanchecker-paranoid lean4lean
```

这两个命令在临时目录操作。六个程序对应 `leanchecker`、`nanoda_bin`、`leanchecker-paranoid`、`lean4lean`、`con-leche`、`con-ron`。调用方式按 Lean 4.36.0 中 [Lake 的检查器列表](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lean/lake/Lake/CLI/Check.lean#L570-L580) 设置，直接读取导出数据。未运行整套 Lake 沙箱命令。不同程序会对构造子和辅助声明采用不同的计数口径。程序数量也不能当作独立证明的数量。

[小例子](diagnostic/Tiny.lean) 是由反身性给出的等式 `4 + 5 + 5 + 5 + 5 = 24`。控制实验复制这个例子的导出，仅将结论中的 24 改为 19，检查证明项不含被改的字面量。脚本要求正确文件被接受，同时错误副本必须报告指定的类型错误或定义相等性检查失败。六个程序均通过该测试。详见 [控制实验原始输出](diagnostic/control.log)。其中 Nanoda 在故意构造的错误副本上报告断言失败，lean4lean 输出类型错误时还报告环境扩展错误，改用原始表达式打印。两者最终都拒绝该副本。此例与上述公理表示例均不被正式证明导入。正式证书未作任何变更。

### 从原始证明对象中取出定理 1.1 和推论 1.2

完整包中的 [focus.py](focus.py) 直接读取 [基本证书](certificate/proof.jsonl)。它检查原文件的 SHA-256，用 [trace.py](trace.py) 从九个结论追溯引用，按整组保留归纳类型，检查引用全部闭合及公理清单。程序保留所有名称、宇宙层级和表达式记录，删除与目标无关的声明记录。这样既不改动编号，也不重写留下的任何一行。未使用的表达式仍可能带有已删声明的名称。判断是否用到一个引理，应看声明和引用关系。

以下两条命令任选一条。前者用 Lean，后者运行全部六个检查器。需有一个尚不存在的输出目录，预留约 400 MB。

```bash
python3 focus.py ../article-only --check
python3 focus.py ../article-six --suite
```

省略选项时只选取文件并与[所附导出清单](focus/export.json)及声明名表逐字节比较。实际类型检查由重放程序完成。对 `../article-only/main.jsonl` 可另用 `leanchecker --from-export`。三个标准公理原样保留。

可选的[证明项对照程序](focus/check_terms.py)按名称、宇宙层级和表达式逐个比较全部声明，保留绑定变量的名称。它在内存中同时保存两份表达式图，需要几 GB 可用内存。先选取文件，再运行

```bash
python3 focus/check_terms.py ../article-only/main.jsonl certificate/proof.jsonl
```

[对照结果](focus/terms.log)表明，保留的 47,912 项在基本证书中逐项相同。基本证书还含有 1,758 项，其中包括旧的条件组装定理 `BES.Assembly.conditional` 和假设结构 `BES.Assembly.Inputs`。所选九个结论都不用这两项。第 10、11 节在此直接用 `BES.Ten.light` 等结论。引理 5.2 的一般关联图表述和 `BES.Nine.remaining` 等另外封装的定理可在完整证书中复查。

完成缓存重建后，也可以让 Lean 自带的 `leanexport` 从模块直接导出同一组九项。下面的命令从完整包根目录执行。使用一个新的输出文件，以免覆盖之前的结果。

```bash
(
  set -euC
  mapfile -t roots < focus/theorems.txt
  cd ../EvenBES-cache/EvenBES
  unset LEAN_PATH LEAN_SRC_PATH
  lake --no-cache env leanexport TemplateAll -- "${roots[@]}" > paper-nine.jsonl
  leanchecker --from-export paper-nine.jsonl
)
```

直接导出会重新编号并省去未使用的表达式。此文件不应与从原始证书逐行选出的文件按字节比较。

### 六边模板的分步证明

[原扩展证书](logs/checkers.log)的五个程序均通过。另用第六个程序 `con-ron` 时，[首次检查](diagnostic/parallel-attempt.log)、[单线程复跑](diagnostic/serial-attempt.log)及[单独为该进程换用系统内存分配器的试跑](diagnostic/allocator-attempt.log)都被信号 9 终止。每次系统的内存不足终止计数均增加。逐项记录最后止于 `BES.Tile.steps6`，下一项要核查原证明的一次大计算。另见[单独导出原六边证明的限额试验](diagnostic/original-limited.log)。这些中断都没有给出数学判定。不要将原扩展证书计为六个程序全部通过。

[另一种证明](increment6/TileCert.lean)只改动六边计算。英文短证见[两个小构造](SmallCases.md)。形式证明中，给定旧表和一枚新菱形，先检查这一步的合法性。旧表各集合避开两个新点。新集合提供的点对中，不含新点的每一对可在某个旧集合中找到。其余点对一定没有出现过，故可以用不交并的基数公式计算。六次加 7 和二十四次加 5，加上初始的 3 得到 165。原有的四边计算、六边模板的 30 个步骤、递归检查函数及定理类型均保留。

[新导出](increment6/export.json)由 Lean 重新编译所有受影响的 38 个工程模块及四个独立文件后导出。与原扩展证书共享开头 362,870,284 个字节。[拼接说明](increment6/prefix.json)记录共享长度，包中另存 [7,309,888 个字节的后段](certificate/increment6.tail.jsonl)。该分段只节省空间。复原后逐字节核对导出指纹，检查器读取完整文件。

[比较程序](increment6/compare.py)先逐字节比对共同部分。对其余记录，按名字、宇宙层级及表达式组成归并编号，保留隐式参数标志、构造子、消去子、归约提示和证明体。[结果](increment6/comparison.log)显示，旧的一个私有辅助证明由 111 个私有声明代替，未新增公理。所有 1,687 个根定理类型相同，1,686 个根证明体相同。不同的根证明是 `BES.Tile.cert6`。在定义 `Independent.required` 的类型中，第二个量词的变量从 `E` 显示成了自动生成的名字。两个量词的域、绑定方式、所指变量、量词体和定义体均相同。比较程序对这处差别单独断言。用到的规格源文件完全相同。

以下命令从包内数据复原两份文件并比较。请准备约 800 MB 空闲空间，输出目录须位于解压目录之外且事先不存在。最后一行顺序调用六个程序。两种带 `--verified` 选项的程序始终使用该模式。详见[完整记录](increment6/checkers.log)。

```bash
python3 increment6/restore.py ../six-streams
python3 ../six-streams/kernels.py check --existing ../six-streams/full.jsonl
```

也可以从上文的缓存重建或源码重建目录重新编译这个分步证明。脚本先核对 248 个输入模块，保留不受影响的已编译模块，另外编译所有直接或间接导入旧六边证明的模块。随后重新导出，比较指纹和全部根定理。脚本只在新目录写入构建结果。见 [编译脚本](increment6/build.py) 和 [构建记录](increment6/build.log)。

```bash
python3 increment6/build.py ../EvenBES-cache/EvenBES ../six-build
python3 increment6/compare.py ../EvenBES-cache/EvenBES/run/independent/full.jsonl ../six-build/full.jsonl
python3 ../six-build/kernels.py check --existing ../six-build/full.jsonl
```

### 逐层处理和引理 8.2 的额外检查

前述 1,687 个根定理的导出完整保留。在原六边证明和分步证明各自的导出后，分别追加 1,763,450 字节。两个后段的引用编号不同，必须配合各自的前段使用。程序校验整份导出的字节数与 SHA-256 后才检查证明。新增的三个源文件导入主工程。原主证明、修订主证明及补篇的证明都没有反向依赖。另用 [ReviewChecks.lean](extras/ReviewChecks.lean) 列出全部 36 个公开结果的类型与公理。

前四条命令在空环境重放 1,723 个根定理，无需 Mathlib。前两条默认使用 Lean 内核，装有 Nanoda 时再查一次。第三、四条启用 Linux 发行版附带的多程序检查。末行从导出重算依赖。

```bash
python3 extras/replay.py
python3 extras/replay.py --increment
python3 extras/replay.py --suite
python3 extras/replay.py --increment --suite
python3 extras/paths.py
```

[原证明扩充版](extras/export.json)用五个程序，[分步证明扩充版](extras/increment.json)用六个。由于原 1,687 项的六边计算曾在 con-ron 上耗尽内存，没有在 1,723 项原证明版上重试该程序。[比较结果](extras/comparison.log)逐项检查 1,723 个根定理的类型，其中 1,722 项证明体也一致。检查器个数指程序，不代表独立的数学证明数。

完成缓存或源码构建后，可从源码重新导出。第二行另需先用上节的 increment6/build.py 生成分步证明和相应的模块。每个输出目录须事先不存在。这里假设该步目录名为 ../six-build，使用其他目录名时相应改动。

```bash
python3 extras/build.py ../EvenBES-cache/EvenBES ../scan-original
python3 extras/build.py ../EvenBES-cache/EvenBES ../scan-step --increment ../six-build
python3 increment6/compare.py ../scan-original/full.jsonl ../scan-step/full.jsonl
```

两个构建均核查源文件、实际公理、后段字节和整份导出指纹。详见[原证明版](extras/build.log)和[分步证明版](extras/build6.log)。另在[从依赖源码重建的工程](extras/source.log)中重新编译了这 36 项，使用原六边证明。两次的类型与公理记录、定理名表、后段、完整证书和导出清单[逐字节相同](extras/source-comparison.log)。重放时也可以在相应命令末尾加 `--existing ../scan-original/full.jsonl` 或 `--existing ../scan-step/full.jsonl`。

### 同一证书为何报出几个数

Lean 默认内核及其 paranoid 版直接报告是否接受。其余程序还给出计数。可以结合 [逐条统计](logs/trace.log) 和 [小例子](logs/records.log) 阅读。

| 导出 | 顶层声明记录 | Nanoda | lean4lean | con-leche | con-ron |
| --- | ---: | ---: | ---: | ---: | ---: |
| 定理 1.1 与推论等 9 项 | 45,848 | 47,912 | 45,845 | 45,844 | 45,844 |
| 原扩展证书 1,687 项 | 47,692 | 49,805 | 47,689 | 47,688 | 未完成 |
| 分步版 1,687 项 | 47,802 | 49,915 | 47,799 | 47,798 | 47,798 |
| 原证明扩充版 1,723 项 | 47,847 | 49,972 | 47,844 | 47,843 | 未运行 |
| 分步证明扩充版 1,723 项 | 47,957 | 50,082 | 47,954 | 47,953 | 47,953 |

- 原扩展证书的 1,687 项对应的导出含 37,154 条定理、9,523 条定义、1,006 组归纳声明、2 条不透明声明、3 条公理和 4 条商类型记录。分步版多 74 条定理和 36 条定义。
- 两份 1,687 项的证书中，1,006 组归纳声明内各有 1,006 个类型、1,105 个构造子和 1,008 个递归消去子。将组替换为各个声明，正好多出 2,113 个，与 Nanoda 的计数一致。
- 九项结果的证书多出 1,079 个构造子和 985 个递归消去子。1,723 项的两份证书各多出 1,111 个构造子和 1,014 个递归消去子。见[所选声明](focus/names.tsv)和[新增部分的依赖追踪](extras/paths.log)。
- 四条商类型记录合计为一个时恰减三，与 lean4lean 一致。再合并计算 `Quot.sound` 时恰再减一，与后两个程序的已完成结果一致。
- 运行 `python3 diagnostic/records.py` 可从 Init 导出五组小例子。单独取 `Quot.lift` 时有五条顶层记录，后三个程序均报二。改为 `Quot.sound` 时多一条公理，三个程序依次报三、二、二。加入 `propext` 和 `Classical.choice` 后，十条记录依次报七、六、六。这是实测的数值对应关系，不能据此推断某个检查器漏检或删去了一条公理。
- `con-leche` 和 `con-ron` 还说明如何处理 `Lean.Syntax`。两者在进程内为这一归纳声明组生成三十条记录，作为声明检查，计数时不把它们加入文件的记录数。

### 从证书追踪引用

```bash
python3 trace.py
bash diagnostic/run.sh
```

[trace.py](trace.py) 直接读两段证书中的表达式、构造子和投影，重新计算引用关系。它检查各项目声明的直接引用，比较三条证明的完整项目依赖集合，分别从题面与证明追踪依赖，并检查全部导出根。对归纳类型取构造子，对递归消去子按 Lean 的 `getUsedConstantsAsSet` 取归纳类型名。该脚本只核对依赖，不作类型检查。核对结果见 [日志](logs/trace.log)。

[示例脚本](diagnostic/run.sh) 分别运行 [定义文件](diagnostic/Toy.lean) 和 [导入文件](diagnostic/After.lean)，演示上述差异。可查 Lean 4.36.0 的 [CollectAxioms.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Util/CollectAxioms.lean)。导出时同一模块内的声明共用一次缓存，正在遍历的节点暂记为空。正式复核仍以全量导出和内核检查为准。该示例同正式工程互不导入。

### 信任边界与改稿

离线重放检验证明项，重建增加源码到导出的对应检查。各程序共享导出数据，部分程序还共用算法或实现。标准公理、检查器实现、规格是否表达预期问题和论文是否准确转述，仍须由读者分别判断。文中的外部文献未作为未证明公理注入系统。[原稿映射](logs/mapping-original.tsv) 仅供定位收到的旧稿，[新版映射](claims.tsv) 以本版页码为准。

如果准备继续修改证明，请另做工作副本，从普通 `lake build` 开始。完整一致性检查包含交付版本指纹、预期计数和指定的证明依赖，修改源码后不再是同一基线。阅读和重放已交付版本时无需改动任何检查。
