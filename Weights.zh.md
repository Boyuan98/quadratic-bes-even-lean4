# 由主菱形到恢复权重

这份对照说明正文第 7、8、10、11 节的集合和算式怎样进入 Lean。主工程中的声明可以点击查看实际类型、源码和依赖路径。第 6 节给出引理 8.2 的两个取等例。第 7、8 节给出逐次处理请求的形式化与复验入口。另见[36 项附加结果的类型、证明和依赖](extras/index.html)。

## 1. 同一个点对有哪几种描述

固定 $K=12m$，$m\ge2$。删去六边块和四边块所余的系统为 $L$。代码中 [`Eight.Frame`](logs/index.html#BES.Eight.Frame) 的两个族 $C,E$ 依次是四边块族和六边块族，先删 $E$。[`Seven.Clean`](logs/index.html#BES.Seven.Clean) 要求 $L$ 对 12 可容许，且没有紧四边集和紧六边集。[`Ten.Ordinary`](logs/index.html#BES.Ten.Ordinary) 要求对 $K$ 可容许并排除第 10 节列出的嵌套。排除紧 18 边集包含在紧 24 边集中的情形，用于恢复到较大的系统。

| 代码中的对象 | 怎样对应英文稿 |
| --- | --- |
| [`Six.allP`](logs/index.html#BES.Six.allP) | $\binom{V(S)}2$，不要求有短见证。 |
| [`Block.near`](logs/index.html#BES.Block.near) | $P_{\le2}(S)$，见证必须在 $S$ 内。注意系统 $L$ 和单个块会给出不同的集合。 |
| [`Chains.Forces`](logs/index.html#BES.Chains.Forces)、[`Seven.locks`](logs/index.html#BES.Seven.locks) | $p$ 在 $V(S)$ 内，且 $S$ 中凡是为 $p$ 作证的紧子集都必须含整个 $S$。 |
| [`Seven.First`](logs/index.html#BES.Seven.First)、[`Seven.Second`](logs/index.html#BES.Seven.Second) | 单边根 $R$ 上的主菱形 $D$，以及尖端为一个缺对的次菱形。菱形在这里是恰有两条边的连通分量。 |

设 $R=\{abc\}$、$D=\{buv,cuv\}$。$R\cup D$ 有十个点对。八对有一边见证，唯一的两边紧集是 $D$，它不能见证 $au,av$。因此该三边集的 locks 正是这两个缺对。对单个菱形用 [`TypeA.gaps`](logs/index.html#BES.TypeA.gaps) 则只得到它的尖端点对 $bc$。把这两种集合都译成“缺对”会导致误计。

[`Sparse.extensionIff`](logs/index.html#BES.Revision.Sparse.extensionIff) 给出三边集能延到五边的充要条件，即另有一个同根主菱形，或者某个缺对已经填入次菱形。反向识别时，新添的每条边与原五个顶点至多交一点，否则得到紧四边集。并集只有两个新顶点，所以两边都含这两个新点。若这个菱形还有相邻边，可再添一边得到紧六边集。其尖端若整个落在 $D$ 内，则两个菱形给出紧四边集。余下选择恰是根上的点对或 $au,av$。因此 [`RowOne.simple`](logs/index.html#BES.Revision.RowOne.simple) 所用的“不能延到五边”与正文 $d=1,h=0$ 一致。

## 2. 哪些点对可以领取长见证的费用

[`RowOne.listedIff`](logs/index.html#BES.Revision.RowOne.listedIff) 从两方面描述第 7 节所列的紧五边集。它由根、主菱形和相应的另一个菱形组成，且该组的主次菱形总数至少三。对次菱形，两个新点分别连到旧五点中除尖端外的三个点，得到六对。对两个主菱形，分别从两个公共点对中各取一点，得到四对。相应的集合等式及基数见 [`Sparse.sixFromSecondary`](logs/index.html#BES.Revision.Sparse.sixFromSecondary)、[`Sparse.fourBetween`](logs/index.html#BES.Revision.Sparse.fourBetween)。正是这两类贡献产生 $6h+4\binom d2$。

代码还用到更一般的 [`Seven.Long`](logs/index.html#BES.Seven.Long)。它要求某个紧五边集 $S$ 满足 $p\in\mathrm{locks}(S)$，存在紧七边集 $T\supset S$，且 $p$ 不全在新增两边的顶点中。对上面列举的五边集，可以先增加一个未用主菱形，若无则增加一个父菱形已在的次菱形。这个新菱形的两个旧点恰是它的尖端。被计费的点对跨越新旧两部分或两个不同的主菱形，不能等于该尖端点对。程序中从具体点对得到这个条件，再用它排除冲突。没有把所有满足 Long 的点对都列为收费对象。

第 7 节允许简单组两缺对间任意实数分配，总量为 28，见 [`RowOne.legal`](logs/index.html#BES.Revision.RowOne.legal) 和 [`RowOne.lemma71`](logs/index.html#BES.Revision.RowOne.lemma71)。恢复采用整数分配，见 [`RowOne.integer71`](logs/index.html#BES.Revision.RowOne.integer71)。第 8 节第一行有时先用逐点上界估算损失。原总量的下界仍由实际权重给出。

## 3. 为什么可以逐层处理请求

[`Ten.Model`](logs/index.html#BES.Ten.Model) 记录一份复制的根、主菱形和映射 $f\colon\mathbb N\to\alpha$，其中 $\alpha$ 是容纳系统的顶点类型。映射在所有自然数上有定义，但相容条件只检查 `forest (3*m)` 中出现的有限多个附着点对。[`Ten.Can`](logs/index.html#BES.Ten.Can) 测试目标点对是否是某个菱形分量的尖端。有这样的菱形时它唯一，两个不同分量会给出 $2+2=4$，见 [`Ten.takeEq`](logs/index.html#BES.Ten.takeEq)。

在形式附着点对 $x$ 上，如果这个测试成功，[`Ten.Fits`](logs/index.html#BES.Ten.Fits) 要求 $x$ 与它产生的两个新点的像集正好是该菱形的四个顶点。尖端有两点，剩余两点必须由新点逐一给出。[`Ten.fitAll`](logs/index.html#BES.Ten.fitAll) 按父节点在前的次序延长映射。因为每步只改动这一步出生的两个形式顶点，以前决定的像集保持不变。[`Ten.modelExists`](logs/index.html#BES.Ten.modelExists) 将这一步用于给定主菱形。[`Model.coherent`](logs/index.html#BES.Ten.Model.coherent) 只要求按主菱形取值为单射。再加族的基数等于主菱形数，由 [`Sparse.completePrimaries`](logs/index.html#BES.Revision.Sparse.completePrimaries) 才能推出全部主菱形都正好出现一次。[`Model.makeMarket`](logs/index.html#BES.Ten.Model.makeMarket) 构造这样的族。

代码的层号 $j$ 是含当前菱形的主理想 $U$ 的大小。请求的边数是 $q=2j-1$，其见证是根加上 $U$ 去掉唯一极大元后剩下的所有菱形。第 1 层是已填的初始主菱形。正文从第 2 层开始提出请求，第 2、3、4 层分别对应 3、5、7 条边，最高层 $3m$ 对应 $K/2-1$ 条边。

| 条件 | 在本层的含义 |
| --- | --- |
| [`Tree.query`](logs/index.html#BES.Tree.query) | $U$ 有唯一极大元，且唯一极大元的每个真祖先已经通过填入测试。 |
| [`Tree.miss`](logs/index.html#BES.Tree.miss)、[`Tree.stop`](logs/index.html#BES.Tree.stop) | 对上一行中未填的极大元计数。第 2 层达到 1 个、第 3 层达到 5 个、第 4 层及以后任一层达到 50 个，就在该层结束后停止。 |
| [`Tree.runs`](logs/index.html#BES.Tree.runs)、[`Model.Req`](logs/index.html#BES.Ten.Model.Req) | 所有较早层均未停，当前理想满足查询且 $j\le3m$。停止层本身仍会被处理。 |

固定一个模型后，按较小的层已经处理完毕作归纳。第 2 层只需初始主菱形。在第 $j$ 层，每个真祖先的层号都严格小于 $j$。若其中有一个未填，当前请求不进入查询。反之，祖先全部已填，两个附着顶点的像已确定。同层的其他请求既不改变这个像，也不影响本层是否已经开始。每个合格理想恰好处理一次后，未填数恰是 miss 的基数。这解释了为何测试可先在所有形式点上定义，却只在已到达的层和祖先齐全的理想上计费。未到达的形式点上预设的映射值不影响此归纳。

仅靠映射的存在不能推出不同请求对应不同点对。[`Model.realize`](logs/index.html#BES.Ten.Model.realize) 对边数受限的已填理想验证实现，[`Req.box`](logs/index.html#BES.Ten.Model.Req.box) 给出每个请求的紧见证和真正的二元点对。[`Req.unique`](logs/index.html#BES.Ten.Model.Req.unique) 处理同一模型，[`Req.different`](logs/index.html#BES.Ten.Model.Req.different) 处理不同主菱形，后者在层号 $(3,2)$ 时带有增长前提。不能直接用它删去简单组缺对与五边请求的重合。[`Model.disHigh`](logs/index.html#BES.Ten.Model.disHigh) 用在实际计数的请求集合上，第二层只有已填请求进入该集合。未填缺对另算。

[`Req.path`](logs/index.html#BES.Ten.Model.Req.path) 从祖先理想出发逐个扩充，[`Req.tall`](logs/index.html#BES.Ten.Model.Req.tall) 给出较大请求所需的延伸。正文引理 10.2 的奇偶端点单独见 [`Paths.endpoints`](logs/index.html#BES.Revision.Paths.endpoints)。令 $s=q+u$、$T=\min(K,2s+8)$，先把总数截到 $T$，然后从 $q$ 每次加二到 $T-u$。当另一份是请求时 $u=j'$ 是它的奇数边数。当恢复的块也固定时 $u=b+j'$，见 [`Sparse.fixedOffset`](logs/index.html#BES.Revision.Sparse.fixedOffset)。这里 $j'$ 与表示层数的 $j$ 不同。

## 4. 点对上的数与核算中的数

令 $F=2D_K+1$，所以正文 $\varepsilon=1/F$。[`Model.factor`](logs/index.html#BES.Ten.Model.factor) 用累计到 $3m$ 层的首列给出 $F$。正文按 $1/150$ 为一单位计费。[`Sparse.weight`](logs/index.html#BES.Revision.Sparse.weight) 是实际整数权重，[`Sparse.assign`](logs/index.html#BES.Revision.Sparse.assign) 再除以 150。

* 在 $P_{\le2}(L)$ 上，实际权重恒为 150。已填的请求不会再增加 30 或 3。
* 在其余点对上，实际权重为 [`Model.low`](logs/index.html#BES.Ten.Model.low) 加 [`Sparse.units`](logs/index.html#BES.Revision.Sparse.units)。前者处理未填缺对，后者按五边请求或跨份请求给 30，按较晚请求给 3。[`Sparse.gapRequests`](logs/index.html#BES.Revision.Sparse.gapRequests) 识别缺对，[`Sparse.levels`](logs/index.html#BES.Revision.Sparse.levels)、[`Sparse.crossDisjoint`](logs/index.html#BES.Revision.Sparse.crossDisjoint) 与 [`Sparse.exactFee`](logs/index.html#BES.Revision.Sparse.exactFee) 核对不同层及额外请求。未填而恰为三边分量中菱形尖端的五边请求已经在 $P_{\le2}(L)$，不能再给 30。
* [`Sparse.credit`](logs/index.html#BES.Revision.Sparse.credit) 是乘上 $F$ 后证明总量下界所用的数。一个已填的请求可以使用两条新边所带来的宽限，即 $2\cdot150\varepsilon F=300$。这个数没有付给尖端点对。

[`Sparse.perPrimary`](logs/index.html#BES.Revision.Sparse.perPrimary) 证明每个主菱形的支出 $150F$ 由该份的收入、主菱形两条边的 300 和一笔至多 150 的根边宽限支付。程序只要到达第 4 层就允许使用根边宽限，见 [`Model.Big`](logs/index.html#BES.Ten.Model.Big)。这比正文只给从未停下的复制本使用这项宽限更宽松，因而合并时也按更大的集合扣重。

若同根有至少两个主菱形且有一个到达第 4 层，在跨份点对中只选一个。[`Sparse.extraCount`](logs/index.html#BES.Revision.Sparse.extraCount) 控制个数，[`Sparse.extraGeometry`](logs/index.html#BES.Revision.Sparse.extraGeometry) 给出所选点对恰在两份主菱形的公共点对之间。[`Model.Cross.off`](logs/index.html#BES.Ten.Model.Cross.off) 排除对原有收费请求的重复使用。根上最多三份，故超计至多 300。已填时两条新边足够，未填时 $30F>300$。[`Sparse.rootCost`](logs/index.html#BES.Revision.Sparse.rootCost) 和 [`Sparse.payOnce`](logs/index.html#BES.Revision.Sparse.payOnce) 按根及全系统求和。最终 [`Sparse.exactTotal`](logs/index.html#BES.Revision.Sparse.exactTotal) 为

$$
(450F-150)e(L)\le F\sum_p w_L(p).
$$

这里 $w_L$ 指整数单位。除以 $150F$ 后正是正文的 $3-\varepsilon$。[`Sparse.sparse101`](logs/index.html#BES.Revision.Sparse.sparse101) 还证明逐点上界和半长支撑。

## 5. 从分配到恢复

[`Eight.Own`](logs/index.html#BES.Eight.Own) 表示有四边块含该点对且没有六边块含它。[`Eight.fast`](logs/index.html#BES.Eight.fast) 表示至少一个四边块可在内部用至多两边见证它。若同时满足这两个条件，正文选择有短见证的四边块。[`Sparse.ruleBoth`](logs/index.html#BES.Revision.Sparse.ruleBoth) 把两行的分摊写成同一表达式，起始半额分别为 14、75。双方都合格时，两次转移都发生。

[`Model.Guard`](logs/index.html#BES.Ten.Model.Guard) 用于给简单组分配权重。长见证的点对和落在四边块中的点对可以是同一紧三边集的两个不同缺对。[`Sparse.noFiveOnEither`](logs/index.html#BES.Revision.Sparse.noFiveOnEither) 证明一个缺对有长见证时，两个缺对都不会落在四边块中。其证明将三边集与五边集共边的情形先行排除，再把三个边不交的集合接成 $4+3+5=12$。据此可以处理未填五边请求和简单组缺对重合的情形。

[`Return.Rules`](logs/index.html#BES.Revision.Return.Rules) 把点对权重、费用上界与块上必须排除的见证分开。[`Sparse.satisfies83`](logs/index.html#BES.Revision.Sparse.satisfies83) 从第二行的实际权重构造这些条件，[`Sparse.gainVia83`](logs/index.html#BES.Revision.Sparse.gainVia83) 得到费用不等式。单次接触的全额支付保留在 [`Return.fourBudgetI`](logs/index.html#BES.Revision.Return.fourBudgetI)、[`Return.fourBudgetII`](logs/index.html#BES.Revision.Return.fourBudgetII) 中。[`Sparse.lemma111`](logs/index.html#BES.Revision.Sparse.lemma111) 通过实际分解与模型选择给出存在性，同时保留 $P_{\le K/2}$ 上的支撑和指定集合外的 $1/5$ 上界。

查看某个辅助引理时应区分两件事。上述对照中有些结果专门核实定义或补查纸面端点。主定理究竟调用哪些声明，可在[对照表](claims.html)筛选“新主证明”，或查[实际依赖闭包](logs/alternative.tsv)。

## 6. 引理 8.2 中的 4 与 12 都能取到

固定两个点 $x,y$，取 $s$ 对互不相交的新点 $u_i,v_i$。在第 $i$ 对上添两条边 $xu_iv_i$ 和 $yu_iv_i$。取 $s=2,3$，分别得到紧四边集和紧六边集。

任取非空子族，设它触及 $t$ 枚菱形。若它含一枚完整菱形，就有 $2t+2$ 个顶点和至多 $2t$ 条边。否则恰有 $t$ 条边，至少有 $2t+1\ge t+2$ 个顶点。两个系统的总边数均小于 12，故都对 12 可容许。

每枚菱形给出五个不同的影子点对。不同菱形中的两边至多交一点，故紧二边集恰是这些菱形。它们都只补上同一对 $xy$。所以

$$
 |P_{\le 2}|=5s+1,\qquad |U|=\binom{2s+2}{2}-(5s+1).
$$

这给出 11 对与 16 对，未覆盖点对恰为 4 对与 12 对。只用块的可容许性和紧性，无法降低这两个上限。若想降低整个块的费用，还须利用它与外部系统的关系。

[Sharp82.lean](extras/Sharp82.lean) 直接调用可容许性和点对扫描的正确性引理。两次有限计算使用 Lean 内核归约。定理 [sharp](extras/index.html#BES.Sharp82.sharp) 将任意顶点类型上的四边块和六边块分别同这两个例子比较。

## 7. 在同一层改变次序会怎样

[Order10.lean](extras/Order10.lean) 将正文的逐个处理写成列表递推。首层把给定的主菱形放进去，第 2 层才开始计请求。每层列出恰有一个极大元的理想，每个理想只看一次。试验顺序可以任意指定。每读一个理想 $I$ 就作三步判断。

1. 先从 $I$ 删去极大元。留下的菱形若有一个还没有填入，就跳过。
2. 否则用已赋的像计算附着点对，将它记为一次请求。即使别处已找到同一个分支，也照常测试。
3. 失败时记一笔未填。成功时立即填入菱形，并把两个新点映到公共点对。整层结束后才按本层的失败数决定是否继续。

这里并未假定当层的所有测试一开始就固定。证明看已经读过的任意一段。此时的已填集合包含前一层结束时的集合，其中每个节点都通过填入测试。如果某理想去掉极大元后各节点都通过测试，剩下的理想至多只有前一层那么大，所以这些节点在本层开始前就已填好。反过来，只要其中有一个没有通过测试，读到本层末尾它也不会变成已填节点。这就证明了 [Prefix.eligible](extras/index.html#BES.Order10.Prefix.eligible)。[Prefix.image](extras/index.html#BES.Order10.Prefix.image) 保证当场计算出的附着点对正是模型中的点对，[Prefix.fresh](extras/index.html#BES.Order10.Prefix.fresh) 保证不覆盖先前的像。

| 新声明 | 核查的量词或结论 |
| --- | --- |
| [initialImages](extras/index.html#BES.Order10.initialImages)、[orderExists](extras/index.html#BES.Order10.orderExists)、[scheduleExists](extras/index.html#BES.Order10.scheduleExists) | 根的赋值、顶点配对规则和枚举都确实存在。 |
| [completion](extras/index.html#BES.Order10.completion)、[orderIndependent](extras/index.html#BES.Order10.orderIndependent) | 先定根的赋值和每个节点的配对规则，再选一个适合所有枚举的模型。 |
| [modelOrder](extras/index.html#BES.Order10.modelOrder)、[realizeModel](extras/index.html#BES.Order10.realizeModel) | 反向从任一相容模型取出配对规则，实际执行任意枚举都重现该模型的请求。 |
| [visitsOnce](extras/index.html#BES.Order10.visitsOnce)、[everyPrefix](extras/index.html#BES.Order10.everyPrefix)、[level](extras/index.html#BES.Order10.level) | 每个候选恰出现一次。任意已读部分的记录和整层的三个集合都与模型吻合。 |
| [exactRun](extras/index.html#BES.Order10.exactRun)、[requests](extras/index.html#BES.Order10.requests)、[actualPairs](extras/index.html#BES.Order10.actualPairs) | 已到达的层、停止层、未填请求及点对的像都吻合。在停止后的层，请求和未填记录均为空。 |
| [compareRuns](extras/index.html#BES.Order10.compareRuns) | 两份枚举的请求、未填、已填集合和继续标志相同。已赋值的每个顶点的像也相同。根以外的初值可以全部不同。 |
| [interleaving](extras/index.html#BES.Order10.interleaving)、[globalLevel](extras/index.html#BES.Order10.globalLevel) | 在同一层交错读取不同主菱形的候选，只需将列表投影到各份。每份的结果与单独执行相同。 |

比较时固定每个节点把两点映到指定点对的次序。允许把这一次序提前选定，因为每个节点只出现一次。没有声称改变顶点配对方式后，实际点对仍逐个相同。

## 8. 从逐次计算到极限

[Weights10.lean](extras/Weights10.lean) 中的 Choices 给出根的像和各主菱形下的顶点配对规则。它不预设请求、停止位置、相容模型或费用界。对每套选择，[selectModels](extras/index.html#BES.Order10.selectModels) 先构造恰好覆盖所有主菱形的模型族。任意枚举都可使用同一族模型。

* [askedForIff](extras/index.html#BES.Order10.askedForIff) 从处理完一层时的记录读取点对。第 2 层恰好给出原来的 early。第 3 层和以后各层恰好给出 request。
* [optionsEq](extras/index.html#BES.Order10.optionsEq) 只读取第 3 层结束时的继续标志，再和同根不同的主菱形配合。因此跨份请求的候选点对集与原证明一致。两个版本在相同的非空集合上用同一个选择函数取一对。若改选另一对，所获点对集合可能不同。
* [paidEq](extras/index.html#BES.Order10.paidEq) 对每个点对证明计算所得权重与 weight 相等，包括在块中转移的 75、短见证的 150、其余请求的 30 或 3。[budgets](extras/index.html#BES.Order10.budgets) 直接用逐次计算所得的权重重述并证明两笔整数预算。
* [sequential](extras/index.html#BES.Order10.sequential) 给出剩余系统的分解和权重。[sequentialLight](extras/index.html#BES.Order10.sequentialLight) 将它用于引理 9.4 的前提。[finite](extras/index.html#BES.Order10.finite) 和 [bound](extras/index.html#BES.Order10.bound) 对所有可容许系统给出有限上界。最后 [sequentialLimit](extras/index.html#BES.Order10.sequentialLimit) 对每个整数 $m\ge2$ 证明

$$
\lim_{n\to\infty}\frac{f_{12m}(n)}{n^2}
=\frac{2D_{12m}+1}{12D_{12m}+4}.
$$

[从证明项读出的依赖路径](extras/paths.log) 中，这一极限经过选取模型、逐次计算、费用相等、块恢复和一般传递。下界共用修订稿的 revisedLower。上界没有引用已有的极限或总上界。反向对应、直接比较两次枚举和跨份交错等结果另行核查。它们是为了说明过程的性质，原主证明、修订主证明和补篇均不依赖这组新增结果。

新增 36 个公开定理的[全部类型和公理](extras/types.log)由 [ReviewChecks.lean](extras/ReviewChecks.lean) 输出。完整包中的构建和重放指令见阅读首页的 Lean 4 工程部分。
