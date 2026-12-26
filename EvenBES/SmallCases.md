# 四边和六边情形的两个有限构造

这是[独立补篇](EvenBES-Templates.pdf)定理 A 中两列小参数的补充论证。下面用同一个删除步骤验证两个已发表的例子。用一个菱形连接点对 $xy$，指取两个全新的点 $u,v$，添边 $xuv,yuv$。记 $p(H)=|P_{\le\lfloor k/2\rfloor}(H)|$。表中 $k$ 表示禁形的边数。

| $k$ | 4 | 6 |
| --- | --- | --- |
| 构造来源 | [Glock 等人的 $T_7$，第 178 至 179 页](https://doi.org/10.1090/bproc/170) | [Glock 等人的 $F_{63}$，定理 1.3 的证明](https://arxiv.org/abs/2403.04474v2) |
| 顶点数 | 9 | 63 |
| 边数 | 7 | 61 |
| $p(H)$ | 18 | 165 |
| $e(H)/(2p(H))$ | $7/36$ | $61/330$ |

## The constructions

Start with $abc$. To attach a diamond at $xy$, take two new vertices $u,v$ and add $xuv,yuv$. All new vertices are distinct.

* For $k=4$, attach one diamond at each of $ab,bc,ca$.
* For $k=6$, first attach two diamonds at each of these three pairs. For a diamond at $xy$, let $z$ be the third vertex of $abc$. Attach two further diamonds at $zu$ and two at $zv$.

Thus the numbers of diamonds are $3$ and $6+24=30$. Each diamond adds two vertices and two edges. This gives the first two counts in each row.

## Deleting the last diamond

Every nonempty family $S$ spans at least $|S|+2$ vertices. To see this, take the last diamond contributing an edge to $S$. Write $T$ for the members of $S$ outside this diamond. If $T$ is empty the assertion is immediate. If only one edge was taken from the diamond, it adds at least two vertices to $V(T)$, so induction gives at least $|S|+3$ vertices. If both edges were taken, then

$$
 |V(S)|=2+|V(T)\cup\{x,y\}|\ge 2+|V(T)|\ge |S|+2.
$$

Equality in this last case holds precisely when $T$ is tight and spans $xy$. In particular, the tight two-sets are exactly the attached diamonds.

A tight four-set must therefore consist of two diamonds, the first spanning the pair at which the second was attached. This is possible only when they have the same attachment pair. Indeed, on the four vertices of a first-round diamond at $xy$, the only attachment pair is $xy$. Both pairs $zu,zv$ need the missing vertex $z$. A second-round diamond has just its two attachment vertices and two new vertices never used for attachment.

There is no repeated attachment in the first construction. In the second, the six vertices of two diamonds with the same attachment pair still span no other attachment pair. For a first-round pair, $z$ is still missing. For a second-round pair, all four new vertices are unused thereafter. A tight six-set would thus require a third diamond at the same pair. This proves admissibility in both cases.

## Counting pairs

Each new diamond adds five shadow pairs. In the first construction its sixth pair is already in $abc$, so $p(H)=3+3\cdot5=18$.

In the second construction, a tight three-set consists of a diamond and an earlier edge covering its attachment pair. Only $abc$ can be such an edge. Indeed, every attachment after the first round uses a pair $zu$ or $zv$ from that round, and no earlier edge covers it. The six first-round diamonds therefore give twelve more pairs $zu,zv$. They are distinct, and attaching the second-round diamonds does not cover any of them. The tip pair of every second-round diamond is one of these twelve. There are no further pairs with witnesses of size at most three. Hence

$$
 p(H)=3+30\cdot5+12=3+6\cdot7+24\cdot5=165.
$$

## 哪些步骤在工程中验证过

* [sparseStep](logs/index.html#BES.Tile.sparseStep) 和 [splitStep](logs/index.html#BES.Tile.splitStep) 证明逐步添菱形保持稀疏性，并刻画新出现的混合紧集。
* [steps4](logs/index.html#BES.Tile.steps4) 与 [steps6](logs/index.html#BES.Tile.steps6) 列出具体顶点。[cert4](logs/index.html#BES.Tile.cert4) 与 [cert6](logs/index.html#BES.Tile.cert6) 核查两条有限计算。[verified](logs/index.html#BES.Tile.verified) 证明这种计算给出可容许性和支撑集上界。
* [four](logs/index.html#BES.Tile.four) 与 [six](logs/index.html#BES.Tile.six) 中的点对集 $P$ 只要求包含全部短见证点对。[saturate](logs/index.html#BES.Templates.saturate) 用打包界和极限值证明取等，见 [sizeFour](logs/index.html#BES.Templates.sizeFour) 与 [sizeSix](logs/index.html#BES.Templates.sizeSix)。上面的英文论证另从紧集分类直接数出点对数。
* 完整包的分步证明保留六边构造及检查条件。每一步先证旧点对已经由先前的集合见证，再算含新点的点对数。由此将一次大计算分成六次加 7 和二十四次加 5。两条 $k\ge8$ 的主证明均不依赖这份小参数计算。
