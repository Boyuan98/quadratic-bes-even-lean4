# 无冲突打包的离散证明导读

这份导读对应 [GreedyMatching.lean](GreedyMatching.lean) 的 `BES.Greedy.matching` 以及 [PackAll.lean](PackAll.lean) 的 `BES.Construct.packAll`。除非另有说明，声明都在 `BES.Greedy` 中。可在[离线索引](logs/index.html) 中按末段名称检索，或直接读 [Lean 打印的所有类型](logs/display/all-types.log)。导读中的变量局限于本证明，特别是 $D=n^r$ 与论文第 4 节的菱形数无关。

## 1　把紧见证问题转成整份模板问题

给定 $k\ge2$ 和可容许的非空三元系统 $F$，用 $P=P_{\le\lfloor k/2\rfloor}(F)$ 表示保留对。目标为

$$
\forall b<\frac{|F|}{2|P|},\quad
\exists N,\quad \forall n\ge N,\quad
\frac{g_k(n)}{n^2}>b ,
$$

其中 $g_k(n)$ 是可容许系统的最大边数，故同式也适用于原题极值。分母非零，因为每条边的三个点对都在 $P$。如果两份恰好共有两个顶点，仅让它们避免共用保留对仍有危险。一份的五边紧集可能在另一份的一边紧集上接触，第一份却无需保留这个点对。[反例](Counterexample.lean) 对 $k=8$ 验证了这一点。具体取 $F=\{abc,bxy,cxy,auv,xuv\}$。第二份把自己的 $a,b$ 接到第一份的 $b,u$，其余点全新。公共对只在第二份被保留，但取第一份全部五边和第二份前三边，正好是十点八边。

[PackLift.lean](PackLift.lean) 先把这份模板换成 $(F',P')$。一次随机提升使比值 $|F'|/|P'|$ 的损失任意小，同时每个至多 $k$ 条边的紧见证内部的全部点对都在 $P'$。具体采用 $d=1,\ \beta=\lfloor k/2\rfloor$。这是 `profitableCopies` 的另一项应用。跨份紧见证必须至少有 $2\beta+2>k$ 条边。原模板的每一份保持可容许，推出 $F'$ 也可容许。`upgraded` 单独提供了 $\beta=1$ 时所需的分支。

固定提升后的模板，记顶点数为 $s=r+2$，保留对数为 $j\ge1$。以所有到 $[n]$ 的单射为候选。每个候选 $i$ 有支撑 $V_i$ 和保留对集 $J_i$。把单射本身作为索引，不对同像单射求商。记

$$
V(S)=\bigcup_{i\in S}V_i,\qquad J(S)=\bigcup_{i\in S}J_i .
$$

后面的匹配引理只用到 [Board](GreedyBase.lean) 以及 [Board.Regular](GreedyBoard.lean) 中的条件。

- $r,j\ge1,\ k\ge2,\ n\ge rk+2$。候选集合 $I$ 有限非空，每个 $|V_i|=r+2,\ J_i\subseteq\binom{V_i}2,\ |J_i|=j$。
- 任给点集 $U$，支撑包含在 $U$ 中的候选不超过 $|U|^{r+2}$。
- 每个点对恰被 $g\le2jn^r$ 个候选保留。每个候选参加的 $q$ 元极小冲突数为 $h_q$，与候选无关。这里的正则性对每个 $n$ 分别成立，允许 $g,h_q$ 随 $n$ 变化。

称 $C$ 为**极小冲突**，是指 $3\le |C|\le k$ 且

$$
 |V(C)|=r|C|+2,\qquad
 |V(A)|>r|A|+2\quad (A\subsetneq C,\ |A|\ge2).
$$

选择 $M$ 要满足下列两个条件。`Indep` 要求任意两份的保留对集不交且 $M$ 不包含极小冲突。`Wide` 要求 $M$ 的每个大小在 $2$ 和 $k$ 之间的子集 $C$ 满足 $|V(C)|\ge r|C|+2$。它们的分工很重要，贪心过程一直保持前者，最后一次删除保证后者。

[CopyRegular.lean](CopyRegular.lean) 用置换群对单射、点对的作用证明两个度数恒定，并双计数 $g\binom n2=|I|j$。由 $|I|=n^{\underline{s}}$ 得 $g\le2jn^r$。给定

$$
0<c<a_0<b_0<\frac1{2j},
$$

`matching` 的结论是存在只依赖这些参数和 $r,k,j$ 的阈值。对每个达到阈值的 $n$ 及每个满足上述条件和 $a_0 n^2D\le |I|b_0$ 的系统，存在满足两条件且 $|M|>cn^2$ 的选择。单射给出的具体候选满足这个数量条件。[CopySupply.lean](CopySupply.lean) 从
$n\cdot n^s\le n\cdot n^{\underline{s}}+s^2n^s$ 推出该事实。

## 2　从极小性得到少一个新点的估计

[GreedyGeometry.lean](GreedyGeometry.lean) 用并集的基数先证明四个事实。

1. 固定 $i\in C$，余下成员合计在 $V_i$ 外引入 $r(|C|-1)$ 个点。若固定 $A\subsetneq C,\ |A|\ge2$，余下成员只可在 $V(A)$ 外引入至多 $r|C\setminus A|-1$ 个点。这就是 `cut` 和 `grow`。
2. 极小冲突中任意两份至多相交一点。因为这两份构成真子族，其并至少为 $2r+3$。
3. 每个 $i\in C$ 与其余成员支撑之并至少相交三点。删去它以后，真子族的并至少有 $r(|C|-1)+3$ 个点，代入容斥即得。
4. 给定非空 $B\subseteq C\setminus\{i\}$，至少有 $r|B|$ 个点落在 $V(B)\setminus V_i$。只有 $B=C\setminus\{i\}$ 才取等。这由 $\{i\}\cup B$ 是否为真子族决定。

固定已知点集 $W$，若一类候选子族各自在 $W$ 外至多引入 $a$ 个点，并且 $a\le n,\ |W|+a\le L$，则总数至多

$$
 n^a\,B_r(L),\qquad B_r(L)=2^{L^{r+2}} .
$$

把新点扩成 $a$ 元集，再从其与 $W$ 的并中选择候选的子集即可。`Board.Regular.count` 给出此界。固定一份后得到 $h_q\le B_r(r+2+rk)n^{r(q-1)}$。固定两份以上时，第一项事实让幂次再低一阶。若只固定一份，但其余点还碰到已知支撑中该份以外的点，也会低一阶。后面的误差估计用到的正是这个差别。

## 3　用联合事件描述一步的变化

记 $\Delta=1/n^2,\ D=n^r$。从空集开始，一步中对每个 $f\in I$ 赋予尝试概率 $\Delta/D$，剩余概率不动。由于 $|I|\le n^{r+2}$，这给出合法的有限分布。`Free(M,f)` 表示 $J_f$ 与 $J(M)$ 不交，且没有包含 $f$ 的极小冲突其余成员都在 $M$。仅当此条件成立时才加入。$j\ge1$ 保证已选的候选不会再次被接纳。[GreedyLaw.lean](GreedyLaw.lean) 以正的归一化线性泛函表示期望，[GreedyStep.lean](GreedyStep.lean) 直接定义步进和有限迭代，证明分布支撑在 `Indep` 上。

令 $M$ 服从第 $t$ 步的分布。写 $\mathcal R(X,Y)$ 表示 $Y\subseteq M$ 且每个 $i\in X$ **分别**对 $M$ 可加。跟踪

$$
 m_t(X,Y)=D^{|Y|}\Pr_t[\mathcal R(X,Y)] .
$$

测试 `Test(X,Y)` 的前提为 $X\cup Y$ 的任两份相交至多两点，$Y$ 满足 `Indep`，并且每个 $i\in X$ 对 $Y$ 可加。这些前提推出 $X\cap Y=\varnothing$。允许 $X$ 内部共用保留对，也允许 $X$ 中的候选不能同时加入。

令 $L_t(X,Y;f)$ 为 $D^{|Y|}$ 乘以下列事件的概率。当前满足 $\mathcal R(X\cup\{f\},Y)$，但加入 $f$ 使 $X$ 中至少一份不再可加。对任意 $X,Y$，[GreedyFlow.lean](GreedyFlow.lean) 的 `flow` 是精确等式

$$
\begin{aligned}
m_{t+1}(X,Y)-m_t(X,Y)&=\Delta(G_t-R_t),\\
G_t&=\sum_{f\in Y}
  \left[m_t(X\cup\{f\},Y\setminus\{f\})
       -L_t(X,Y\setminus\{f\};f)\right],\\
R_t&=\frac1D\sum_{f\in I} L_t(X,Y;f).
\end{aligned}
$$

第一项的 $\Delta/D$ 中的 $1/D$ 被已选集合大小由 $|Y|-1$ 变为 $|Y|$ 抵消。第二项保留 $1/D$。取 $X=\varnothing$ 并作归纳，得到对**所有** $Y$，甚至非测试集合，都有

$$
 D^{|Y|}\Pr_t[Y\subseteq M]\le (t\Delta)^{|Y|}.
$$

这条 `cap` 界可用于任何附加见证。它不假设不同候选的接纳相互独立。

## 4　为什么一个损失只计一次

假设 $t\Delta\le T,\ T\ge1$。一次加入 $f$ 使 $X$ 失去可加性，可以有两类原因。

- 某个 $p\in J(X)\cap J_f$ 被占用。标记为 $p$，哪怕它属于 $X$ 的多份候选，也只列一次。
- 对 $i\in X$，有极小冲突 $C\ni i,f$，$i\ne f$，且 $B=C\setminus\{i,f\}\subseteq M$。标记为 $(i,C)$。

[GreedyHit.lean](GreedyHit.lean) 的 `bill` 从所有可用标记中选**一个**。`ticket` 同时要求确实发生损失和选中这个标记。`fee` 是乘上 $D^{|Y|}$ 后的概率。[GreedyBills.lean](GreedyBills.lean) 按点对或 $(i,|C|)$ 求和，精确分解 $R_t$。下面的估计解释为何可以用更易计算的矩替换分解中的各项。

### 4.1　一般位置下的唯一性

记 $S=X\cup Y$。对点对标记，要求 $V_f\cap V(S)=p$。于是 $f$ 只可能共用点对 $p$，不可能与已有点集组成含 $f$ 的极小冲突，因为极小冲突的每一份都与其余成员的顶点并集至少相交三个点。$(X\cup\{f\},Y)$ 仍是测试，$|J(X\cup\{f\})|=|J(X)|+j-1$。见 `addPay` 和 `paidUnique`。

对 $(i,C)$ 标记，要求
$$
 (V(C)\setminus V_i)\cap V(S)=\varnothing .
$$
这就是 `Fresh`。此时 $C\setminus\{i\}$ 与 $S$ 没有公共候选，每个新成员与 $V(S)$ 至多交一点。关键结论为 $S\cup C$ 内任何不全在 $S$ 中的极小冲突 $C'$ 都只能是 $C$。[GreedyRoot.lean](GreedyRoot.lean) 的 `Fresh.unique` 如下证明。

1. 令 $B'=C'\setminus S\ne\varnothing$。若 $C'\cap S=\varnothing$，则 $C'$ 是 $C$ 的真子族，违背极小性。由一般位置和第 2 节第 4 项，
   $$
   |V(C')\setminus V(C'\cap S)|\ge |V(B')\setminus V_i|\ge r|B'|.
   $$
   若 $|C'\cap S|\ge2$，对 $C'$ 使用 `grow` 即矛盾。
2. 设 $C'\cap S=\{u\}$。对 $C'$ 用 `cut`，上面两处都必须取等，故 $B'=C\setminus\{i\}$，两差集也相等。于是 $V_i$ 上被其他冲突成员使用的至少三个点全在 $V_u$ 上。$S$ 内两份至多相交两点，所以 $u=i$。

因此 $(X\cup\{f\},Y\cup B)$ 仍是测试。唯一新增的极小冲突 $C$ 同时含 $i,f$ 这两个待加成员，无法靠 $Y\cup B$ 加其中某一个凑齐。[GreedyExpand.lean](GreedyExpand.lean) 证明三个参数的变化为 $(+1,q-2,j)$，这里依次记录 $|X|,|Y|,|J(X)|$，而 $q=|C|$。`linkUnique` 验证在 $Y\cup B$ 上没有别的标记。

### 4.2　实际状态比已指定的集合更大

令 $B=\varnothing$ 对应点对标记，另一种情形取上面的 $B$。唯一性只在 $Y\cup B$ 上成立，实际的 $M$ 可能还提供另一个原因。固定 $i,f$ 和必须已选的集合 $Y'$，对所有额外冲突考察

$$
 A=C\cap(\{i,f\}\cup Y'),\qquad a=|C\setminus A|\ge1.
$$

因为 $|A|\ge2$，`grow` 给出至多 $ra-1$ 个新点，故此层只有常数乘 $n^{ra-1}$ 种可能。额外指定的 $a$ 份须全已选。`cap` 让乘上 $D^{|Y'|}$ 后的概率至多为 $T^{|Y'|+a}/D^a$。相乘后剩 $1/n$。对所有层和 $i$ 求和即可。[GreedySpill.lean](GreedySpill.lean) 的 `extra` 与 `moveCost` 及 [GreedyClean.lean](GreedyClean.lean) 的 `Unique.bounds` 给出

$$
0\le m_t(X\cup\{f\},Y\cup B)-D^{|B|}\operatorname{fee}(f,\text{标记})
\le \frac{\operatorname{spill}(r,k,L,T)}{n}.
$$

这里 $L$ 同时支配 $|X|$ 和 $|Y\cup B|$。增益公式里 $f\in Y$ 被移回待加集合时，测试前提已排除固定部分产生的所有冲突，只有上述额外冲突可能造成损失。

### 4.3　一般位置以外的项

若点对标记还碰到另一个旧点，则新点至多 $r-1$ 个。候选数除以 $D$ 后得到 $O(1/n)$。极小冲突情形要更仔细，因为其中可能已经有一些成员在 $Y$。取

$$
 a=|(C\setminus\{i\})\setminus Y|.
$$

测试前提保证 $a\ge1$。若只有 $i$ 固定，一般位置失败会额外占用旧点。若 $C$ 内有成员在 $Y$，可直接用 `grow`。两种情形都至多引入 $ra-1$ 个新点。对已发生损失的项，除被尝试的 $f$ 外还要有 $a-1$ 份进入已选集合。加上 $R_t$ 中的 $1/D$，总共有 $D^{-a}$ 的因子。比较式中对应项的分母为 $D^{q-1}$，同样足够。[GreedyDirty.lean](GreedyDirty.lean)、[GreedyRare.lean](GreedyRare.lean) 及 [GreedySlice.lean](GreedySlice.lean) 对两边的误差分别计入上界。所有 $O(1/n)$ 在源码中都有只依赖固定参数、测试规模和 $T$ 的显式系数。

## 5　离散比较序列和矩的递推

令 $x=|X|,\ y=|Y|,\ u=|J(X)|$。比较值写成 $P(x,y,u)=z^y w^u v^x$。取

$$
\rho=\frac gD,\qquad
\gamma_q=\frac{(q-1)h_q}{D^{q-1}},\qquad
H(z)=\sum_{q=3}^{k}\gamma_q z^{q-2},\qquad A=w^jv.
$$

从 $(z,w,v)=(0,1,1)$ 出发，每步增加 $\Delta(A,-\rho A,-vAH(z))$。没有取微分方程的解或预设收敛。空测试和 $t=0$ 的所有测试都与这种初值一致。$k=2$ 时求和为空。

写出这个乘积的一阶增量系数，

$$
\begin{aligned}
S(x,y,u)={}&y\,P(x+1,y-1,u+j)\\
 &-u\rho\,P(x+1,y,u+j-1)\\
 &-x\sum_{q=3}^{k}\gamma_q P(x+1,y+q-2,u+j).
\end{aligned}
$$

$y=0$ 的首项直接为零，Lean 用自然数减法，避免了负指数。三项分别对应把一份已选成员移回待加集合、占用一个不同的保留对、完成一个极小冲突。最后一项的 $q-1$ 来自选定 $i,C$ 后 $f$ 的 $q-1$ 个选择。每项需另有 $q-2$ 份已选，并计入 $R_t$ 的 $1/D$。

[GreedyPairRate.lean](GreedyPairRate.lean)、[GreedyLinkRate.lean](GreedyLinkRate.lean) 先处理同一标记所在的整行。[GreedyVelocity.lean](GreedyVelocity.lean) 汇总各行。若旧时刻总规模至多 $\ell+k$ 的测试都与比较值相差至多 $\eta$，则对规模至多 $\ell$ 的一个测试有

$$
 |G_t-R_t-S|\le \ell C\eta+\frac{B_\ell}{n}.
$$

其中 $C=1+2j^2+|\{3,\ldots,k\}|\,\gamma_{\max}$，$\gamma_{\max}=k B_r(r+2+rk)$。这里 $B_\ell$ 代表 `bias`，与点集计数的 $B_r(L)$ 分开理解。一步前后的三个坐标都在 $[0,1]$ 时，[GreedyTaylor.lean](GreedyTaylor.lean) 以乘积估计控制一阶余项。[GreedyLocal.lean](GreedyLocal.lean) 的 `localError` 对 $e_t=|m_t-P_t|$ 得到

$$
 e_{t+1}(X,Y)\le e_t(X,Y)+
 \Delta\left(\ell C\eta+\frac{C_\ell}{n}\right),
 \qquad C_\ell=\operatorname{bias}+\operatorname{remainder}.
$$

右侧需要更高阶的旧矩。只知道低阶矩，反复套用这个不等式并不能推出所需的逼近。

## 6　如何处理任意高阶的误差

[GreedyBarrier.lean](GreedyBarrier.lean) 对所有规模同时维护
$$
 e_t(X,Y)\le\varepsilon R^{|X|+|Y|}.
$$
记 $R_0=4T,\ P_*=C(2R_0)^{k+1}+1$。先在 $R_0\le R\le2R_0$ 的区间中做一步估计。

1. `finiteWindow` 对给定 $\varepsilon>0$ 选取统一的 $N$，使得对所有 $n\ge N$、所有自然数 $\ell$，至少有
   $$
    C_\ell/n\le\varepsilon \qquad\text{或}\qquad
    1\le\varepsilon 2^\ell.
   $$
   这是因为第二个不等式只会在有限多个 $\ell$ 上失败。对那些 $\ell$ 取常数和即可。无须假设 $C_\ell$ 随 $\ell$ 缓慢增长。
2. 规模 $\ell=0$ 的误差始终为零。在第一种情形且 $\ell\ge1$ 时，旧界给出 $\eta=\varepsilon R^{\ell+k}$。用二项式的一阶下界，
   $$
   \varepsilon R^\ell+\Delta\left(\ell C\varepsilon R^{\ell+k}+\varepsilon\right)
   \le \varepsilon(R+\Delta P_*)^\ell .
   $$
   在第二种情形，对下一步直接用 $e_{t+1}\le T^\ell\le\varepsilon(2T)^\ell$。两种情形都使 $R$ 只需增加 $\Delta P_*$。
3. 取短时间长度 $\sigma=R_0/(2P_*)$。从 $R_0$ 出发可推进至多 $2\sigma$，始终 $R\le2R_0$。为回到 $R_0$，先以 $\varepsilon^2$ 代替所需的 $\varepsilon$ 推进，再把误差的两个上界相乘，
   $$
   e_t^2\le\varepsilon^2 R^\ell T^\ell\le\varepsilon^2 R_0^{2\ell}.
   $$
   `Barrier.reset` 因而恢复 $\varepsilon R_0^\ell$。

[GreedyOrbit.lean](GreedyOrbit.lean) 和 [GreedyUniform.lean](GreedyUniform.lean) 将有限时间分成若干段。`splitTime` 在 $\Delta\le\sigma$ 时处理离散步数造成的取整。`shortUniform` 对段数归纳，向上一层所需的精度取平方。由于固定 $T$ 仅需有限段，`uniform` 得到与候选系统无关的统一阈值。结论适用于 $t\Delta\le T$ 且比较序列从起点至第 $t$ 步都在单位立方体中的时刻。

## 7　到达任意目标并提取一次成功选择

取 $b_0<Z<1/(2j)$。[GreedyGuard.lean](GreedyGuard.lean) 中
$$
 U=1+2j+|\{3,\ldots,k\}|\,\gamma_{\max}
$$
控制比较序列的速度。只要当前 $z\le Z$ 且 $\Delta$ 充分小，下一步仍在单位立方体，且保持
$$
 w=1-\rho z,\qquad v\ge\exp(-2Uz).
$$
第一式直接由两个增量相消。第二式用 $0\le2a\le1$ 时 $1-a\ge\exp(-2a)$，其中 $a=\Delta A H(z)$。因为 $0\le\rho\le2j$，到达目标之前一直有
$$
 A\ge \iota=(1-2jZ)^j\exp(-2U)>0.
$$
[GreedyReach.lean](GreedyReach.lean) 的 `reachLarge` 取 $T=Z/\iota+1$。每次 $z$ 至少增加 $\Delta\iota$，故存在 $t\Delta\le T$ 使 $z_t\ge Z$，并满足上述单位立方体条件。

取 $\varepsilon=(Z-b_0)/(4T)$，应用统一逼近。对每个 $i$ 取单点测试 $(\varnothing,\{i\})$，有
$$
 D\Pr_t[i\in M]\ge z_t-\varepsilon(4T)\ge b_0,
 \qquad \mathbb E_t|M|\ge |I|b_0/D\ge a_0n^2.
$$

还要处理不满足 `Wide` 的子族。令 $W(M)$ 为大小 $2\le q\le k$ 且支撑至多有 $rq+1$ 个点的子族数。支撑计数给出每层至多 $n^{rq+1}B_r(rk+1)$ 个子族。每个子族都入选的概率至多 $T^q/D^q$，故

$$
 \mathbb E_t W(M)\le (k+1)B_r(rk+1)T^k n .
$$

[GreedyRemove.lean](GreedyRemove.lean) 的 `cleanUp` 从每个坏子族中取一个成员，再同时删除被选来删除的成员。`Indep` 对子集封闭，删除至多 $W(M)$ 份后获得 `Wide`。当 $n$ 充分大时，$\mathbb E_t[|M|-W(M)]>cn^2$。`extract` 由此得到所需集合。这里只需对差取一次平均，整个过程没有调用额外的浓缩定理。

## 8　从选择恢复原题

[CopyContact.lean](CopyContact.lean) 与 [CopyUnion.lean](CopyUnion.lean) 检验合并。`Wide` 的二元情形排除两份共用三个点，故三元边不重。取边并集中的任意 $1\le m\le k$ 条边，设来自 $q$ 份，其中各部分边数 $m_i\ge1$。每部分至少用 $m_i+2$ 个点。完整支撑的总重复次数是各自顶点数之和减并集大小，至多为 $2q-2$。取子集时重复次数不会增加，所以至少用了 $m+2$ 个点。

若跨份而恰取等号，则每部分都紧，支撑之并恰有 $rq+2$ 个点，且每个重复出现的点都在相应的各个部分中。取一个至少有两份、支撑达到等号的包含极小子族。其大小若至少为三就构成极小冲突。若大小恰为二，共有的两个点同时出现在这两份的紧见证中，由最开始的提升，它们的点对会被两份共同保留。两种情形都违反 `Indep`。于是所有至多 $k$ 条边的紧见证只可能来自单份。单份自身可容许，排除 $m=k$ 时恰紧的情形。

[PackDense.lean](PackDense.lean) 的 `mergeCopies` 用 `card_biUnion` 及边不交把大小转为 $|M|\cdot|F'|$，再嵌入 `Fin n`。任取 $b<|F|/(2|P|)$，先把提升损失选得足够小，再取 $\max(0,b/|F'|)<c<1/(2|P'|)$。以上过程适用于**每个**充分大的 $n$。这正是 `packAdmissible` 的量词。最后用可容许极值不超过原极值，得到 `packAll`。

[主定理](Paper.lean) 用 `lower11`、`upper11` 和 `squeeze11` 合并所有偶数 $k\ge8$ 的两侧界。[实际依赖路径](logs/paths.tsv) 与[证明闭包](logs/main.tsv) 可以检查这条完整路线确实用于主定理。

### 直接复核

在工程中导入 `Paper` 后，可以依次核对匹配存在性、具体模板、一般可容许输入和最终下界的公理。

```lean
import Paper
#print axioms BES.Greedy.matching
#print axioms BES.Greedy.Mold.pack
#print axioms BES.Construct.packAdmissible
#print axioms BES.Construct.packAll
#print axioms BES.lower11
```
