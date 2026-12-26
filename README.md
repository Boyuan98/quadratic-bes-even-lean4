# Even edge counts in the quadratic Brown–Erdős–Sós problem

[English](#english) | [中文](#中文)

---

<a name="english"></a>
## English

This repository contains the revised manuscript and the complete **Lean 4 formalization** for the paper *"Even edge counts in the quadratic Brown–Erdős–Sós problem"*.

### Overview

Let $f^{(3)}(n; k+2, k)$ be the maximum number of triples on $n$ vertices such that every $k$ of them span at least $k+3$ vertices, and let
$$\pi(k) = \lim_{n \to \infty} \frac{f^{(3)}(n; k+2, k)}{n^2}.$$

Answering Question 5.1 of Chao, Huang, and Liu, we completely determine $\pi(k)$ for every fixed even integer $k \ge 8$:

### Main Results

**Theorem 1.1.** For each even integer $k \ge 8$,
$$\pi(k) = \begin{cases} 3/16 & \text{if } 3 \nmid k, \\ 2/11 & \text{if } k \equiv 6 \pmod{12}, \\ \dfrac{2D_k + 1}{12D_k + 4} & \text{if } 12 \mid k, \end{cases}$$
where $D_k = \sum_{j=1}^{k/4} F(j, 1)$ counts the diamonds in the ideal-extension construction (Section 4).

| $k$ | $12$ | $24$ | $36$ |
| :--- | :---: | :---: | :---: |
| $D_k$ | $15$ | $41715$ | $1378151859$ |
| $\pi(k)$ | $31/184$ | $83431/500584$ | $2756303719/16537822312$ |

**Corollary 1.2.** As $k \to \infty$ through multiples of $12$, $\pi(k)$ decreases strictly to $1/6$ with
$$\pi(k) - \frac{1}{6} = \frac{1}{36D_k + 12} = \exp\left(-\frac{k}{4}\log k + O(k)\right).$$
The subsequential limits of $\pi(k)$ as $k \to \infty$ through even integers are exactly $1/6$, $2/11$, and $3/16$.

### Repository Structure

* **`paper/`** — Revised manuscript (`EvenBES-Revised.pdf`, `EvenBES-Revised.tex`), templates supplement, and Chinese revision notes.
* **`EvenBES/`** — Full Lean 4 formalization (including a direct formal proof of the packing bound), verification scripts (`verify.sh`, `reproduce.sh`), and offline HTML reading guide (`EvenBES/START.html` and `EvenBES/README.md`).
* **Releases** — Contains the large proof certificate (`certificate/proof.jsonl`, ~351 MB) excluded from Git due to GitHub's 100 MB file limit.

### Verification

To verify the Lean 4 formalization locally:
```bash
cd EvenBES
./verify.sh
```

---

<a name="中文"></a>
## 中文

本仓库包含论文 *《Even edge counts in the quadratic Brown–Erdős–Sós problem》*（二次 Brown–Erdős–Sós 问题中的偶数边数情形）的修订稿以及完整的 **Lean 4 形式化证明**。

### 研究简介

设 $f^{(3)}(n; k+2, k)$ 表示 $n$ 个顶点上满足“任意 $k$ 条边至少张成 $k+3$ 个顶点”的 3-一致超图的最大边数，其二次极限密度定义为：
$$\pi(k) = \lim_{n \to \infty} \frac{f^{(3)}(n; k+2, k)}{n^2}.$$

本文回答了 Chao、Huang 与 Liu 提出的问题（Question 5.1），完全确定了所有偶数 $k \ge 8$ 的极限密度 $\pi(k)$。

### 主要结果

**定理 1.1**：对任意偶数 $k \ge 8$，有
$$\pi(k) = \begin{cases} 3/16 & \text{若 } 3 \nmid k, \\ 2/11 & \text{若 } k \equiv 6 \pmod{12}, \\ \dfrac{2D_k + 1}{12D_k + 4} & \text{若 } 12 \mid k. \end{cases}$$
其中当 $12 \mid k$ 时，整数 $D_k = \sum_{j=1}^{k/4} F(j, 1)$ 由第 4.1 节的递推式定义，用于计数菱形构造中的菱形数量。前三个 12 的倍数对应的精确值如下：

| $k$ | $12$ | $24$ | $36$ |
| :--- | :---: | :---: | :---: |
| $D_k$ | $15$ | $41715$ | $1378151859$ |
| $\pi(k)$ | $31/184$ | $83431/500584$ | $2756303719/16537822312$ |

**推论 1.2**：当 $k$ 沿 12 的倍数趋于无穷时，$\pi(k)$ 严格单调递减趋近于 $1/6$，且收敛速度满足：
$$\pi(k) - \frac{1}{6} = \frac{1}{36D_k + 12} = \exp\left(-\frac{k}{4}\log k + O(k)\right).$$
当 $k$ 沿偶数趋于无穷时，$\pi(k)$ 的子列极限恰好为 $1/6$、$2/11$ 与 $3/16$。

### 仓库结构

* **`paper/`**：论文英文主稿（`EvenBES-Revised.pdf` / `.tex`）、补篇及中文修订说明。
* **`EvenBES/`**：完整的 Lean 4 形式化证明代码（包含第 2 节 packing 界的直接形式化证明）、自动化核验脚本（`verify.sh`、`reproduce.sh`）以及离线网页导读（`EvenBES/START.html` 与原详细目录 `EvenBES/README.md`）。
* **Releases**：存放因超过 GitHub 100 MB 单文件限制而单独托管的完整证明证书（`certificate/proof.jsonl`，约 351 MB）。

### 本地复现与验证

进入 `EvenBES` 目录运行校验脚本即可：
```bash
cd EvenBES
./verify.sh
```
