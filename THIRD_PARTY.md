# 材料与许可

数学核查和修订以给定的 40 页稿及同名 TeX 为准。下列指纹用于区分收到的版本。未在包中另行收录原始文稿、备忘录或第三方论文。

| 输入 | SHA-256 |
| --- | --- |
| EvenBES(1).pdf 与 EvenBES.pdf | `d31b34a80f2df4fad83451afe83c8e3f4115ad68bc1ca337116c13d488ddec2c` |
| EvenBES.tex | `a952168e47ad804a2863d8598f16dec07c08ebe7ff4f87053d0c17811a7d7b17` |
| Verification & Errata Note — EvenBES.pdf | `cbf89e2ec8b901727b122a75637f561e137f892df72120e29b97504d66348a5b` |
| EvenBES-Lean4.zip | `2d4b9060648841af06522c5d60b929d01aa5a3475e6a83fa9a21a4e36e0ba9fd` |

主稿所用文献见英文稿末的九条参考文献及其 DOI 或版本链接。补篇以正文定理为起点，另外注明外部结果。中文稿说明了文字风格参照的材料。原作者信息、原创性与优先权由署名者核实。

中文 PDF 使用 Noto CJK 和 DejaVu 字体子集。见 [Noto](licenses/NotoCJK.txt) 和 [DejaVu](licenses/DejaVu.txt) 的许可说明。依赖图由 Graphviz 的 dot 生成，旁附同名 DOT 文件。网页本地显示数学原文、Lean 源码和输出，不从网络载入脚本或字体。

## 证明工程

包内保留了输入工程的 201 个原始证明模块及匹配证明导读。见 [基线指纹](baseline.sha256) 和 [导读](Matching.zh.md)。新增修订证明模块、补篇和独立规格检查。原包根目录另有十份检查文件。八份未动，扩写的 [CheckTarget.lean](CheckTarget.lean) 与 [Inspect.lean](Inspect.lean) 用于输出和检查新声明的类型及依赖。原工具链与依赖锁文件逐字节保留。可查[直接比较记录](diagnostic/original.log)。有原包时，运行 `python3 diagnostic/original.py /path/to/EvenBES-Lean4.zip` 可按原包内 Lake 的目标清单重新比较，见[脚本](diagnostic/original.py)。证书由 Lean 4.36.0 的 leanexport 产生，含实际引用的 Lean、Mathlib 和依赖库的定义与证明项。导出改变了表示格式。未手工改写导出的外部库证明。

- [Lean 4](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) 的许可见 [Lean.txt](licenses/Lean.txt)。
- [Mathlib 4](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 及其他固定仓库的网址与提交见 [packages.tsv](logs/packages.tsv)。各包的许可证副本依次为[mathlib](licenses/mathlib.txt)、[plausible](licenses/plausible.txt)、[LeanSearchClient](licenses/LeanSearchClient.txt)、[importGraph](licenses/importGraph.txt)、[proofwidgets](licenses/proofwidgets.txt)、[aesop](licenses/aesop.txt)、[Qq](licenses/Qq.txt)、[batteries](licenses/batteries.txt)、[Cli](licenses/Cli.txt)。构建依赖清单不能用来推断某个定理使用全部库。
- [Nanoda](https://github.com/ammkrn/nanoda_lib) 是另行运行的 Rust 检查器。随附配置、导出数据和复核日志。包内不含其可执行文件，也不含 Lean 安装或 Git 仓库。
