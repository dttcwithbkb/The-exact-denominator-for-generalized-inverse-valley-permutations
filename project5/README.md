# 项目 5　广义逆谷排列的精确分母

**猜想 5.11 的全参数陈述和论文定理 1.1 已通过 Lean 4 验证。** William T. Dugan、GaYee Park 与 Jesse Selover 在 [arXiv:2612.29788v1](https://arxiv.org/abs/2612.29788v1) 第 17–18 页提出该猜想。项目的原始研究日期为 2026 年 12 月 28 日 UTC。

对任意非负整数 $i,j$，令 $V_{i,j}(x)$ 按长度计数满足 Rajchgot 指数与逆序数之差为 $i$、与主指标之差为 $j$ 的非空排列。已证明

$$
V_{i,j}(x)=\frac{N_{i,j}(x)}{(1-2x)^{i+1}(1-x)^j},\qquad
N_{i,j}\in\mathbb Z[x],\qquad \deg N_{i,j}\le 3i+\max(1,3j).
$$

原猜想要求给出指定分母的表示。定理 1.1 进一步证明分子与分母在有理数域上互素，因而该分母已经既约。

## Lean 验证结果

- **数学结论。** [主定理](verification/DPS/Main.lean)从排列的原始统计量出发，覆盖 $i=0$ 和 $j=0$。极点主项、最终系数公式、分拆恒等式和第 7 节手算公式也已证明。其中 $x=1$ 处的极点结论只适用于 $j>0$。
- **原证明方法。** 原稿在最后一次非纪录上升后切分，若没有这类上升则在首字母后切分。Lean 验证了[标记串扩张双射](verification/DPS/Expansion.lean)、[尾部递推](verification/DPS/Tail.lean)和[短前缀校正](verification/DPS/Correction.lean)。主定理另用末秩递推证明。[定理 6.1](verification/DPS/Partition.lean)采用分层递推和间隙计数，未单独形式化原稿中略去各段长度所构造的双射。
- **验证限制。** Lean 证明不依赖实验数据。Python 和 C++ 程序的实现、文献检索的完备性均未形式化。论文仍待独立同行审阅，学术原创性与优先权尚待独立确认。

Lean 4.37.1 和 Mathlib 环境下，46 个项目模块均通过构建、逐文件检查和内核重放。对 348 条项目定理执行 `#print axioms`，传递公理的并集为 `propext`、`Classical.choice`、`Quot.sound`。

| 核查内容 | 文件 |
| --- | --- |
| 完整 Lean 证明与配置 | [源码目录](verification/DPS/) · [入口](verification/DPS.lean) · [工具链](verification/lean-toolchain) · [依赖清单](verification/lake-manifest.json) |
| 形式化范围与复现 | [验证报告](verification/README.md) · [数学命题对应表](verification/CORRESPONDENCE.md) · [初始设计](LEAN.md) |
| 实际编译与内核检查 | [构建日志](verification/logs/build.txt) · [逐文件日志](verification/logs/files.txt) · [内核重放](verification/logs/replay.txt) |
| 公理审计 | [检查指令](verification/Audit.lean) · [完整输出](verification/logs/axioms.txt) · [检查汇总](verification/logs/audit.txt) |

## 论文与研究记录

| 需要核对的内容 | 文件 |
| --- | --- |
| 英文研究论文及完整证明 | [9 页 PDF](output/pdf/rajchgot.pdf) · [LaTeX 源码](paper/rajchgot.tex) |
| 中文主定理、证明和推论 | [RESULT.md](RESULT.md) |
| 各候选的数学陈述、入选与排除依据 | [SELECTION.md](SELECTION.md) · [原始文献清单](source/README.md) |
| 冻结的原题、约定与背景 | [TARGET.md](TARGET.md) |
| 过程、失败路线、阶段结果与决策 | [PROCESS.md](PROCESS.md) |
| 文献归属、复检与访问限制 | [ORIGINALITY.md](ORIGINALITY.md) · [检索快照](records/) |
| 数学自审，含原文小参数差异 | [AUDIT.md](AUDIT.md) |
| 复现方法、实验程序与数据 | [REPRODUCE.md](REPRODUCE.md) · [代码](code/) · [数据](data/) |

## 版本记录

1. [选题冻结](https://github.com/dttcwithbkb/open-conjecture-research/commit/5450360c4d13f480d6301e07a449d82a5078d480)确定了研究目标和筛选报告。
2. [原始成果冻结](https://github.com/dttcwithbkb/open-conjecture-research/tree/fbf9b643ff4135403ff8cebfdf6c58a5b17e5809/project5)对应提交 `fbf9b643ff4135403ff8cebfdf6c58a5b17e5809`。论文 PDF 和 LaTeX 源码保留原文，其中的形式化状态说明反映成稿时的情况。成稿时尚未投稿，也未联系原作者。
3. [Lean 验证提交](https://github.com/dttcwithbkb/open-conjecture-research/commit/d03c0a907c3c95ca0fb2f27553f3b4e5b1e2fe32)包含实际证明、配置和检查记录。可按[复现指南](REPRODUCE.md)分别运行形式化检查和数值实验。

若使用初次交付的离线备份，可在备份所在目录执行 `git clone -b work project5.bundle research-copy` 取回当时的研究版本。该备份早于 Lean 验证。
