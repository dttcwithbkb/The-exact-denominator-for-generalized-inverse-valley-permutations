# 项目 5　广义逆谷排列的精确分母

**研究结果为一份完整证明稿，待独立审阅。** 选定的开放问题是 William T. Dugan、GaYee Park 与 Jesse Selover 在 [arXiv:2612.29788v1](https://arxiv.org/abs/2612.29788v1) 第 17–18 页提出的猜想 5.11。研究日期为 2026 年 12 月 28 日 UTC。

对所有非负整数 $i,j$，固定 Rajchgot 指数与逆序数的差为 $i$、与主指标的差为 $j$。本稿证明相应普通生成函数的既约分母恰为

$$
(1-2x)^{i+1}(1-x)^j .
$$

原文只要求以此为分母表示。证明在最后一次未创新高的上升处切分，压缩前缀中可独立重复的下降串，再递推尾部。它同时给出分子次数界、计数的最终形式及一个极点系数的分拆公式。程序仅用于核查。

## 阅读路径

| 需要核对的内容 | 文件 |
|---|---|
| 英文研究论文及完整证明 | [9 页 PDF](output/pdf/rajchgot.pdf) · [LaTeX 源码](paper/rajchgot.tex) |
| 中文主定理、证明和推论 | [RESULT.md](RESULT.md) |
| 各候选的数学陈述、入选与排除依据 | [SELECTION.md](SELECTION.md) · [原始文献清单](source/README.md) |
| 冻结的原题、约定与背景 | [TARGET.md](TARGET.md) |
| 过程、失败路线、阶段结果与决策 | [PROCESS.md](PROCESS.md) |
| 文献归属、复检与访问限制 | [ORIGINALITY.md](ORIGINALITY.md) · [检索快照](records/) |
| 数学自审，含原文小参数差异 | [AUDIT.md](AUDIT.md) |
| 后续独立 Lean 4 / Mathlib 验证 | [LEAN.md](LEAN.md) |
| 程序、数据、复现方法 | [REPRODUCE.md](REPRODUCE.md) · [代码](code/) · [数据](data/) |

## 版本与复现

目标冻结提交为 `5450360c4d13f480d6301e07a449d82a5078d480`。目标文件和筛选报告从此未改。全部研究提交在本地 `work` 分支上，未推送、投稿或联系作者。若使用随项目压缩包提供的 Git bundle，可在包所在目录执行 `git clone -b work project5.bundle research-copy` 取回完整提交历史。

在此目录执行 `make -j2 check` 复核四份数据，执行 `make pdf` 重建论文。两者不需要网络。第三方原始 PDF 已缓存在当前工作区 `source/papers/`，未放入 Git 或压缩包。其他检出可用 `make sources` 从 arXiv 获取并校验。

此次未发现此前的同等或更强解答。原预印本提交至检索日仅 11 天，数据库存在滞后。论文尚未经独立同行审阅或 Lean 内核验证，优先权有待进一步确认。
