# 原创性核查

**学术原创性与优先权尚待独立确认。** 成稿后完成的 [Lean 验证](verification/README.md)覆盖了猜想 5.11 和论文的主要数学结论。它不判断此前是否已有同等成果，也不替代同行评审。以下检索的截止日期和证据范围没有随形式化工作更新。

**截至 2026-12-28 UTC 的判断。** 本项目得到了冻结猜想 5.11 的一份完整证明稿。按实际可访问的文献，我没有发现该全参数结论、等价的最终系数公式、反例或更强结果。文献检索只能给出范围有限的优先权判断。当时尚无独立审稿、第三方形式化或公开发表。

## 检索如何复核

1. 冻结前的工作见 [SELECTION.md](SELECTION.md)。在得到压缩思路后用 u 系列重查。明确分母既约性与分拆描述后又用 m、k 系列检索相邻问题、等价表述、已有方法和新发布记录。
2. [复检接口表](records/check-index.json)含 41 次请求的地址、返回状态与可提取的当页题名、标识。包括失败的请求，不能把 41 视为有效查询数，也不能把不同接口的命中数相加当作论文数。不同于初查时的期次筛选，复检多数没有年份下限。
3. [复检插件结果](records/check-sider.json)与[补充结果](records/further-sider.json)保留另 15 组 Sider Scholar 查询的参数、题名和链接。OpenAlex 与 Google Scholar 通过该插件访问。可按记录的关键词及过滤条件重新执行，数据库快照会变化。
4. [作者页、会议论文及 Hexagon](records/further-web.txt)列出额外入口。检查了 [Dugan 的研究页](https://sites.google.com/view/william-dugan/research)和 [Park 的研究页](https://sites.google.com/view/gayeepark/research)可见内容，前者可定位本文题名，未见后续解答链接。Hexagon 站内搜索 Rajchgot、inverse valley、2612.29788 各显示 0，不能据此推断原文或解答不存在。

## 查到了什么

| 线索 | 实际对应文献或结果 | 与本项目的关系 |
|---|---|---|
| 原题、合作者、编号 | [Dugan–Park–Selover v1](https://arxiv.org/abs/2612.29788v1)，zbMATH 903306363，OpenAlex W7253787063 | 第 17–18 页式 (25) 为冻结目标。第 2、10 页从正长度开始。初查时 Semantic Scholar 对这篇文章的 citations 字段为空。复查时用 OpenAlex 的 cites 过滤加 Rajchgot index 关键词未返回论文，这项过滤会漏掉不含关键词的引文。 |
| 统计量的等价来源 | [Pechenik–Speyer–Weigandt，FPSAC 2022](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2022/47.pdf)，[Selecta Math. 2024](https://doi.org/10.1007/s00029-024-00959-x)，[预印本](https://arxiv.org/abs/2111.10681v1) | 第一个差有矩阵 Schubert 簇正则度的解释，零层与 dominant、fireworks 有关。各位置的逐项不等式见预印本引理 3.1、3.4。这些不等式、几何解释及零层归原作者。 |
| 正则度和更广泛的几何解释 | [Woo–Yong 综述](https://arxiv.org/abs/2303.01436v1) §7，特别是问题 7.54 前的回顾 | 讨论正则度公式及推广，未发现固定两个差时随长度的计数。 |
| fireworks、inverse fireworks、Rajchgot code | [Chou–Yu](https://arxiv.org/abs/2403.12186v2)，[Chou–Setiabrata](https://arxiv.org/abs/2508.09107v3)，[Mészáros–Setiabrata–St. Dizier](https://arxiv.org/abs/2201.09452v1)，[Han–Ma–Sun](https://arxiv.org/abs/2612.30690v1) | 主题包括 Grothendieck 多项式的最高次部分、支撑和系数。对某个排列的多项式作陈述与计算固定两差的排列数不同。未见可以推出所需一般分母的陈述。 |
| 插入编码、正则语言及有理生成函数 | [Vatter](https://arxiv.org/abs/0911.2683v1)，[Bean–Nadeau–Pantone–Ulfarsson](https://arxiv.org/abs/2312.07716v1) | 已有一般方法用于满足相应模式条件的排列类。固定正差的非空集合不向下封闭，因为取单元素子模式得到零差。即使得到有理性，仍需证明指定因子和极点阶数。未发现直接适用的一般定理给出这些指数。 |
| 主指标、逆序与模式避免 | [Keith](https://arxiv.org/abs/1707.01200v2)等，见 m6 | 相关精细分布包括 321 避免排列的主指标与下降次数。对 $I=0$ 还需关注 132 避免排列上的 $\operatorname{inv}-\operatorname{maj}$。没有把这一子情形单列为已确认的新定理。 |

## 检查等价结论的方式

- 除 “Rajchgot index” 外，查了 “inverse valley permutations”、 “almost-fireworks”、 “major index”、 “inversion number”、 “matrix Schubert varieties” 和 “regularity”，组合作者姓名以及 generating functions、rationality、denominator、insertion 等词。用部分词查出的主要是其他领域的论文。DataCite 中 “Rajchgot” 与 “generating functions” 组合、三位作者组合、 “inverse valley permutations” 单独检索都只定位到原文。对作者姓氏的无引号宽检有大量非数学噪声。
- 将目标改写成最终的系数形式 $2^nR(n)+Q(n)$，次数上界为 $i$ 和 $j-1$，也检查了查询结果中有关递推、渐近和序列枚举的题名与有关正文。该形式若成立，分母界可由二项式基与有限初值推出。两种表达描述的是同一风险，不能把两种形式算成互相独立的两次发现。
- 对单位根处的计数另查 fireworks 与 inversions、q-Bell 及 partition 的组合，首要目标是避免把一般分拆恒等式或已知排列统计重命名。未发现已有文献把本文定理 6.1 右侧与该极点系数联系起来。未逐项排除相关分拆级数另有旧表达。

## 归属

| 分类 | 本项目中的内容 |
|---|---|
| 已知 | PSW 的统计量、逐项不等式和零层。DPS 的末位插入规则、自由步骤、定理 5.7 的三个生成函数及使用转移图的建议。标准几何级数、部分分式、整数分拆乘积。 |
| 重推或校验 | 论文重新证明插入所需的增量式，校验小参数。$V_{1,0}$ 的系数是原文定理 5.7 的直接推论。表 1 和式 (23) 的排印差异只作为勘误线索。 |
| 本稿提出，待独立核查 | 用最后一次非纪录上升切分、标记串唯一压缩与有限长度界、尾段短状态修正。一般既约分母、分子次数界、两个首项及与分拆的关系。一般分母界完整回答式 (25)。 |
| 未确认 | 全球优先权、是否有未入库或并行完成的证明、期刊可接受性。未宣称次数上界最优。 |

## 限制

目标版本于 12 月 17 日提交，检索时距提交仅 11 天。引文及题录滞后是主要限制。复检时 Semantic Scholar 和部分 arXiv 搜索报 HTTP 429，zbMATH 的某次查询为 404。插件空列表与真正无命中不能严格区分。初筛的直接 OpenAlex 预算、Consensus 额度及网页访问限制详见筛选报告。未获得完整付费数据库、未索引文章、尚未公开的同行通信或所有版本全文。没有对外联系作者、提交论文或公开发布。

## 交付前复检

同日 11:13 UTC 重新查询了 arXiv 原文、精确短语、DataCite 组合词和 Semantic Scholar 引文。原条目仍只列 v1，arXiv 精确短语仍返回 DPS 和 PSW 两篇。DataCite 当页有 11 条，含原文及同姓作者等无关结果，未见所选问题的其他解答。Semantic Scholar 两次请求均返回 429，不据此判断引文情况。见[最后一次查询快照](records/final-index.json)。
