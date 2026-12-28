# 选题与研究现状

**筛选时间为 2026 年 12 月 28 日（UTC，工作环境时钟）。** 重点看 2022–2026 年组合数学、谱图论和枚举组合学研究，另回溯基础论文。候选均有可定位的编号与定义。检索范围不是穷举，尤其无法排除未收录的最新解答。

## 入围的三个猜想

### 1　树上传输量的部分和

Shunya Tamura、José Luis Palacios、Aleksandar Petojević，[arXiv:2612.03860v1](https://arxiv.org/abs/2612.03860v1)，第 24 页猜想 7.2。任取 $n$ 阶树 $T$，按非降序排列各点距离和 $\sum_v d(u,v)$，记为 $t_1,\ldots,t_n$。令 $D_k(T)=\sum_{r=1}^k(t_{n+1-r}-t_r)$。猜想对 $1\le k\le\lfloor n/2\rfloor$ 有 $D_k(T)\le D_k(P_n)$，$P_n$ 为路径。作者证明 $k=1,2$ 并报告验证至 $n=15$。全体不等式会推出猜想 7.1，即路径唯一最大化首次到达时间的不对称量。前身见[早一篇论文](https://arxiv.org/abs/2610.05663v1)第 21 页。注意[一般连通图上的另一问题](https://arxiv.org/abs/2611.34295v1)与此不同。

有树上局部变换及极值比较的空间，但 Semantic Scholar 引文接口发现两篇后续文章。Scott Schubr 的[后续记录](https://doi.org/10.5281/zenodo.25313217)明确声称已有多份证明，并进一步分类等号情形。排除。这里依据 DataCite 摘要作筛选，未复核这些证明。

### 2　距离无符号拉普拉斯特征值重数

Santanu Mandal、Pallabi Manna，[arXiv:2610.08599v1](https://arxiv.org/abs/2610.08599v1) 第 11 页猜想 5.5。取正整数序列 $\alpha_1,\ldots,\alpha_m$，沿用原文 §2 的偶数 $m$。从 $C_1=\overline{K_{\alpha_1}}$ 开始，$C_i=\overline{C_{i-1}\sqcup K_{\alpha_i}}$，$G=C_m$。以 $D$ 为距离矩阵，$t_i$ 为第 $i$ 块内共同的距离行和，$D^Q=D+\operatorname{diag}(D\mathbf 1)$。猜想每个不属于
$\{t_i-1:i\text{ 奇},\alpha_i\ge2\}\cup\{t_i-2:i\text{ 偶},\alpha_i\ge2\}$
的 $D^Q$ 特征值重数不超过邻域预序 $u\preceq v\iff N(u)\subseteq N[v]$ 的宽度。原文给出商矩阵、重数为二的实例和另一矩阵的单重性。[Manna–Mandal–Tura 综述](https://arxiv.org/abs/2611.06981v1)第 21 页猜想 10.10 和第 23 页问题 14.6 再次列出这个问题。

可用小商矩阵研究精确重数，但 DataCite 命中 Henry Gao 于 11 月 26 日登记的[反例报告](https://doi.org/10.5281/zenodo.24566434)和[修正版上界](https://doi.org/10.5281/zenodo.24566746)。按摘要排除，不把其论断作为本项目定理。

### 3　广义逆谷排列的联合枚举（选定）

[原文](https://arxiv.org/abs/2612.29788v1)的完整量词、定义和式 (25) 已逐项写入 [TARGET.md](TARGET.md)。源文定理 5.7 给出
$$
V_{0,1}=\frac{x^3}{(2x-1)(x-1)},\quad
V_{1,0}=\frac{x^3}{(2x-1)^2},\quad
V_{1,1}=\frac{x^4(3x-2)}{(2x-1)^2(x-1)}.
$$
其表 1 还有若干猜测项。论文 §6.1 披露插入引理的形成有 AI 辅助，猜想与转移矩阵建议归作者。对任意参数，单纯知道插入次数受限还缺少对无限多个长度的统一结构控制。统计量有几何来源，联合枚举同时细分两个重要排列族。已有局部插入公式适合尝试生成函数、递推及反例搜索，结果可直接对排列定义复算。选它是基于明确的知识缺口和可检验性。

## 核查路径与限制

- 首轮按题名浏览 [math.CO 11 月](https://arxiv.org/list/math.CO/2026-11?show=2000)和[12 月](https://arxiv.org/list/math.CO/2026-12?show=2000)列表（提取共 3388 条，含跨栏），筛查近期极值、图多项式、谱图及排列枚举文章。另做了[关键词检索](records/exploratory.txt)。逐一核对入围论文 PDF，重点检查原文量词、定义、图构造中补图符号及分母指标。
- [接口结果](records/screen-index.json)记录请求地址、状态和可提取的当页题名与标识符。ax 为 arXiv，dc 为 DataCite（含 Zenodo），zb 为 zbMATH Open，cr/mx 为 Crossref，ss/sx 为 Semantic Scholar 检索或引文，op 为 OpenAIRE。ar 为摘要页。检索页仅用于发现文献。[排除记录](records/exclusions.json)存有关键登记的来源字段。[学术插件结果](records/screen-sider.json)记录 Sider Scholar 的 OpenAlex 和 Google Scholar 返回题名与链接。
- 对选定问题检索 Rajchgot、"Rajchgot index"、"inverse valley"、"fireworks permutations"、三位作者、arXiv 号及组合词。arXiv 与 DataCite 的精确短语 "Rajchgot index" 均只见原文和基础论文。zbMATH 另列 *Regularity of matrix Schubert varieties*。Semantic Scholar 在原文条目列出的引文为空。OpenAlex 的 30 条结果及相近词检索未见解答。检索姓名会混入无关文献，单查编号也会遗漏原文。
- 基础文献为 O. Pechenik、D. E. Speyer、A. Weigandt，[Selecta Math. 30 (2024), 66](https://arxiv.org/abs/2111.10681v1)，特别是 §1、§3–4。另核对 Chou–Yu 的[逆烟花排列工作](https://arxiv.org/abs/2403.12186v2)与 Han–Ma–Sun 的[系数和工作](https://arxiv.org/abs/2612.30690v1)，主题分别为 Grothendieck 多项式最高次部分和系数恒等式，未发现所求联合枚举。
- OpenAlex 直接无密钥访问报 429，后经 Sider 获得结果。Sider 初次认证有重试，Google Scholar 经插件的部分精确查询返回空列表。Consensus 额度不足。Semantic Scholar 部分请求与 arXiv export 接口报 429。zbMATH 个别请求 502 或遇许可证缺项。DataCite 一次复杂检索 500，简化检索有结果。Zenodo API 单条尝试 403，改用 DOI 登记元数据。DBLP、普通网页检索有验证页或噪声。未声称逐篇通读全部命中项，也没有完整 MathSciNet、付费全文或私人交流覆盖。
- 以上材料足以作当前选题判断，不能据此确认全球范围的未解决性或优先权。原文缓存及校验说明见 [source](source/README.md)。
