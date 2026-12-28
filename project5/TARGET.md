# 项目 5 冻结目标

2026-12-28 UTC 选定。以此文件首次提交为冻结点。冻结前只做选题、原文核读和文献排查。研究对象固定为下述**整条猜想**，即使发现困难也不改题。

**文献**　William T. Dugan, GaYee Park and Jesse Selover, [*A note on enumerating permutations by their Rajchgot index*](https://arxiv.org/abs/2612.29788v1), arXiv:2612.29788v1, 2026-12-17 提交。PDF 第 3 页定义 2.1–2.3、第 5 页式 (1)–(5)、第 10 页 §5 开头、第 17–18 页猜想 5.11 式 (25)，亦见第 2 页。版本清单见 [SHA256SUMS](source/SHA256SUMS)。

## 完整数学陈述

令 $S_n$ 为 $[n]=\{1,\ldots,n\}$ 的所有排列。对 $w=w_1\cdots w_n\in S_n$，令 $L_s$ 为首项**必须是** $w_s$ 的严格递增子序列最大长度，含 $w_s$。定义

$$
\begin{aligned}
\operatorname{raj}(w)&=\sum_{s=1}^n(n-s+1-L_s),\\
\operatorname{inv}(w)&=\#\{(s,t):1\le s<t\le n,\ w_s>w_t\},\\
\operatorname{maj}(w)&=\sum_{1\le s<n,\ w_s>w_{s+1}}s,\\
I(w)&=\operatorname{raj}(w)-\operatorname{inv}(w),\\
J(w)&=\operatorname{raj}(w)-\operatorname{maj}(w).
\end{aligned}
$$

设 $\mathcal V_n^{(i,j)}=\{w\in S_n:I(w)=i,\ J(w)=j\}$，普通生成函数为
$$
V_{i,j}(x)=\sum_{n\ge1}|\mathcal V_n^{(i,j)}|x^n.
$$

**Dugan–Park–Selover 猜想 5.11**　对所有 $i,j\in\mathbb Z_{\ge0}$，存在依赖于 $i,j$ 的多项式 $h_{i,j}\in\mathbb Z[x]$ 使得
$$
V_{i,j}(x)=\frac{h_{i,j}(x)}{(2x-1)^{i+1}(x-1)^j}.
$$

等式按原点形式幂级数理解。原文讨论 $i,j=0$，故均纳入。按正文两处定义取 $n\ge1$。表 1 左上格含空排列，二者相差常数 1，仅影响 $(0,0)$ 分子。命题未要求分式既约，也没有规定分子次数。表内的个别猜测公式与推论 5.8 的系数公式不属于本次目标。

## 背景与研究动机

Pechenik、Speyer、Weigandt 把矩阵 Schubert 簇的 Castelnuovo–Mumford 正则度表示为 $I$，并研究了 Rajchgot 指数与主指标的关系。两差同时为零时回到逆谷排列。Dugan 等人给出末位插入引理 5.3、两种零代价插入（引理 5.6）以及定理 5.7 中三组小参数的生成函数。备注 5.12 建议构造转移图。尚需对任意参数控制足以决定将来插入的状态，并同时解释为何只容许这两个因子与这些幂次。详见 [筛选报告](SELECTION.md)。

截至冻结，在报告所列可查资料中未发现一般证明或反例。该判断受新预印本索引滞后等限制，后续若发现已解，保留此目标并说明归属。
