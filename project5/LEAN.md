# Lean 4 / Mathlib 验证与初始设计

**猜想 5.11 和论文定理 1.1 已通过 Lean 4 验证。** [完整源码](verification/DPS/)由 [DPS.lean](verification/DPS.lean) 导入。[Main.lean](verification/DPS/Main.lean) 中的 `DPS.conjecture_5_11` 对应式 (25)，`DPS.exact_denominator` 还给出次数界和互素性。

实际证明和下列设计在部分步骤上采用了不同方法。请按[数学命题对应表](verification/CORRESPONDENCE.md)查找声明，按[验证报告](verification/README.md)复现构建。可直接查看[编译日志](verification/logs/build.txt)、[公理检查记录](verification/logs/axioms.txt)和[内核重放记录](verification/logs/replay.txt)。

## 原始设计的阅读说明

下文保留[验证前的设计](https://github.com/dttcwithbkb/open-conjecture-research/blob/fbf9b643ff4135403ff8cebfdf6c58a5b17e5809/project5/LEAN.md)中的规格和引理依赖图。标识符为建议命名，数学式和类型示意不依赖某一 Mathlib 版本。仓库中的实验程序和输出不进入公理或证明依赖。

## A　固定外部接口

用 `Perm n := Equiv.Perm (Fin n)`。位置和值均从 0 起。用严格不等式表达所有比较，标准化只保留相对次序。设 `w : Perm n`、`s : Fin n`。

- `up w t` 表示存在 `u : Fin n` 满足 `u.val + 1 = t.val` 且 `w u < w t`。`down` 交换值比较。第一位置不是上升或下降终点。
- `G w s` 为 `Finset.univ` 中满足 `s < t ∧ w s < w t` 的元素数，`H w s` 类似，第二条件改为 `up w t`。
- `ext w s` 为下述有限族中集合基数的上确界。取所有 `S : Finset (Fin n)`，要求每个 `t ∈ S` 满足 `s<t ∧ w s<w t`，且对 `t,u ∈ S` 有 `t<u → w t<w u`。空集允许。`ext` 不含首项。可从 `Finset.univ.powerset` 过滤后用自然数值的 `sup` 实现。
- `raj w = ∑ s, ((n - 1 - s.val) - ext w s)`。`inv w` 为有序对 `s<t ∧ w t<w s` 的数目。`maj w = ∑ t, if down w t then t.val else 0`。这里用的是**下降终点的零基下标**，等于下降起点的一基下标。
- 按原定义 `I w := raj w - inv w`、`J w := raj w - maj w`，值域为 `ℕ`。证明下面 B1 的逐项界后再把自然数减法移过求和。
- `v i j n` 在 `n=0` 时为 0，否则为满足 `I w=i ∧ J w=j` 的 `Perm n` 的有限基数。`V i j : PowerSeries ℤ` 的第 `n` 项为 `v i j n` 的整数转型。另设 `A B : Polynomial ℤ` 分别是 $1-2X$、$1-X$，以 $\iota$ 表示多项式到形式幂级数的自然映射。

**主规格 DPS**　对所有 `i j : ℕ`，存在 `h : Polynomial ℤ`，满足

$$
 \iota((2X-1)^{i+1}(X-1)^j)\cdot V(i,j)=\iota(h).
$$

这已精确表达式 (25)，因为左侧乘子常数是 $\pm1$。先证 `normalized`，即 $\iota(A^{i+1}B^j)V=\iota(N)$，再令 $h=(-1)^{i+1+j}N$。单列 `degree_bound` 为 `N.natDegree ≤ 3*i + max 1 (3*j)`，以及 `reduced` 为将 $N$ 映到有理系数后在 $1/2$ 非零，并在 `0 < j` 时在 1 非零。主猜想不依赖这两个加强。

## B　组合层

| 节点 | 要证的接口及主要不变量 | 前置 |
|---|---|---|
| B0 | `order_transport`。位置顺序和值的所有两两比较保留时，上升位置、合法延续集合及其最大长度对应。可先在有限线序的无重复列表上工作，再搬回排列。 | A |
| B1 | `defect_sum`。`ext ≤ G`。从一个递增延续的相邻选择之间各取一次上升终点，所在的左开右闭区间互不相交，得 `ext ≤ H`。交换有限求和计数下降终点，得 $I=\sum(G-E),\,J=\sum(H-E)$。 | B0 |
| B2 | `zero_iff`。`G = ext ∧ H = ext` 当且仅当右侧较大位置集等于右侧上升终点集，且值在此集上严格递增。正向先由 `G = ext` 得所有较大项递增，每个较大项的前驱不可能比它大，故属于上升终点集。再用等基数。 | B1 |
| B3 | `append_equiv`。`Perm (p+1) ≃ Perm p × Fin (p+1)`，末秩 `b0` 映到一基秩 `b0.val+1`。嵌入旧值时，小于 `b0` 者保持，其余加一。逆映射删末项并把更大值减一。 | B0 |
| B4 | `step_costs`。对 `p>0`，一基末秩 $l$ 的四种转移见英文稿引理 2.2。下降时可替换终点，单步 `ext` 增量至多 1，$U_d$ 的 $\Delta J=\Delta I+d$。旧位置间所有比较不变，故此前的步骤标签不变。 | B1, B3 |
| B5 | `cut_equiv`。按唯一历史中最后的 $U$ 切分，无 $U$ 则在单字母后切。前缀子类型要求 $j>0$ 时末步为 $U$，$j=0$ 时为单字母且 $a=0$。尾部为合法的 $L,R,D_d$ 列表。两端互逆，长度相加，统计量为 $(a+k,j)$。 | B3, B4 |
| B6 | `mark_blocks`。标记为左至右最小且满足 B2 的位置。$j>0$ 前缀中最大值及以前无零位置，其后按每个 $U$ 结束一块。每块内两个标记之间全被标记。 | B2, B4 |
| B7 | `expand_mark`。先证明单点二重化。替换值 $y$ 为下降的 $y+1,y$，外部大值平移。较早所有位置值均大于二者，延续集合与计数经重编号对应。较晚后缀保序。两个新位置均标记，外部标记状态不变。相邻标记必为邻值，从而单点删除为逆。 | B0, B2, B6 |
| B8 | `compress_equiv`。按极大标记串构造规范化。每串保留一项，段间未标记位置始终存活。原长 $p$ 的前缀一一对应于约化前缀 $c$ 和函数 $z:\mathrm{Fin}(r(c))\to\mathbb N$，满足 $\operatorname{length}(c)+\sum z=p$。$z$ 是额外长度。 | B6, B7 |
| B9 | `core_finite`。$r\le j$、$\operatorname{length}(c)-r\le2a+2j$。取 $1\le p\le 2a+3j$ 上的有限不交并实现约化前缀类型。$j=0$ 用零标记单字母的独立分支。 | B1, B4, B6, B8 |

B2 给出了与论文下降段论证等价的局部验证。前缀上的标记要在前缀内计算。追加步骤可能改变旧位置的贡献。

## C　代数层与归纳顺序

建议在 $\mathbb Z[[X]]$ 中使用 $D_c=\sum_{n\ge0}c^nX^n$、$c=1,2$。由系数卷积证明 $(1-cX)D_c=1$。这样无需对一般环定义逆元。每个出现的无穷和都可先固定系数 `n`，使用有限不交并或二元卷积。

| 节点 | 陈述 | 依赖 |
|---|---|---|
| C0 | `length_product`。长度加法对应乘法，空对象贡献 1。额外长度函数的级数为 $D_1^r$，自由字母串为 $D_2$。 | A |
| C1 | `prefix_series`。由 B8、B9 得 $P_{a,j}=\sum_c X^{\operatorname{length}(c)}D_1^{r(c)}$，乘 $B^j$ 即多项式。 | B8, B9, C0 |
| C2 | `tail_series`。用归纳谓词记录状态 `(p,b,k)` 和一串步骤。合法性 $1\le b\le p$。证明 $k=0$ 为 $D_2$，$p\ge k+1$ 时依首次 $D_d$ 推出英文稿 (3)，先按 $k$ 归纳。稳定值可定义为 $S_{b,k}=T_{\max(b,k+1),b,k}$，再证明对足够长的任意合法 $p$ 一致。 | B4, C0 |
| C3 | `tail_normalized`。稳定递推乘 $A^{k+1}$，正代价项带 $A^{d-1}$，此处 $d\ge1$。短状态按第一步 (4) 展开，使用字典序 `(k,k+1-p)` 归纳。自由转移减小第二坐标，正代价转移减小第一坐标。保留末秩约束。 | C2 |
| C4 | `assemble`。先按 B5 逐系数计数，前缀末秩满足 $p-b\le j$。从稳定乘积中扣掉长度 $p\le k+j$ 的所有前缀的稳定项，再加回精确项，得 (5)。校正集合包括未约化前缀。 | B4, B5, C0, C2 |
| C5 | `normalized`。$k=i-a$ 且 $a\le i$，用 $A^{i+1}=A^a A^{k+1}$ 分配到尾部。合并 C1、C3、C4，构造整系数多项式 $N$，转符号得到 DPS。 | C1, C3, C4 |

## D　可独立验证的扩展

- `degree_bound` 在 C1、C3 中分别携带次数界，再对 C5 使用有限和的次数上界。避免在零多项式上要求乘法次数恒等式。
- `reduced` 只对 C5 构造的**多项式**作有理数求值。不要把任意形式幂级数代入 $1/2$ 或 1。先证 C3 在 $1/2$ 为 $4^{-k}$。设 $\gamma_j=\sum_{c\in\mathcal C_{0,j}}2^{r(c)}/2^{\operatorname{length}(c)}$。需要证 $N(1/2)=2^{-j}4^{-i}\gamma_j$ 和 $j>0$ 时 $N(1)=(-1)^i C_{i,j}$。两种非空构造见英文稿命题 5.1。用线性因子整除与取值为零的等价关系即可。
- `coeff_eventual` 依赖分母、非零性和有理系数部分分式，独立于分拆恒等式。
- `partition_formula` 依赖 B4、B6–B8 以及英文稿 §6 的首个正代价下降判据。对每个目标次数 $i$，只使用 $m\le i$ 和部件大小 $\le i$，避免形式化无穷乘积的拓扑。比较两套数据时，把每段最小值串同时扩张到两者长度的最大值再加 $i+1$。
- 英文稿 §7 的 132 避免排列核算、所有实验和文献判断均不在 DPS 的证明依赖内。
