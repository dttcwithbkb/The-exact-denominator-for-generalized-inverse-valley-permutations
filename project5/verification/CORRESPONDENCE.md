# 原论文与 Lean 声明逐项对应

编号按 [Project 5 原稿](../paper/rajchgot.tex)。下表省略命名空间 `DPS.`。公式中的除法在形式幂级数中通过乘回单位表示。对应的实际类型和传递公理见[内核检查记录](logs/axioms.txt)。

## 定义和组合命题

| 原稿 | 源文件和声明 | 对照结果 |
| --- | --- | --- |
| §1 排列与统计量 | [Statistics](DPS/Statistics.lean) 的 `Continues`、`ext_max`、`raj`、`inv`、`majFrom`、`maj` | 已验证。子序列用 `List.Sublist` 和严格两两递增定义。$\ell_s=1+\mathrm{ext}$。 |
| §1 联合计数 | [Permutations](DPS/Permutations.lean) 的 `word`、`code_inj`、`all_codes`、`v`、`V`、`V_eq` | 已验证。空排列不进入 $V$，内部编码仍允许空字。 |
| §2 式 (1) | [Code](DPS/Code.lean) 的 `E_le`、`E_cost`、`balance` 和 [Statistics](DPS/Statistics.lean) 的 `ext_code`、`H_code`、`maj_code`、`defect_sum` | 已验证。$G_s$ 是当前码位，$H_s$ 是从当前位置起的后缀上升数，$E_s$ 是右侧较大元素中的最长递增延续。 |
| 引理 2.1 | [Zero](DPS/Zero.lean) 的 `zero_iff` | 已验证。后续较大值的列表等于上升顶列表且严格递增。排列无重复，故列表相同确定位置相同。 |
| 右插入及逆 | [Insert](DPS/Insert.lean) 的 `valid_push`、`last_push`、`pop_push`、`push_onto`、`sum_push` 和 [Faithful](DPS/Faithful.lean) 的 `push_encode`、`last_encode`、`rank_encode`、`rises_encode` | 已验证。插入参数为余秩 $d=p+1-b$，代码中的 `rank` 为 $b-1$。逆操作恢复原字和插入参数。 |
| 引理 2.2 | [Costs](DPS/Costs.lean) 的 `E_push`、`missed`、`step_costs` 和 `rises_push`、`H_push` | 已验证。$d=p,0$ 对应最小、最大插入。下降时 $\Delta I=p-d$。非纪录上升时 `missed` 逐位计数不增长的较小旧字母，$\Delta J=\Delta I+d$。 |
| §3 前缀 | [Counting](DPS/Counting.lean) 的 `cut`、`part`、`P`、`cut_count`、`P_eq` 和 [Short](DPS/Short.lean) 的 `cut_last` | 已验证。$P_{a,j}$ 对应 `P a j 0`，所有末秩都计入。$j=0$ 单字例外由 `P_eq` 与 `left_vanish` 给出。 |
| 引理 3.1 | [Marks](DPS/Marks.lean) 的 `threshold_step`、`mark_spec`、`run_bound`、`prefix_marks` 和 [Faithful](DPS/Faithful.lean) 的 `before_maximum`、`down_encode`、`mark_blocks` | 已验证。标记等价于零位置兼左至右最小。最大值及以前没有零位置，同一下降段内两标记之间均被标记，标记串数至多 $j$。 |
| 引理 3.2 | [Shrink](DPS/Shrink.lean) 的 `dup_iff`、`shrink_spec` 和 [Expansion](DPS/Expansion.lean) 的 `expand_len`、`shrink_expand`、`clone_bijection` | 已验证。相邻标记同码，重复该码表示连续递减值。每个标记取额外长度 $z\ge0$，实际长度 $1+z$。证明了映射的单射和满射。 |
| 命题 3.3 | [Fibers](DPS/Fibers.lean) 的 `core_stats`、`core_bound` 和 [CoreSeries](DPS/CoreSeries.lean) 的 `mem_cores` | 已验证。$r\le j$、$\lvert c\rvert-r\le 2a+2j$，反推长度上界后才证明有限截断包含全部约化前缀。 |
| 式 (2) 及次数 | `fiber_series`、`prefix_series`、`prefix_norm`、`prefix_cert` | 已验证。单个原像级数乘 $B^r$ 后为 $x^{\lvert c\rvert}$。$j=0$ 用 `prefixNum` 独立处理。 |

## 尾部、主结果与分拆

| 原稿 | 源文件和声明 | 对照结果 |
| --- | --- | --- |
| 引理 4.1、式 (3) | [Tail](DPS/Tail.lean) 的 `tails`、`T_rec`、`T_free`、`T_eq`、`T_stable`、`T_star`、`stable_formula` | 已验证。$T_{p,b,k}$ 对应 `T p (b-1) k`。求和下标从 0 开始，付费代价为下标加 1。 |
| 引理 4.1、式 (4) | [TailDegree](DPS/TailDegree.lean) 的 `stable_norm`、`short_norm`、`tail_degree`、`star_one` | 已验证。自然数减法 $k+1-p$ 表示正部。归一化值在 $1/2$ 为 $4^{-k}$。在 1 处，稳定满秩尾的归一化值为 $[k=0]$，除以 $(-1)^{k+1}$ 恢复原值。 |
| §5 式 (5) | [Cut](DPS/Cut.lean) 的 `sum_carry`、`telescope`、`cut_count_all` 和 [Correction](DPS/Correction.lean) 的 `fixup`、`long_fix`、`assemble` | 已验证。逐长度消去非切点。有限校正保留 $p\le k+j$ 的全部前缀，包括未约化的。 |
| 定理 1.1 | [Normalize](DPS/Normalize.lean) 的 `normalize_left`、[Assembly](DPS/Assembly.lean) 的 `ranked_step`、`code_exact`、[Main](DPS/Main.lean) 的 `reduced`、`exact_denominator` | 已验证。对任意 $i,j$，同一整系数分子满足次数界和有理系数互素性。 |
| DPS 猜想 5.11 式 (25) | [Main](DPS/Main.lean) 的 `conjecture_5_11` | 已验证。原符号 $(2x-1)^{i+1}(x-1)^j$，仅有两个自然数参数。 |
| 命题 5.1 | `C`、`gamma`、`prefix_one`、`prefix_half` 和 [Poles](DPS/Poles.lean) 的 `num_spec`、`pole_numerators`、`pole_half`、`pole_one` | 已验证。去极点值分别为 $4^{-i}\gamma_j>0$ 和 $-C_{i,j}<0$，第二式限定 $j>0$。 |
| 推论 5.2 | [PartialFractions](DPS/PartialFractions.lean) 的 `basis_eval`、`single_pole`、`exact_degree` 和 [Eventual](DPS/Eventual.lean) 的 `bounded_fractions`、`coeff_after_bound`、`coeff_eventual` | 已验证。两个多项式的次数、首项系数及 $j=0$ 时 $Q=0$ 全部包含。显式充分条件为 $n>3i+\max(1,3j)$。 |
| §6 分拆计数 | [Layers](DPS/Layers.lean) 的 `C_layers`、[Boundary](DPS/Boundary.lean) 的 `C_recurrence`、[Gaps](DPS/Gaps.lean) 的 `decor_exists`、`Decor.unique`、[GapStats](DPS/GapStats.lean) 的 `Decor.stats`、[GapCount](DPS/GapCount.lean) 的 `completion_sum` | 已验证计数递推。使用分层递推和间隙编码独立推导，原稿所述特定双射未另立定理。 |
| 定理 6.1、式 (6) | [Euler](DPS/Euler.lean) 的 `gap_inverse`、`euler_limit`、`layers_euler` 和 [Partition](DPS/Partition.lean) 的 `fSeries`、`f_zero`、`boundary_term`、`partition_formula`、`infinity_unit` | 已验证。$j\ge1$，$f_0=1$，$D_m$ 取从 1 至 $m$ 的有限乘积，极限按系数稳定定义。 |

## 补充核算

| 原稿 | 源文件和声明 | 对照结果 |
| --- | --- | --- |
| 引理 2.2 的 $e$ 和步数界 | [Checks](DPS/Checks.lean) 的 `unchanged`、`missed_encode`、`step_bounds`、`history_exists`、`history_bounds` | 已验证。把码上的 `missed` 还原为旧位置的最长延续不增长的计数。非空字都有插入历史，付费下降和非纪录上升的次数分别至多为 $I,J$。 |
| 例 3.4 | [Small](DPS/Small.lean) 的 `example_marks`、`example_piece` | 已验证。$84352167$ 的标记位置为 $2,3,5,6$。压缩为 $623145$，标记位置 $2,4$。统计量为 $(0,3)$，贡献 $x^6/B^2$。 |
| §7 剪枝 | `step_bounds`、`record_bound`、`core_bound`、`long_fix` | 已验证这些数学界。第一个零码位是最大值，前缀中该位置不超过 $I+J$。实验程序的实现未验。 |
| §7 零边界与 $(1,0)$ | [Small](DPS/Small.lean) 的 `V_no_U`、`V00`、`V10`、`v10_coeff` 和 [Checks](DPS/Checks.lean) 的 `only_132` | 已验证。$V_{i,0}=xT_{1,1,i}$，$V_{0,0}=x/A$，$V_{1,0}=x^3/A^2$。换元 $n=k+3$，系数为 $(k+1)2^k$。在 $n=3$ 唯一的排列是 $132$，零基记法为 $[0,2,1]$。 |
| §7 避免 132 | [Zero](DPS/Zero.lean) 的 `Avoid132`、`avoids_iff`、`raj_eq_inv_iff` | 已验证。固定一个位置，右侧所有比它大的字母严格递增。违反该条件即有 132 模式。 |
| 式 (7) | [Maximum](DPS/Maximum.lean) 的 `maximum_stats`、`maximum_exists`、`maximum_unique`、`av_sum` | 已验证。左段全大于右段时两段的码直接拼接。$uMv$ 的码为 `push u 0 ++ v`，$J$ 的交叉项为 $(\lvert u\rvert+1)H(v)$。 |
| 式 (8) | [AvoidSeries](DPS/AvoidSeries.lean) 的 `nonrecord_maximum`、`earlier_sum`、`P_earlier`、`maximum_formula` | 已验证。外层下标 $m=t-1$。筛选 $h>0$ 及 $J(u)+(m+1)h\le j$ 后，再使用自然数减法。 |
| §7 的 $W_{h,r}$ | [FinalRecord](DPS/FinalRecord.lean) 的 `family_rec`、`final_record`、`ascent_recurrence` 和 [Table](DPS/Table.lean) 的 `W_h0`、`W_h1`、`W_12`、`W_13`、`W_22` | 已验证。这里的 $W_{h,r}$ 叫 `ascentSeries h r`，与用于主证明的末秩细分 `W i j t` 区分。 |
| §7 的 $(0,3),(0,4)$ | `P03_sum`、`P04_sum`、`P03`、`P04`、`V_zero_left`、`V03`、`V04` | 已验证两条前缀式及原稿给出的两条生成函数。两项分子均有因子 $x^5$。 |
