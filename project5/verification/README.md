# Project 5 独立 Lean 4 验证报告

**结论**　Dugan、Park 与 Selover 猜想 5.11 的式 (25) 及 Project 5 论文定理 1.1 已在 Lean 中证明。参数为所有自然数 `i,j`，包含两个零边界。证明从有限排列上的原始统计量出发，不依赖实验数据。主要声明见 [Main.lean](DPS/Main.lean)，逐项核对见[对应表](CORRESPONDENCE.md)。

## 版本与范围

本次验证以 [main 的冻结提交 fbf9b643ff4135403ff8cebfdf6c58a5b17e5809](https://github.com/dttcwithbkb/open-conjecture-research/tree/fbf9b643ff4135403ff8cebfdf6c58a5b17e5809/project5)为基准，依据[原论文 LaTeX 源文件](../paper/rajchgot.tex)、[目标](../TARGET.md)、[结果](../RESULT.md)、[研究记录](https://github.com/dttcwithbkb/open-conjecture-research/blob/fbf9b643ff4135403ff8cebfdf6c58a5b17e5809/project5/PROCESS.md)和[审计记录](../AUDIT.md)。冻结时的 [LEAN.md](https://github.com/dttcwithbkb/open-conjecture-research/blob/fbf9b643ff4135403ff8cebfdf6c58a5b17e5809/project5/LEAN.md) 仅有设计，未附可编译的 Lean 证明，未指定工具链或 Mathlib 版本。

在 `lean-verification` 分支新建的 [Lake 项目及验证记录](https://github.com/dttcwithbkb/open-conjecture-research/tree/d03c0a907c3c95ca0fb2f27553f3b4e5b1e2fe32/project5/verification)保存在提交 `d03c0a907c3c95ca0fb2f27553f3b4e5b1e2fe32`。[原始文件对象和差异检查](logs/baseline.txt)记录的是整理首页与说明之前的验证阶段。论文 PDF 与 LaTeX 源码保留冻结版本。论文仍待同行审阅，[原创性和优先权](../ORIGINALITY.md)尚待独立确认。

| 状态 | 结论和范围 |
| --- | --- |
| 已验证 | 猜想 5.11、定理 1.1、引理 2.1 和 2.2、引理 3.1 和 3.2、命题 3.3、引理 4.1、命题 5.1、推论 5.2、定理 6.1。包括整系数性、次数界、在有理数域上既约、两处主项、最终系数公式及分拆恒等式。例 3.4、式 (1)–(8) 和第 7 节手算公式也已核查。 |
| 部分验证 | 原文证明过程与形式化证明的逐步对应。若干结论使用独立递推证明。第 6 节的恒等式已证，未单独构造原文逐段遗忘长度的那一个双射。 |
| 未验证 | 既有 Python 和 C++ 程序的实现、实验运行次数和文献归属，原文引述的外部几何结果及文献版本之间的排印差异。它们均不作为 Lean 假设。 |
| 发现错误 | 在上述已验证的 Project 5 命题中未发现数学错误。原稿第 7 节指出的是所引 DPS 预印本的小参数差异，应与本稿结论分开。 |

## 数学接口与独立证明路径

令 $A=1-2x$，$B=1-x$。在 $\mathbb Z[[x]]$ 中，`exact_denominator` 给出 $A^{i+1}B^jV_{i,j}=N$，其中 $N\in\mathbb Z[x]$，$\deg N\le 3i+\max(1,3j)$。它还证明 $N$ 和该分母映到 $\mathbb Q[x]$ 后满足 `IsCoprime`。由 $h=(-1)^{i+j+1}N$ 得 `conjecture_5_11`。原分母常数项为 $\pm1$，故清分母等式等价于原形式幂级数等式。

1. `Perm n` 是 `Equiv.Perm (Fin n)`。一行记法的值整体从零开始，下降位置权重从 1 开始。`ext_max` 证明严格递增延续的可达性和最大性，固定起点不重复计数。`defect_sum` 证明两条加法等式，排除自然数截断减法造成的伪等式。`v` 直接数排列，在零次设为 0。
2. 以每个位置右侧较大字母个数编码。`code_inj`、`all_codes`、`V_eq` 证明无重无漏。后缀上从左侧加字母所得的递推 `ways` 用于控制前缀分母。状态不再满足 `Good` 时，每步至少消耗一单位预算。满足 `Canon` 且长度足够时，等价状态带来的循环可以乘 $B$ 消去。
3. `normalize_left`、`P_cert` 控制前缀。按末秩下界细分的 `W_rec`、`ranked_step`、`code_exact` 给出主定理。另由标记串压缩、尾递推和切分计数验证原文式 (2)–(5)。这些公式不需要作为主定理的前提。
4. `Cert` 保存多项式见证及其次数和两点取值。所有求值均在多项式上进行。命题 5.1 由同一个分子得到。推论 5.2 在有理数上用部分分式和二项式系数证明，并由 `bounded_fractions` 限制两个分子的次数。
   `coeff_after_bound` 给出 $n>3i+\max(1,3j)$ 的充分条件，未主张这个界最早。
5. 定理 6.1 从 $B^j P_{i,j}$ 在 1 的值提取 $C_{i,j}$。按层分解递推，剩余的边界项用有序非负间隙计数。逐系数证明有限欧拉乘积的逆和极限。`boundarySeries` 的 $i$ 次系数只需 $m\le i$，因为被加项含 $z^m$。`infinity_unit` 确保清分母可逆。

## 容易混淆的边界

- 零次项按正文的 $n\ge1$ 处理。即使 $i=j=0$ 也排除空排列。第 6 节另有 $f_0=1$，那里的空排列必须保留。
- 正文的一基末秩 $b$ 对应代码中的 `rank = b-1`。右插入用余秩 $p+1-b$。插入秩等于旧末秩时，旧末字母会被抬高，这一步属于下降。
- 对 $j=0$，切点是单字母。对 $j>0$，标记在切下的前缀上计算。校正项包含 $p=k+j$ 及所有满足短长度条件的未约化前缀。
- $\gamma_0=1/2$。关于 $x=1$ 的非零性和 $C_{i,j}$ 只对 $j>0$ 使用。推论 5.2 在 $j=0$ 时取 $Q=0$。
- 第 7 节的 `v10_coeff`、`only_132` 给出 $v_{1,0}(3)=1$ 和唯一的 $132$。`V03` 和 `V04` 两个分子均含 $x^5$。这些结论独立于原仓库的数值输出。

## 实测结果

| 核查 | 结果 |
| --- | --- |
| 依赖 | 清单中 9 个包的 Git 提交均与安装版本一致，受版本控制的文件与对应提交无差异。 |
| 默认构建 | 在未含本项目编译产物的目录执行 `lake build`，成功完成 3331 个任务。其中 46 个项目模块均显示为新构建。 |
| 逐文件检查 | `DPS/` 下的 45 个证明文件和入口 `DPS.lean` 分别通过。单独的 `Audit.lean` 只含导入和检查指令。 |
| 传递依赖 | 对全部 348 条项目定理执行 `#print axioms`，公理并集恰为 `propext`、`Classical.choice`、`Quot.sound`。未检测到证明占位符或自定义公理。 |
| 内核重放 | `LEAN_NUM_THREADS=1 lake env leanchecker -v DPS` 返回 0，覆盖全部 46 个模块。该工具在各自导入的环境上用 Lean 内核重新检查编译后声明。它与原构建使用同一种内核。 |

## 复现与审计

本次选用 Elan 4.5.0、Lean 4.37.1、Lake 5.0.0-src+6be762c、Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。参见 [lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml) 和 [lake-manifest.json](lake-manifest.json)。本机复用了匹配的预装包及 Mathlib 编译缓存，未从零编译 Mathlib。缓存和本机路径都不属于提交内容。

在装有 Git、Elan、Bash 和 Python 3 的环境中，从仓库根目录运行下列命令。首次获取工具链、依赖和缓存需要网络。

```bash
cd project5/verification
lake exe cache get
bash verify.sh
bash replay.sh
```

[verify.sh](verify.sh) 先记录版本与 Mathlib 提交，检查 [DPS.lean](DPS.lean) 的递归导入覆盖所有证明模块，运行 `lake build`。然后用 `lake env lean Audit.lean` 核查声明和公理，并在 `lake env` 内逐文件运行 `lean`。脚本遇到失败返回非零。缓存状态会影响构建日志中显示的重编译任务和耗时。

- [构建命令和输出](logs/build.txt)与[逐文件检查](logs/files.txt)
- [公理检查源文件](Audit.lean)和[原始输出](logs/axioms.txt)，包含主定理的类型及全部项目定理的 `#print axioms`
- [自动核对脚本](audit.py)和[汇总](logs/audit.txt)。脚本检查源码、声明覆盖和允许的公理集合。数学证明由 Lean 检查。标准公理的含义分别为命题外延性 `propext`、选择公理 `Classical.choice` 和商类型等价性 `Quot.sound`。
- [重放脚本](replay.sh)和[内核重放记录](logs/replay.txt)
