# 复现 Lean 验证与数值实验

## Lean 4 证明

在已安装 Elan、Git、Bash 和 Python 3 的环境中，从仓库根目录执行下列命令。首次获取工具链和依赖需要网络。

```sh
cd project5/verification
lake exe cache get
bash verify.sh
bash replay.sh
```

[验证脚本](verification/verify.sh)运行默认构建、公理审计和逐文件检查。[重放脚本](verification/replay.sh)用 Lean 内核复查各模块的编译产物。脚本会更新本地 `verification/logs/` 下的运行记录，耗时和缓存命中情况可能变化。版本、范围和预期结果见[中文验证报告](verification/README.md)。

## 数值实验与论文排版

在 Git 仓库的 `project5` 目录执行。依赖为 Python 3（本次为 3.12.14，全部使用标准库）、GNU Make、C++17 编译器（本次 G++ 14.2.0）。论文使用 pdfLaTeX、latexmk 4.86、Latin Modern 与标准 AMS 宏包等，详见 [导言区](paper/rajchgot.tex)。数学验证全程使用整数或有理数。不要使用关闭断言的 Python 选项。第三方文献缓存不参与实验或排版。

```sh
make -j2 check
make pdf
```

`make check` 把中间结果放在 `tmp/verify/`，用 `cmp` 逐字节核对仓库数据。也可分别运行 `make check-python` 和 `make check-bounded`。`make pdf` 重排至 [output/pdf/rajchgot.pdf](output/pdf/rajchgot.pdf)。Makefile 固定 TeX 的构建元数据时间以方便同环境复查。字体或工具链版本差异仍可能影响 PDF 字节。

原文见 [source/README.md](source/README.md)。已有本地缓存时 `make sources` 做 SHA-256 校验。缺文件时经 HTTPS 向 arXiv 获取固定版本，需 curl、Bash 及 sha256sum。校验值来自本次研究下载的原件。访问限制不影响其余命令。

## 主算法

[enumerate_gf.py](code/enumerate_gf.py) 接受非负参数上限，例子如下。

```sh
python3 code/enumerate_gf.py --imax 2 --jmax 3 --upto 40
```

1. 从单字母开始，按全部合法末位秩扩展。只保留 $I\le i_{\max}, J\le j_{\max}$ 的前缀。$D_d$ 直接令 $I$ 增加 $d$，$U_d$ 需按当前排列重算统计量，$d$ 必不超过剩余 $J$。原有比较不变且两差单调，故剪枝不会丢失目标。对每个起点从右向左求 $E_s=\max(\{0\}\cup\{1+E_t:t>s,w_t>w_s\})$，因为延续非空时可以按其第一项分解。
2. 寻找以 $U$ 结尾的前缀时，禁止在 $i_{\max}+j_{\max}$ 之后再插入新最大值。最终最大值位置不超过该界，见论文引理 3.1。搜索到 $2i_{\max}+3j_{\max}$ 足够，因为命题 3.3 限制约化前缀，式 (5) 的例外只需长度至多 $i_{\max}+j_{\max}$。最后一层只追加 $U$。$j=0$ 用单字母处理。未约化中间状态照常扩展。
3. 对每个可能前缀记录两张计数表。约化表按 $(a,j,p,r)$ 聚合，表示 $I,J$、长度和标记数。短表按 $(a,j,p,b)$ 聚合，表示 $I,J$、长度和末秩，包含有相邻标记的前缀。短表存到 $p\le i_{\max}-a+j$，计算单个目标时再按 $p\le i-a+j$ 筛选。
4. 用整数元组表示多项式，从常数项到高次项。按英文稿式 (3) 的归一化版本及式 (4) 记忆化递推。设 $k=i-a,\ F^*_k=A^{k+1}S^*_k$。每份约化前缀贡献 $x^pB^{j-r} A^a F^*_k$，每份适用的短前缀再贡献 $x^p B^j A^a(F_{p,b,k}-F^*_k)$。两式均由论文式 (5) 同乘分母得到。按计数表乘重数求和就是 $N$，无需由初项拟合。
5. 生成长度计数时，设 $D=A^{i+1}B^j$，用 $v(n)=N_n-\sum_{h=1}^{\min(n,\deg D)}D_hv(n-h)$，因为 $D_0=1$。参数 `--upto` 仅改变这一展开的长度。增加两差上限会使组合搜索迅速增长，Python 默认递归深度和机器资源也会限制可算范围。这不限制主定理。

[functions.json](data/functions.json) 中 `N` 对应正单位常数分母，`h` 对应原文符号。`half_limit` 为 $A^{i+1}V$ 在 $1/2$ 的有理数值，`one_limit` 为 $B^j V$ 在 1 的有理数值。当 $j=0$ 时后者只是常规函数值。`counts_from_n0` 是从零开始的公式展开。两张计数表均将重数置于行末。

## 独立检查与反例搜索

- [check.py](code/check.py) 完整遍历到 $n=9$，直接按定义计逆序、主指标及每个起点的最长递增子序列。对固定起点，只扫描其右侧比它大的值，维护每个可能长度的递增子序列最小末项。首个不小于当前值的位置恰是当前可获得的最长新长度对应的槽，替换后更短槽不改善、更长槽不可达。由归纳得到精确长度。程序还检查到 $n=8$ 的标记、追加增量、压缩还原及短表。`first_pole_check` 依次乘各部件的几何级数截断至 $z^i$，核对英文稿式 (6)。见 [direct.json](data/direct.json)，三元组为 $i,j,$ 计数，按 $n$ 分组，只列非零格。
- [bounded.cpp](code/bounded.cpp) 从单字母尝试所有秩，不使用标记、压缩、尾部公式及主算法的最大值位置剪枝。每次重算三个原始统计量。只用增量非负排除超出 $I,J\le3$ 的整棵分支。每个排列可唯一回到前一步，所以在范围内无重无漏。计数至多 $16!<2^{64}$。见 [bounded.csv](data/bounded.csv) 与 [比较器](code/compare.py)。
- [state_collision.py](code/state_collision.py) 寻找同长度、同末位、同两差但同一次追加给出不同结果的实例。例子见 [state_collision.txt](data/state_collision.txt)。
- 检索记录的 `url` 可直接核查。索引及排序可能变化，见 [原创性核查报告](ORIGINALITY.md)。没有把检索命中率或数值实验当作证明依据。
