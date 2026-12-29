# open-conjecture-research

## [项目 5　广义逆谷排列的精确分母](project5/README.md)

**Dugan、Park 与 Selover 的[猜想 5.11](project5/TARGET.md)和论文定理 1.1 已通过 Lean 4 验证。** 对所有非负整数 $i,j$，按 $i=\operatorname{raj}-\operatorname{inv}$、$j=\operatorname{raj}-\operatorname{maj}$ 计数非空排列，所得普通生成函数的既约分母恰为

$$
(1-2x)^{i+1}(1-x)^j.
$$

[主定理源码](project5/verification/DPS/Main.lean)给出了猜想原式 `DPS.conjecture_5_11` 和加强结论 `DPS.exact_denominator`。后者还证明了分子的整系数性和次数上界。

| 核查内容 | 入口 |
| --- | --- |
| 完整 Lean 证明 | [全部源码](project5/verification/DPS/) · [构建入口](project5/verification/DPS.lean) · [依赖配置](project5/verification/lakefile.toml) |
| 数学命题与证明范围 | [逐项对应表](project5/verification/CORRESPONDENCE.md) · [中文验证报告及复现步骤](project5/verification/README.md) |
| 编译和内核检查 | [构建日志](project5/verification/logs/build.txt) · [逐文件检查](project5/verification/logs/files.txt) · [内核重放](project5/verification/logs/replay.txt) |
| 公理依赖 | [检查指令](project5/verification/Audit.lean) · [完整输出](project5/verification/logs/axioms.txt) · [汇总](project5/verification/logs/audit.txt) |

**证明方法的覆盖范围。** Lean 验证了标记串压缩、尾部递推和短前缀校正等步骤。部分结论采用独立推导。例如，Lean 用分层递推证明了第 6 节的分拆恒等式，未单独形式化原稿中略去各段长度所构造的双射。

**学术状态。** 论文仍待独立同行审阅，[学术原创性与优先权](project5/ORIGINALITY.md)尚待独立确认。Lean 验证在成稿后完成。[冻结版论文](https://github.com/dttcwithbkb/open-conjecture-research/tree/fbf9b643ff4135403ff8cebfdf6c58a5b17e5809/project5)保留了成稿时的状态说明。

[英文论文 PDF](project5/output/pdf/rajchgot.pdf) · [LaTeX 源码](project5/paper/rajchgot.tex) · [中文证明](project5/RESULT.md) · [研究记录](project5/PROCESS.md) · [数学自审](project5/AUDIT.md) · [复现指南](project5/REPRODUCE.md)
