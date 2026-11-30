# 各向异性反 PT 对称晶格中的 35 格点实空间紧致局域态

**版本：** 0.1.0  
**项目定位：** 小型、独立、可复现的数学物理 / Lean 4 项目  
**验证状态：** 用户于 2026-11-30 提供的 Lean 在线编译结果显示，整合主定理通过，公理审计通过；尚未进行本地 Lake 全工程构建。

## 核心结果

本项目在二维整数晶格 \(\mathbb Z^2\) 上构造一个紧束缚模型，坐标记为
\(x=(z,\eta)\)。项目严格证明存在一个非零零能本征态 \(\psi\)，其完整
实空间支撑集恰好包含 **35 个格点**。

跃迁核 \(t:\mathbb Z^2\to\mathbb C\) 同时满足：

- **厄米性：** \(t(-x)=\overline{t(x)}\)；
- **场方向奇跃迁：** 当 \(z\) 为偶数时，\(t(z,\eta)=0\)；
- **无限程：** 跃迁核的非零支撑不包含于任何有限集合；
- **绝对可和：** \(\sum_{x\in\mathbb Z^2}|t(x)|<\infty\)；
- **完整二维连通性：** 所有非零跃迁位移生成整个加法群 \(\mathbb Z^2\)。

这里证明的是**完整二维实空间**中的紧致局域本征态，不是只在某个部分 Fourier 变换后的 Bloch 动量纤维中有限支撑的向量。

整合主定理：

```lean
CLSRelease.connected_35_site_counterexample
```

位于 [`CLS/Integration.lean`](CLS/Integration.lean)。

## 模型

在位势只依赖第一坐标 \(z\)：

\[
V(z)=
\begin{cases}
-\frac23,&z=1,\\
 \frac23,&z=-1,\\
-1,&z=2,\\
 1,&z=-2,\\
100+z^2,&z\ge4,\\
-(100+z^2),&z\le-4,\\
0,&z\in\{0,\pm3\}.
\end{cases}
\]

该势场为实奇函数，零能共振层为 \(z=0,\pm3\)。

波函数支撑集按 \(z\) 分层：

| \(z\) | 非零的 \(\eta\) | 格点数 |
|---:|---|---:|
| \(-3\) | \(-3,-2,\ldots,3\) | 7 |
| \(-2\) | \(-2,-1,\ldots,2\) | 5 |
| \(-1\) | \(-1,0,1\) | 3 |
| \(0\) | \(-2,-1,0,1,2\) | 5 |
| \(1\) | \(-1,0,1\) | 3 |
| \(2\) | \(-2,-1,\ldots,2\) | 5 |
| \(3\) | \(-3,-2,\ldots,3\) | 7 |
| **合计** | | **35** |

Lean 中使用的完整实空间本征方程为

\[
V(z)\psi(z,\eta)+
\sum_{r\in S}t\big((z,\eta)-r\big)\psi(r)=0,
\qquad (z,\eta)\in\mathbb Z^2,
\]

其中 \(S=\operatorname{supp}\psi\) 是上述35格点集合。

原论文将跃迁项写成负号。本项目采用正号约定，相当于将原论文的跃迁振幅整体取负；厄米性和反 PT 奇偶约束不受这一整体符号变化影响。

## 无限程跃迁核的构造

证明将本征方程化为

\[
d_0t(x)+\sum_{b\in B}d(b)t(x-b)=n(x),
\qquad x\in\mathbb Z^2,
\]

其中 \(d_0=999\,920\,006\)，而 \(B\) 与 \(n\) 的支撑均为有限集。

非对角分母核有14个非零值：

- 6个值为 \(1\)；
- 6个值为 \(39\,996\)；
- 2个值为 \(399\,920\,006\)。

因此

\[
\sum_b|d(b)|=800\,079\,994<0.9d_0.
\]

归一化后得到压缩映射方程 \(t=b+c*t\)。Neumann 级数给出有界解；
有限质量估计进一步证明该解属于 \(\ell^1(\mathbb Z^2)\)。
有界解唯一性将分母方程的对称性传递给跃迁核。

随后分别证明：

1. 跃迁核不可能具有有限支撑；
2. 非零跃迁位移生成整个 \(\mathbb Z^2\)。

## 与原论文的关系

A. Mallick and A. Andreanov, “Flat bands in tight-binding lattices with
anisotropic potentials,” *Physical Review B* **111**, 014201 (2025).

- DOI：https://doi.org/10.1103/PhysRevB.111.014201
- arXiv：https://arxiv.org/abs/2409.11336

原文给出的反 PT 约束为

\[
[t(-\ell)]^*=-(-1)^{\ell_z}t(\ell),
\]

结合厄米性，只允许场方向 \(\ell_z\) 为奇数的跃迁。本项目构造的跃迁核满足厄米性和这一奇偶限制。

原文提出了相关 \(E=0\) 平带不具有 CLS 的猜想。本项目给出同一宽泛反 PT 对称、各向异性、任意程跃迁结构类别中的一个完整实空间零能紧致局域本征态。因此，它挑战了对该结构类别作出的无 CLS 一概断言。

但本项目**不声称**原论文数值研究的 Aubry–André、反正切或多项式势场本身存在 CLS；也没有形式化该模型全部 Bloch 纤维的谱性质。具体边界见 [`docs/SCOPE.md`](docs/SCOPE.md)。

### 关于原文公式（12）的 \(k=\pi\)

原文指出，某个部分 Fourier 变换后的模型在特殊动量 \(k=\pi\) 处跃迁项完全抵消。这是单个 Bloch 动量纤维中的现象，本身不能说明完整二维实空间中存在有限支撑态。

本项目的定理则直接证明了 \(\mathbb Z^2\) 上精确35格点支撑的本征态，二者没有混淆。

## Lean 文件结构

- [`CLS/Core.lean`](CLS/Core.lean)：有限程无 CLS 定理、共振层判据、35格点态、Neumann 跃迁核、无限程与绝对可和性、Fourier 符号相关定理。
- [`CLS/Connectivity.lean`](CLS/Connectivity.lean)：通过精确整数质量平衡证明跃迁支撑生成 \(\mathbb Z^2\)。
- [`CLS/Integration.lean`](CLS/Integration.lean)：将物理构造与连通性整合为一个主定理。
- [`CLS/Audit.lean`](CLS/Audit.lean)：主要声明的 `#print axioms` 审计。
- [`CLS35-online.lean`](CLS35-online.lean)：供在线 Lean 编辑器使用的单文件版本。

## 中英文论文

正式论文稿件已补入 [`papers/`](papers/)：

- [中文论文 PDF](papers/CLS35_Chinese_Paper.pdf)
- [英文论文 PDF](papers/CLS35_English_Paper.pdf)
- [中文 LaTeX 源码](papers/CLS35_Chinese_Paper.tex)
- [英文 LaTeX 源码](papers/CLS35_English_Paper.tex)
- [论文与配图说明](papers/README.md)

论文包含35格点振幅表、势场和分母核配图、Neumann 级数构造、
完整实空间本征方程、辅助不存在性判据及相关文献讨论。

## 验证状态

用户于2026-11-30提供的在线 Lean 编译输出显示，主定理的公理依赖为：

```text
'CLSRelease.connected_35_site_counterexample'
depends on axioms: [propext, Classical.choice, Quot.sound]
```

提供的审计输出中没有 `sorryAx`，也没有项目自定义公理。剩余信息是 `if_pos` / `if_neg` 弃用、未使用 tactic 或 simp 参数等 linter 提示，不是未解决目标或编译错误。

源文件历史记录指向 Lean `4.37.0-rc1` 及对应 Mathlib 版本。用户最后提供的在线编译日志没有附带 `lean --version`；本地 Lake 全工程构建尚未实际运行。详见 [`docs/VERIFICATION.md`](docs/VERIFICATION.md)。

### 在线验证

将 [`CLS35-online.lean`](CLS35-online.lean) 全文复制到：

https://live.lean-lang.org/

等待整个文件完成编译，检查主定理的 `#print axioms` 输出，并确认没有 `sorryAx`。

### 本地验证

安装 Lean `4.37.0-rc1` 后运行：

```powershell
lake update
lake exe cache get
lake build
```

Windows 辅助脚本：

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\scripts\verify.ps1
```

本地验证成功后，应提交 Lake 生成的 `lake-manifest.json`。在真正运行之前，不应声称本地 Lake 构建已经通过。

## 项目不声称的内容

- 不分类所有各向异性势场或所有平带；
- 不证明孤立 Bloch 能带或统一谱隙；
- 不证明每个动量 \(k\) 上的完整 Bloch 纤维本征向量结论；
- 不把有限程极值支撑论证包装成原创定理；
- 不声称已经完成文献优先权认证或期刊投稿审查。

项目目标是留下一个小而完整、可复现、Lean 证明可审计的 GitHub 成果。
