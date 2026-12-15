# Pointwise Exponential Two-Point Möbius and Liouville Correlations over $`\mathbb{F}_3[T]`$
# 固定三元多项式环 $`\mathbb{F}_3[T]`$ 上逐目标指数级两点 Möbius 与 Liouville 相关估计

This repository contains the paper manuscript (`paper/main.tex`, `paper/main.pdf`), the Lean `v4.36.0` formalization (`lean/FqChar3ExpChowla/`), and the zero-dependency exact arithmetic verification suite (`verify.py`, `verify.log`) establishing pointwise exponential cancellation for two-point Möbius and Liouville correlations over the fixed ternary polynomial ring $`R := \mathbb{F}_3[T]`$, without constant-field extension ($`q = 3`$ fixed) and without averaging over the shift or reflection target $`h \ne 0`$.

本仓库包含论文手稿（`paper/main.tex`、`paper/main.pdf`）、Lean `v4.36.0` 形式化工程（`lean/FqChar3ExpChowla/`）以及零外部依赖精确有理算术复现套件（`verify.py`、`verify.log`），在固定三元多项式环 $`R := \mathbb{F}_3[T]`$（固定 $`q = 3`$，不取常数域扩张 $`q \to \infty`$）上对任意固定非零目标 $`h \ne 0`$（不作 $`h`$-平均）与任意加性特征扭转 $`\psi`$ 建立两点 Möbius 与 Liouville 相关的指数级消去 $`O(3^{-c n})`$ 及宏观双线性除数界。

## Overview and Comparison / 核心进展与文献对比

For $`k = 2`$ correlations in characteristic $`p = 3`$, large-$`q`$ sheaf-cohomological monodromy methods (Sawin–Shusterman, *Ann. of Math.* **196** (2022), 457–506) require $`q > 4 e^2 k^2 p^2 \approx 266.0132`$, i.e., $`q \ge 3^6 = 729`$, leaving the five fixed ternary fields $`\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}, \mathbb{F}_{81}, \mathbb{F}_{243}`$ open. Over fixed $`\mathbb{F}_3[T]`$, the second Hasse derivative $`D_2`$ vanishes on cubes and a static Wronskian against $`T`$ annihilates the middle Frobenius branch $`T b^3`$. We overcome both characteristic-$`3`$ obstructions via a moving unimodular Frobenius-packed Wronskian basis $`Z = L D_1(K) - D_1(L) K`$, four-dimensional value-derivative jet Poisson completion, local $`u \mapsto u^{-9}`$ Frobenius residue scaling paired with nondegenerate two-dimensional Laurent torus bounds (Lin–Wan 2024), and two-stage prime witnesses coupled with characteristic-three Pellet discriminants.

在特征 $`p = 3`$、元组阶数 $`k = 2`$ 时，大常数域单值群方法（Sawin–Shusterman, *Ann. of Math.* 2022）要求 $`q > 4 e^2 k^2 p^2 \approx 266.0132`$（即 $`q \ge 3^6 = 729`$），显式排除了固定小特征域 $`\mathbb{F}_3, \dots, \mathbb{F}_{243}`$。在固定 $`\mathbb{F}_3[T]`$ 上，二阶 Hasse 导数在立方上恒为零，且对固定坐标 $`T`$ 取静态 Wronskian 会彻底湮灭中间 Frobenius 分支 $`T b^3`$。本工作通过幺模运动 Frobenius 打包 Wronskian 基 $`Z = L D_1(K) - D_1(L) K`$、四维值-导数喷流（4D jet）短盒 Poisson 补全、局部 $`u \mapsto u^{-9}`$ 纯 Frobenius 双射轨道与二维 Laurent 环面指数和界（Lin–Wan 2024），以及两阶段素点见证结合特征 $`3`$ Pellet 判别式，在固定 $`q = 3`$ 下给出逐目标指数消去。

| Result / 结果 | Base Ring / 底环 | Target $`h`$ & Twist $`\psi`$ / 目标与特征 | Divisor or Slope Regime / 次数与斜率范围 | Bound / 上界 |
| :--- | :--- | :--- | :--- | :--- |
| Sawin–Shusterman (2022) | $`\mathbb{F}_q[T]`$, $`q \ge 729`$ | Fixed $`h \ne 0`$, $`\psi = 1`$ | $`d = e = 0`$ | $`O_q(q^{-c n})`$ |
| **Theorem 1(a) & Corollary** | Fixed $`\mathbb{F}_3[T]`$ ($`q = 3`$) | Fixed $`h \ne 0`$, all $`\psi \in \widehat{\mathcal{A}}`$ | $`18(d + e) \le (1 - \eta)n`$ (incl. $`d = e = 0`$) | $`O_{\eta, A}(3^{-c_\eta n})`$ |
| **Theorem 1(b)** | Fixed $`\mathbb{F}_3[T]`$ ($`q = 3`$) | Fixed $`h \ne 0`$, fixed $`(D, M)`$, all $`\psi`$ | $`19(d + e) + 6\min(d, e) \le (1 - \eta)n`$ | $`O_\eta(3^{-c'_\eta n})`$ |
| **Theorem 2** | Fixed $`\mathbb{F}_3[T]`$ ($`q = 3`$) | Fixed $`h \ne 0`$, all $`\psi \in \widehat{\mathcal{A}}`$ | $`\mathcal{B}_\eta(n)`$ (4 branches) & $`\max(d, e) \le (\tfrac{1}{6} - \sigma)n`$ | $`O_\sigma((\log n / n)^4)`$ |
| **Theorem 3** | Fixed $`\mathbb{F}_3[T]`$ ($`q = 3`$) | $`a d - c b \ne 0`$, $`g_1, g_2 \in \{\mu, \lambda_{\mathrm{L}}\}`$, all $`\psi`$ | $`\max(\deg a, \deg c) \le \varepsilon_1 N`$ & $`i \le \eta_0 l`$ | $`O(3^{-\delta_1 N})`$ & $`\lVert A^{\mathrm{ret}}\rVert_{2 \to 2} \le C_2 \cdot 3^{(1 - \delta'')l}`$ |

## Main Theorems / 主要定理

Let $`\mathcal{M}_n := T^n + \mathcal{V}_n`$ denote the set of monic polynomials of degree $`n`$ in $`R = \mathbb{F}_3[T]`$ ($`\lvert\mathcal{M}_n\rvert = 3^n`$), let $`\lambda \in \{+1, -1\}`$, let $`h \in R \setminus \{0\}`$ satisfy $`\lambda \mathcal{M}_n + h = \mathcal{M}_n`$ (covering both binary Chowla shifts $`\lambda = +1, \deg h < n`$ and Goldbach reflections $`\lambda = -1, h \in 2 T^n + \mathcal{V}_n`$), and let $`\widehat{\mathcal{A}}`$ denote the group of unitary additive characters $`\psi : R \to \mathbb{C}^\times`$.

### 1. Macroscopic Bilinear Divisor Region and Pointwise Two-Point Chowla / 宏观双线性除数区与逐目标两点消去

For $`d, e \ge 0`$ and any joint divisor weight $`w : \mathcal{M}_d \times \mathcal{M}_e \to \mathbb{C}`$ satisfying $`\lvert w(D, M)\rvert \le (\tau(D)\tau(M))^A`$, define

```math
S_{d,e}(\psi; h, \lambda, w) := 3^{-n}\sum_{f \in \mathcal{M}_n} \psi(f - T^n)\,\mathbf{1}_{\gcd(f, h) = 1}\sum_{\substack{D \in \mathcal{M}_d \\ D \mid f}}\sum_{\substack{M \in \mathcal{M}_e \\ M \mid (\lambda f + h)}} w(D, M)\,\mu(f / D)\,\mu((\lambda f + h) / M).
```

**Theorem 1 & Corollary 1.4.** For every $`\eta \in (0, 1)`$ and $`A \ge 0`$, there exist $`C, c > 0`$ such that whenever $`18(d + e) \le (1 - \eta)n`$,

```math
\sup_{\psi \in \widehat{\mathcal{A}}} \lvert S_{d,e}(\psi; h, \lambda, w)\rvert \le C \cdot 3^{-c n},
```

and along any individual coprime divisor progression $`(D, M) \in \mathcal{M}_d \times \mathcal{M}_e`$ with $`19(d + e) + 6\min(d, e) \le (1 - \eta)n`$, the progression correlation is bounded by $`C \cdot 3^{-c n}`$. Specializing to $`d = e = 0`$ and partitioning $`\gcd(f, h)`$ over squarefree divisors of $`h`$ yields the untrimmed pointwise bound

```math
\sup_{\psi \in \widehat{\mathcal{A}}} \left\lvert 3^{-n}\sum_{f \in \mathcal{M}_n} \psi(f - T^n)\,\mu(f)\,\mu(\lambda f + h)\right\rvert \le C_0 \cdot 3^{-c_0 n}.
```

### 2. Four-Branch Single-Row Polytope and Four-Term Selberg Sieve Bound / 单行四分支区域与四项 Selberg 筛界

**Theorem 2.** Let $`\mathcal{B}_\eta(n)`$ be the union of Branches I–III and the Wronskian–Poisson single-row Branch IV:

```math
7x + y + 2z \le (1 - \eta)n \quad\text{and}\quad \frac{11}{2}x - \frac{1}{2}y + 6z \le (1 - \eta)n \qquad (0 \le y \le x \le n).
```

Every $`(x, y, z) \in \mathcal{B}_\eta(n)`$ satisfies single-row variable-divisor cancellation $`O_\eta(n^{B_1} 3^{-(x - y)/2} + 3^{-c_1 n})`$, and telescoping four upper-bound Selberg sieve envelopes yields, for every $`\sigma \in (0, 1/6)`$ and $`\max(d, e) \le (1/6 - \sigma)n`$,

```math
\sup_{\psi \in \widehat{\mathcal{A}}} \lvert S_{d,e}(\psi; h, \lambda, 1)\rvert \le C_{\mathrm{sieve}}(\sigma)\left(\frac{\log n}{n}\right)^4.
```

### 3. Small-Slope Linear Forms, Liouville Transfer, and Retained Operator Norm / 一般小斜率线性型、Liouville 转移与保留块算子范数

**Theorem 3.** There exist absolute constants $`\varepsilon_1, \delta_1, C_1 > 0`$ such that for any non-proportional monic linear forms $`(a X + b, c X + d)`$ on $`\mathcal{M}_N`$ ($`a d - c b \ne 0`$, $`\max(\deg a, \deg c) \le \varepsilon_1 N`$) and any $`g_1, g_2 \in \{\mu, \lambda_{\mathrm{L}}\}`$,

```math
\sup_{\psi \in \widehat{\mathcal{A}}} \left\lvert 3^{-N}\sum_{X \in \mathcal{M}_N} \psi(X - T^N)\,g_1(a X + b)\,g_2(c X + d)\right\rvert \le C_1 \cdot 3^{-\delta_1 N}.
```

Consequently, for $`0 \le k < n`$ ($`l := n - k`$), the retained signed Liouville factor matrix $`A^{\mathrm{ret}, \eta_0}(\psi; h, \sigma)`$ on $`\mathcal{M}_k \times \mathcal{M}_k`$ (supported on $`i := k - \deg\gcd(r, s) \le \eta_0 l`$) satisfies $`\lvert A_{r,s}\rvert \le C_2 \cdot \mathbf{1}_{\gcd(r,s) \mid h} \cdot 3^{(1 - \delta')(l - i)}`$, the strict $`2 \to 2`$ operator-norm saving

```math
\bigl\lVert A^{\mathrm{ret}, \eta_0}(\psi; h, \sigma)\bigr\rVert_{2 \to 2} \le C_2 \cdot 3^{(1 - \delta'')l},
```

and the $`K`$-shift normalized Bessel inequality $`\frac{1}{K}\sum_{j=1}^K \lvert\langle v, u_j\rangle\rvert^2 \le (K^{-1} + C_1 \cdot 3^{-\delta_1 N})\lVert v\rVert_2^2`$.

## Repository Structure and Lean `v4.36.0` Architecture / 仓库结构与 Lean 4.36.0 架构

All Lean files enforce `autoImplicit = false`, `relaxedAutoImplicit = false`, `Elab.async = false`, `<= 450` lines per module, zero `sorry`, and zero custom `axiom` declarations.

所有 Lean 源码均启用 `autoImplicit = false`、`relaxedAutoImplicit = false`、`Elab.async = false`，单文件严格不超过 `450` 行，全仓零 `sorry`、零自定义 `axiom`。

| File / 路径 | Role & Unconditionally Proved Content / 模块职责与无条件证毕定理 |
| :--- | :--- |
| `lean/FqChar3ExpChowla/Basic.lean` | Polynomial model over $`\mathbb{F}_3[T]`$ (`Poly3 := Polynomial (ZMod 3)`), `pack3`, `wronskian`, `polyMu`, `polyLiouville`, `UnitaryAddChar`, correlation sums |
| `lean/FqChar3ExpChowla/WronskianFrobenius.lean` | Complete proofs of $`D_2(\mathcal{P}(a)\mathcal{P}(b)) = 0 \iff a_2 b_0 + a_1 b_1 + a_0 b_2 = 0`$, cross-product Wronskian identity, char-$`3`$ cube derivation kernel, cubic-shift & Bézout cross-row elimination, short-box dual inequality, and $`\mathrm{SL}_3`$ completion over any `EuclideanDomain` |
| `lean/FqChar3ExpChowla/LocalTorusAndPellet.lean` | Complete proofs of static-$`W_T`$ middle-branch blindness & counterexample $`(g_0, g_1)`$, Frobenius cube bijectivity & unique cubic shift $`A + B w^3 = B(w + t)^3`$, $`u \mapsto u^{-9}`$ unit bijection & character orbit sum $`-1`$, Newton triangle area $`4`$ & degenerate Laurent torus bound $`\le \lvert K\rvert`$ |
| `lean/FqChar3ExpChowla/PolyhedralBudgets.lean` | Complete proofs of all two-group variance stratum inequalities $`\le 2(\Delta - v)`$, char-$`3`$ shared-prime linear determinant collapse, witness window $`a > 4 v_0 + 2\Delta_0 + 4 l_1`$, $`18(d+e) < n`$ / $`19(d+e) + 6e < n`$ / Branch IV $`(7x+y+2z<n \wedge 11x-y+12z<2n)`$ equivalences, $`n = 200`$ witness $`(18, 14, 17)`$, 4-fold telescoping, and Selberg harmonic identity $`G^{-1}`$ |
| `lean/FqChar3ExpChowla/LiouvilleSieve.lean` | Complete proofs of Euclidean shift resultant invariance, Möbius non-coprime GCD stripping, Liouville square-sieve identity, and closed-form antidifference $`\sum_{m=0}^U (m+1)^2 3^{-m} \le 9/2`$ & exponential tail majorization |
| `lean/FqChar3ExpChowla/OperatorNormBessel.lean` | Complete proofs of the complex Schur $`2 \to 2`$ matrix norm test, retained stratum exponent cap, and almost-orthogonal Gram/Bessel inequality |
| `lean/FqChar3ExpChowla/Interfaces.lean` | Typed `AnalyticCoreInputs : Prop` packaging the external nondegenerate 2D Laurent torus bound (Lin–Wan Theorem 2.3) and composite Pellet–Burgess character-moment bounds without custom `axiom`s |
| `lean/FqChar3ExpChowla/MainAssembly.lean` | End-to-end assembly of `theorem1_f3_exp_chowla_18de`, `theorem2_single_row_branches`, and `theorem3_small_slope_liouville_and_matrix_norm` |
| `lean/FqChar3ExpChowla/Community/HarvestStatements.lean` | Character-identical `Task01Stmt`–`Task08Stmt` matching the 8 live community tasks |
| `lean/FqChar3ExpChowla/Community/GlueAssembly.lean` | Lossless bridge `CommunityHarvestBundle → AnalyticCoreInputs` and direct corollaries for all three main theorems |
| `lean/FqChar3ExpChowla/VerifyAxioms.lean` | `#print axioms` verification confirming dependence strictly within `[propext, Classical.choice, Quot.sound]` |
| `paper/main.tex`, `paper/main.pdf` | 18-page paper manuscript and compiled PDF |
| `verify.py`, `verify.log` | Pure-Python standard-library exact rational/cyclotomic verification script (zero floats) and deterministic output log |

## Community Formalization Interface Tasks / 社区协同形式化任务接口

The eight self-contained pure-Mathlib Lean `v4.36.0` interface lemmas (`Task01Stmt`–`Task08Stmt` in `lean/FqChar3ExpChowla/Community/HarvestStatements.lean`) are published on the `twin-primes` desk (`route_id: f3-exp-two-point-chowla`):

| # | Task ID & Direct Link / 任务编号与直达链接 | Mathematical Scope / 核心数学内容 | Lean Definition |
| :--- | :--- | :--- | :--- |
| 1 | [`L-twin-primes-f3-chowla-wronskian-frobenius-basis-and-short-box-dual`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-wronskian-frobenius-basis-and-short-box-dual) | Frobenius packing, Wronskian cross product, short-box dual bound & $`\mathrm{SL}_3`$ basis | `Task01Stmt` |
| 2 | [`L-twin-primes-f3-chowla-pellet-discriminant-and-cubic-shift-character`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-pellet-discriminant-and-cubic-shift-character) | Static-$`W_T`$ obstruction, cubic shift $`B(w+t)^3`$ & fixed-progression bound | `Task02Stmt` |
| 3 | [`L-twin-primes-f3-chowla-lin-wan-laurent-torus-and-jet-fourier`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-lin-wan-laurent-torus-and-jet-fourier) | $`u \mapsto u^{-9}`$ orbit sum $`-1`$, Newton polygon area $`4`$ & 2D Laurent torus bounds | `Task03Stmt` |
| 4 | [`L-twin-primes-f3-chowla-two-group-witness-variance-and-shared-primes`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-two-group-witness-variance-and-shared-primes) | Two-group variance strata $`\le 2(\Delta - v)`$ & shared-prime determinant collapse | `Task04Stmt` |
| 5 | [`L-twin-primes-f3-chowla-macroscopic-18de-and-single-row-four-branches`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-macroscopic-18de-and-single-row-four-branches) | $`18(d+e) < n`$ triangle, Branch IV witness $`(18, 14, 17)`$ & 4-term Selberg bound | `Task05Stmt` |
| 6 | [`L-twin-primes-f3-chowla-small-slope-linear-forms-and-gcd-stripping`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-small-slope-linear-forms-and-gcd-stripping) | Euclidean shift resultant invariance, Möbius GCD stripping & small-slope $`(\mu, \mu)`$ | `Task06Stmt` |
| 7 | [`L-twin-primes-f3-chowla-liouville-square-sieve-and-tau-squared-tail`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-liouville-square-sieve-and-tau-squared-tail) | Liouville square-sieve, $`9/2`$ series bound & exponential transfer $`\mu \to \lambda_{\mathrm{L}}`$ | `Task07Stmt` |
| 8 | [`L-twin-primes-f3-chowla-retained-matrix-schur-norm-and-bessel-gram`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-retained-matrix-schur-norm-and-bessel-gram) | Complex Schur $`2 \to 2`$ test, Gram/Bessel bound & retained factor matrix norm | `Task08Stmt` |

## Reproducibility / 独立复现指南

### 1. Exact Arithmetic Verification (`verify.py`) / 零浮点精确算术验证

`verify.py` uses only the Python 3 standard library (`fractions.Fraction` and exact Eisenstein-integer cyclotomic arithmetic in $`\mathbb{Z}[\zeta_3]`$, enforcing zero `float`, zero `complex`, and zero `/` operators via an AST self-audit):

```bash
python3 -I -B verify.py
```

All checks (`Check 0`–`Check 8`) pass deterministically (`verify.log` SHA-256: `429275a9936207f6e9c6110982a48aa0d8be57704e17cc4c2d834088f61f2b29`), verifying:
- `729` Frobenius/Wronskian cross-product pairs and cubic-shift invariance over $`\mathbb{F}_3[T]`$;
- Short-box 4D jet transform on $`M = (T^2 + 1)(T^2 + T + 2)`$ (`5184` simple-root pairs, coupled sum $`4374 / 3^{16}`$);
- $`u \mapsto u^{-9}`$ orbit sums ($`-1`$) and Lin–Wan 2D Laurent torus bounds ($`\lvert S\rvert \le 4 q`$) over $`\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}`$;
- Static-$`W_T`$ counterexample $`(g_0, g_1)`$ ($`\mu(g_0) = -1, \mu(g_1) = +1`$) and 3-point single-axis rough deficit ($`R = 20 > 4 m_0 = 8`$ at $`n = 7`$);
- `26663` variance degree tuples $`\le 2(\Delta - v)`$ and `+538` lattice points newly covered by Branch IV at $`n = 200`$ (`6744 -> 7282`);
- Exact $`n = 5`$ correlations for $`h \in \{1, T^2 + T, 2 T^5\}`$, Liouville square-sieve over all `3280` monic polynomials of degree $`\le 7`$, closed-form antidifference $`\sum_{m=0}^U (m+1)^2 3^{-m} < 9/2`$, and retained factor matrices at $`(n, k) = (7, 4)`$ and $`(6, 2)`$.

### 2. Lean `v4.36.0` Formalization Build / Lean 形式化构建

With Lean `v4.36.0` (`lean-toolchain` locked to `leanprover/lean4:v4.36.0` and `mathlib` revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```bash
lake build
```

### 3. Paper Compilation / 论文手稿编译

```bash
cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License / 开源协议

Released under the [MIT License](LICENSE).
