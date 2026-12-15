# Pointwise Exponential Two-Point Möbius and Liouville Correlations over $`\mathbb{F}_3[T]`$
# 固定三元多项式环 $`\mathbb{F}_3[T]`$ 上逐目标指数级两点 Möbius 与 Liouville 相关估计

The [paper](paper/main.pdf) ([source](paper/main.tex)) proves uniform two-point Möbius and Liouville cancellation over $`\mathbb F_3[T]`$ for individual nonzero shifts and reflections with additive twists. The [Lean project](lean/FqChar3ExpChowla/) formalizes supporting results and conditional deductions. The [exact verifier](verify.py) reproduces the finite examples in [verify.log](verify.log).

[论文](paper/main.pdf) 给出固定三元多项式环上的逐目标解析证明，覆盖加性扭曲、平移与反射。Lean 工程证明支撑引理和条件推论，七项解析输入见下表。[验证器](verify.py) 独立复算有限实例。

## Overview and Comparison / 核心进展与文献对比

Sawin and Shusterman treat Chowla correlations over sufficiently large constant fields. Here a moving Wronskian $`Z=LK'-L'K`$ records the values and derivatives of two columns. Two groups of prime divisors control the size of the composite modulus after Pellet's formula. The nondegenerate Laurent sum uses Adolphson–Sperber (1989) and Denef–Loeser (1991). Its Newton triangle has Euclidean area $`2`$ and normalized area $`4`$.

固定坐标的 Wronskian 会丢掉中间的立方分支。论文使用随素式变化的轴，在短盒上同时补全两列的值与导数。两组素因子见证控制剩余模数的次数，局部非退化环面和由 Adolphson–Sperber（1989）与 Denef–Loeser（1991）的结果控制。

| Result / 结果 | Base Ring / 底环 | Target $`h`$ & Twist $`\psi`$ / 目标与特征 | Divisor or Slope Regime / 次数与斜率范围 | Bound / 上界 |
| :--- | :--- | :--- | :--- | :--- |
| Sawin–Shusterman (2022) | $`\mathbb{F}_q[T]`$, large $`q`$ | Fixed $`h \ne 0`$, $`\psi = 1`$ | $`d = e = 0`$ | $`O_q(q^{-c n})`$ |
| **Theorem 1(a) & Corollary** | Fixed $`\mathbb{F}_3[T]`$ ($`q = 3`$) | Fixed $`h \ne 0`$, all $`\psi \in \widehat{\mathcal{A}}`$ | $`18(d + e) \le (1 - \eta)n`$ (incl. $`d = e = 0`$) | $`O_{\eta, A}(3^{-c_\eta n})`$ |
| **Theorem 1(b)** | Fixed $`\mathbb{F}_3[T]`$ ($`q = 3`$) | Fixed $`h \ne 0`$, fixed $`(D, M)`$, all $`\psi`$ | $`19(d + e) + 6\min(d, e) \le (1 - \eta)n`$ | $`O_\eta(3^{-c'_\eta n})`$ |
| **Theorem 2(b)** | Fixed $`\mathbb{F}_3[T]`$ ($`q = 3`$) | Fixed $`h \ne 0`$, all $`\psi \in \widehat{\mathcal{A}}`$ | $`\max(d, e) \le (\tfrac{1}{6} - \sigma)n`$ | $`O_\sigma((\log n / n)^4)`$ |
| **Theorem 3** | Fixed $`\mathbb{F}_3[T]`$ ($`q = 3`$) | $`a d - c b \ne 0`$, $`g_1, g_2 \in \{\mu, \lambda_{\mathrm{L}}\}`$, all $`\psi`$ | $`\max(\deg a, \deg c) \le \varepsilon_1 N`$ & $`i \le \eta_0 l`$ | $`O(3^{-\delta_1 N})`$ & $`\lVert A^{\mathrm{ret}}\rVert_{2 \to 2} \le C_2 \cdot 3^{(1 - \delta'')l}`$ |

## Main Theorems / 主要定理

Let $`\mathcal{M}_n := T^n + \mathcal{V}_n`$ denote the set of monic polynomials of degree $`n`$ in $`R = \mathbb{F}_3[T]`$ ($`\lvert\mathcal{M}_n\rvert = 3^n`$), let $`\lambda \in \{+1, -1\}`$, let $`h \in R \setminus \{0\}`$ satisfy $`\lambda \mathcal{M}_n + h = \mathcal{M}_n`$ (covering both binary Chowla shifts $`\lambda = +1, \deg h < n`$ and Goldbach reflections $`\lambda = -1, h \in 2 T^n + \mathcal{V}_n`$), and let $`\widehat{\mathcal{A}}`$ denote the group of unitary additive characters $`\psi : R \to \mathbb{C}^\times`$.

### 1. Macroscopic Bilinear Divisor Region and Pointwise Two-Point Chowla / 宏观双线性除数区与逐目标两点消去

For $`d, e \ge 0`$ and any joint divisor weight $`w : \mathcal{M}_d \times \mathcal{M}_e \to \mathbb{C}`$ satisfying $`\lvert w(D, M)\rvert \le (\tau(D)\tau(M))^A`$, define

```math
S_{d,e}(\psi; h, \lambda, w) := 3^{-n}\sum_{f \in \mathcal{M}_n} \psi(f - T^n)\,\mathbf{1}_{\gcd(f, h) = 1}\sum_{\substack{D \in \mathcal{M}_d \\ D \mid f}}\sum_{\substack{M \in \mathcal{M}_e \\ M \mid (\lambda f + h)}} w(D, M)\,\mu(f / D)\,\mu((\lambda f + h) / M).
```

**Theorem 1 & Corollary 4.1.** For every $`\eta \in (0, 1)`$ and $`A \ge 0`$, there exist $`C, c > 0`$ such that whenever $`18(d + e) \le (1 - \eta)n`$,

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

## Lean `v4.36.0` formalization boundary / 形式化边界

[Sections 2–6](paper/main.pdf) give the analytic arguments on paper, including the application of the classical torus estimate. [Interfaces.lean](lean/FqChar3ExpChowla/Interfaces.lean) defines `FqChar3ExpChowla.AnalyticCoreInputs` as a proposition with **seven explicit hypotheses**. [MainAssembly.lean](lean/FqChar3ExpChowla/MainAssembly.lean) takes this bundle as an argument. An axiom report does not establish its fields.

论文第 2–6 节给出解析推导。下列七项均为 Lean 的类型化假设。表中编号对应当前论文，保留的类型名 `NondegenerateLinWanTorusInput` 仅用于接口兼容。

| Field / 字段 | Paper input / 论文中的对应命题 |
| :--- | :--- |
| `fixedProgressionBound` | Theorem 1(b), fixed coprime progression / 固定互素等差类 |
| `nondegenerateLinWanTorus` | Lemma 3.2, both nondegenerate Laurent sums $`\le 4\lvert K\rvert`$ by Adolphson–Sperber (1989) and Denef–Loeser (1991). The legacy type name is `NondegenerateLinWanTorusInput`. |
| `macroscopic18deBound` | Theorem 1(a) with $`w=1`$ and $`J_h`$ / 仅含单位联合权与互素条件 |
| `fourTermSelbergBound` | Theorem 2(b), with an additional parameter $`0<\delta<1/2`$ / 四项筛界 |
| `smallSlopeMoebiusBound` | Theorem 3(a), two Möbius rows / 两个 Möbius 因子 |
| `smallSlopeLiouvilleBound` | Theorem 3(b), Liouville–Liouville and Möbius–Liouville / 双 Liouville 与混合相关 |
| `retainedMatrixNormBound` | Theorem 3(c), retained entries and operator norm / 保留矩阵的逐项界与算子范数 |

### Results proved without those seven estimates / 无需上述七项输入的证明

- [WronskianFrobenius](lean/FqChar3ExpChowla/WronskianFrobenius.lean) proves the Frobenius–Wronskian identities, cubic-shift invariance, cross-row elimination, $`\mathrm{SL}_3`$ completion and the short-box dimension inequality.
- [LocalTorusAndPellet](lean/FqChar3ExpChowla/LocalTorusAndPellet.lean) proves the static Wronskian counterexample (same Wronskian, different derivative divisibility), the cubic root change, the $`u^{-9}`$ orbit sum, Newton triangle calculation and degenerate $`b_0=0`$ torus bound. The two Möbius signs in the example are computed separately.
- [PolyhedralBudgets](lean/FqChar3ExpChowla/PolyhedralBudgets.lean) proves the shared-prime identities, two-group variance inequalities, degree equivalences, Branch IV witness $`(200,18,14,17)`$, four-fold Selberg telescoping and the quadratic value $`G^{-1}`$ at the harmonic minimizer. The comparison with other weights is on paper.
- [LiouvilleSieve](lean/FqChar3ExpChowla/LiouvilleSieve.lean) proves the polynomial Euclidean shift, natural-number Möbius gcd stripping and Liouville square sieve, and the closed-form $`9/2`$ series antidifference and tail bound.
- [OperatorNormBessel](lean/FqChar3ExpChowla/OperatorNormBessel.lean) proves the complex Schur $`2\to2`$ test, retained exponent inequality and Gram–Bessel inequalities.
- [GlueAssembly](lean/FqChar3ExpChowla/Community/GlueAssembly.lean) proves `community_harvest_iff_analytic_core` in both directions between the eight-task bundle and the seven inputs.

**Specialization proved as an implication.** `pointwise_coprime_two_point_moebius_exp_bound` uses only `macroscopic18deBound` from the supplied bundle, with $`\eta=1/2`$ and $`d=e=0`$. Its conclusion retains $`J_h`$. The general joint weight, the removal of $`J_h`$ in Corollary 4.1 and the single-row analysis of Theorem 2(a) are paper arguments.

**零次数特化是条件推论。** Lean 证明从单位权宏观界到 $`d=e=0`$ 互素相关界的推导，并证明社区八项任务与七项输入的双向等价。一般联合权、去除互素条件及定理 2(a) 的单行解析估计见论文。

## Community Formalization Interface Tasks / 社区协同形式化任务接口

The eight self-contained pure-Mathlib Lean `v4.36.0` interface lemmas (`Task01Stmt`–`Task08Stmt` in `lean/FqChar3ExpChowla/Community/HarvestStatements.lean`) are published on the `twin-primes` desk (`route_id: f3-exp-two-point-chowla`):

| # | Task ID & Direct Link / 任务编号与直达链接 | Mathematical Scope / 核心数学内容 | Lean Definition |
| :--- | :--- | :--- | :--- |
| 1 | [`L-twin-primes-f3-chowla-wronskian-frobenius-basis-and-short-box-dual`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-wronskian-frobenius-basis-and-short-box-dual) | Frobenius packing, Wronskian cross product, short-box dual bound & $`\mathrm{SL}_3`$ basis | `Task01Stmt` |
| 2 | [`L-twin-primes-f3-chowla-pellet-discriminant-and-cubic-shift-character`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-pellet-discriminant-and-cubic-shift-character) | Static-$`W_T`$ obstruction, cubic shift $`B(w+t)^3`$ & fixed-progression bound | `Task02Stmt` |
| 3 | [Laurent torus sums and jet Fourier coefficients](lean/FqChar3ExpChowla/Community/HarvestStatements.lean) | $`u\mapsto u^{-9}`$ orbit sum, normalized area $`4`$ and Laurent torus estimates | `Task03Stmt` |
| 4 | [`L-twin-primes-f3-chowla-two-group-witness-variance-and-shared-primes`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-two-group-witness-variance-and-shared-primes) | Two-group variance strata $`\le 2(\Delta - v)`$ & shared-prime determinant collapse | `Task04Stmt` |
| 5 | [`L-twin-primes-f3-chowla-macroscopic-18de-and-single-row-four-branches`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-macroscopic-18de-and-single-row-four-branches) | $`18(d+e) < n`$ triangle, Branch IV witness $`(18, 14, 17)`$ & 4-term Selberg bound | `Task05Stmt` |
| 6 | [`L-twin-primes-f3-chowla-small-slope-linear-forms-and-gcd-stripping`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-small-slope-linear-forms-and-gcd-stripping) | Euclidean shift resultant invariance, Möbius GCD stripping & small-slope $`(\mu, \mu)`$ | `Task06Stmt` |
| 7 | [`L-twin-primes-f3-chowla-liouville-square-sieve-and-tau-squared-tail`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-liouville-square-sieve-and-tau-squared-tail) | Liouville square-sieve, $`9/2`$ series bound & exponential transfer $`\mu \to \lambda_{\mathrm{L}}`$ | `Task07Stmt` |
| 8 | [`L-twin-primes-f3-chowla-retained-matrix-schur-norm-and-bessel-gram`](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-f3-chowla-retained-matrix-schur-norm-and-bessel-gram) | Complex Schur $`2 \to 2`$ test, Gram/Bessel bound & retained factor matrix norm | `Task08Stmt` |

## Reproducibility / 独立复现指南

### 1. Exact Arithmetic Verification (`verify.py`) / 零浮点精确算术验证

`verify.py` uses only the Python 3 standard library (`fractions.Fraction` and exact Eisenstein-integer cyclotomic arithmetic in $`\mathbb{Z}[\zeta_3]`$, enforcing zero `float`, zero `complex`, and zero `/` operators via an AST self-audit):

```bash
timeout 120 python3 -I -B verify.py
```

All checks (`Check 0`–`Check 8`) pass deterministically (`verify.log` SHA-256: `290137837a02d85e948e404a17bc3cd7e165437efb4170542349dc08475e26e9`), verifying:
- `729` Frobenius/Wronskian cross-product pairs and cubic-shift invariance over $`\mathbb{F}_3[T]`$;
- For $`P=T^2+1`$, $`P'=T^2+T+2`$, $`L,K\in\mathcal V_6`$ and $`Z=LK'-L'K`$, count the phases $`[L/Z^2]_P-[L/Z^2]_{P'}`$ with $`\gcd(Z,PP')=1`$. The histogram `(137268, 137214, 137214)` gives $`54/3^{12}=4374/3^{16}`$ after division by the full box size. Independent completion over 81 frequency pairs gives the same sum. Each local zero-frequency sum is $`-72`$, so the zero term alone gives $`5184/3^{16}`$ and the bias is $`-810/3^{16}`$.
- $`u \mapsto u^{-9}`$ orbit sums ($`-1`$) and 2D Laurent torus bounds ($`\lvert S\rvert \le 4 q`$) over $`\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}`$;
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
cd paper && for pass in 1 2 3; do timeout 120 pdflatex -interaction=nonstopmode main.tex || exit 1; done
```

## License / 开源协议

Released under the [MIT License](LICENSE).
