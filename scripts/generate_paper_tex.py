"""Generate Revision R2 of the complete, self-contained publication-grade LaTeX manuscript
paper/paper.tex addressing 100% of Blind Opus 5.5 R1 feedback, with Appendix A formatted
verbatim from data/certificates.json (zero transcription drift)."""
import json
from pathlib import Path

repo = Path("/srv/work/lenovo-ym/hilo3-gen5-m8-bh/repo")
certs = json.loads((repo / "data" / "certificates.json").read_text(encoding="utf-8"))
vrep = json.loads((repo / "data" / "verification_report.json").read_text(encoding="utf-8"))


def fmt_list_wrapped(xs, per_line=14):
    chunks = []
    for i in range(0, len(xs), per_line):
        chunks.append(", ".join(str(x) for x in xs[i : i + per_line]))
    return ",\\\\\n  ".join(chunks)


appendix_blocks = []
for key in ["k2", "k3", "k4", "k5", "k6"]:
    c = certs[key]
    r = vrep["results"][key]
    k = c["k"]
    block = rf"""\paragraph{{Certificate for $k = {k}$ ($B_{{{2*k-1}}}, B_{{{2*k}}}, B_{{{k}}}[g]$).}}
Grid $M = {c['M']}$, scales $H_{{\mathrm{{scale}}}} = {c['H_scale']}$, $G_{{\mathrm{{scale}}}} = {c['G_scale']}$, de Casteljau depth $d_{{\mathrm{{sub}}}} = {c['subdiv']}$, certified bound $I_{{{k}}} \ge {c['I_cert_num']}/{c['I_cert_den']}$ (exact bracket $[{r['I_lb_floor_1e7']}, {r['I_ub_floor_1e7']}]$, ${r['leaves_checked']}$ Bernstein leaves):
\begin{{footnotesize}}
\begin{{flushleft}}
\texttt{{w\_half\_h}} ({len(c['w_half_h'])}): \texttt{{[{fmt_list_wrapped(c['w_half_h'], 20)}]}}\\
\texttt{{h\_blk\_int}} ({len(c['h_blk_int'])}): \texttt{{[{fmt_list_wrapped(c['h_blk_int'], 12)}]}}\\
\texttt{{w\_half\_g}} ({len(c['w_half_g'])}): \texttt{{[{fmt_list_wrapped(c['w_half_g'], 20)}]}}\\
\texttt{{g\_blk\_int}} ({len(c['g_blk_int'])}): \texttt{{[{fmt_list_wrapped(c['g_blk_int'], 12)}]}}
\end{{flushleft}}
\end{{footnotesize}}
"""
    appendix_blocks.append(block)

appendix_tex = "\n".join(appendix_blocks)

tex = r"""\documentclass[11pt,a4paper]{article}

\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage[margin=2.45cm]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{booktabs}
\usepackage{graphicx}
\usepackage{xcolor}
\usepackage{microtype}
\usepackage{enumitem}
\usepackage{xurl}
\usepackage[colorlinks=true,linkcolor=blue!55!black,citecolor=teal!55!black,urlcolor=blue!55!black]{hyperref}

\newtheorem{theorem}{Theorem}[section]
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}

\newcommand{\R}{\mathbb{R}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\N}{\mathbb{N}}
\newcommand{\Q}{\mathbb{Q}}
\newcommand{\C}{\mathbb{C}}
\newcommand{\Prob}{\mathcal{P}}
\newcommand{\Meas}{\mathcal{M}_1}
\newcommand{\code}[1]{{\small\nolinkurl{#1}}}
\DeclareMathOperator{\supp}{supp}
\DeclareMathOperator{\Var}{Var}
\DeclareMathOperator{\essinf}{ess\,inf}

\title{\bfseries Exact Asymptotics, Clarkson Stability, and Pure-Kernel Lean~4\\
Certified Bounds for $k$-Fold $L^2$ Autoconvolutions\\
and Finite $B_h$ / $B_k[g]$ Sequences}

\author{Llu\'is Eriksson}
\date{December 2026}

\begin{document}
\maketitle

\begin{abstract}
For every integer $k \ge 2$, let
\[
  I_k \;\coloneqq\; \inf_{f \in \Prob([0,1])} \|f^{*k}\|_{L^2(\R)}^2,
\]
where $\Prob([0,1])$ denotes the space of nonnegative integrable probability densities supported on $[0,1]$ and $f^{*k}$ is the $k$-fold autoconvolution of $f$. Lower bounds on $I_k$ govern upper bounds for finite $B_{2k}$, $B_{2k-1}$, and $B_k[g]$ sets via Green's Fourier-analytic reduction, yet prior sharp certified bounds were restricted to $k = 2$. We establish four main results.
\begin{enumerate}[leftmargin=1.6em,itemsep=2pt]
\item \emph{Uniqueness, Symmetry, Clarkson Quantitative Stability, and Zero-Gap Decoupled Duality (Theorems~\ref{thm:uniqueness-stability} and~\ref{thm:duality}):} Exploiting strict convexity of $\mu \mapsto \frac{1}{2\pi}\int_{\R} |\widehat{\mu}|^{2k}\,d\theta$, we prove that $I_k$ admits a \emph{unique}, reflection-symmetric Radon minimizer $\mu_{*,k} \in \Meas([0,1])$ satisfying the genuine (vanishing-at-extremizer) Clarkson--binomial stability estimates
\begin{align*}
  \bigl\|(\mu - \mu_{*,k})^{*k}\bigr\|_{L^2(\R)}^2 &\le 2^{2k-1}\bigl(\|\mu^{*k}\|_2^2 - I_k\bigr), \\
  \frac{k}{2\pi}\int_{\R} \left|\frac{\widehat{\mu}+\widehat{\mu_{*,k}}}{2}\right|^{2k-2}\!|\widehat{\mu}-\widehat{\mu_{*,k}}|^2\,d\theta &\le 2\bigl(\|\mu^{*k}\|_2^2 - I_k\bigr).
\end{align*}
Decoupling the first-order optimality witness $g$ from the anchor $\mu$ yields a scale-invariant dual functional $\mathcal{D}_k(\mu, g) \le I_k$ with zero duality gap over rational step functions.
\item \emph{Exact Asymptotic Law with Non-Asymptotic Two-Sided Bounds (Theorem~\ref{thm:asymp}):} We give a three-line computer-free Gaussian--Jensen--Popoviciu proof that for all $k \ge 2$,
\[
  I_k \;\ge\; \frac{1}{\sqrt{\pi k}}\left(1 + \frac{1}{k-1}\right)^{\!\frac{k-1}{2}} e^{-1/2}
  \;=\; \frac{1}{\sqrt{\pi k}}\Bigl(1 - \frac{1}{4k} + O(k^{-2})\Bigr),
\]
matched by an explicit two-delta upper bound proving $\lim_{k \to \infty} \sqrt{k}\,I_k = 1/\sqrt{\pi}$ with finite-$k$ upper error $O((\ln k / k)^{1/2})$.
\item \emph{Exact Cardinal B-Spline / Bernstein Certification for $k = 2,\dots,6$ (Theorem~\ref{thm:certs}):} Using compact symmetric dyadic step witnesses $(h, g)$ and exact integer de Casteljau subdivision, we certify $I_2 \ge 5717/10000 > 4/7$, $I_3 \ge 21033/50000$, $I_4 \ge 214/625$, $I_5 \ge 14693/50000$, and $I_6 \ge 13127/50000$ (within $0.62\%$--$4.44\%$ of primal upper bounds) using pure integer arithmetic, without floating-point rounding or interval arithmetic. The discrete certificate checks are formalized directly in the Lean~4.36.0 kernel (standalone \texttt{Init}-only, without \texttt{native\_decide}) via Kronecker base-$2^{128}$ packing and cross-checked in exact-integer Python.
\item \emph{Explicit Finite-$N$ $B_{2k}$, $B_{2k-1}$, and $B_k[g]$ Bounds (Theorem~\ref{thm:bh} and Corollary~\ref{cor:bkg}):} A compactness-free box-smoothing reduction yields explicit finite-$N$ bounds for $B_{2k}$ and $B_{2k-1}$ sets with explicit error constants, plus the zero-error bound $F_{B_k[g]}(N)^k \le (g\cdot k!/I_k)N$ for all $N, g \ge 1$. For $h = 5,\dots,12$ this yields $c_5 \le 28.52661$, $c_6 \le 85.57981$, $c_7 \le 420.56075$, $c_8 \le 1682.24300$, $c_9 \le 9800.58532$, $c_{10} \le 49002.92657$, $c_{11} \le 329092.70969$, and $c_{12} \le 1974556.25810$ (improving the Jia, Chen--Graham, and Cilleruelo $c_6 \le 96$ bounds), while for $B_3[g]$--$B_6[g]$ the error-free constants improve Johnston--Tait--Timmons~\cite{JohnstonTaitTimmons2022} by $5.0\%$--$23.3\%$.
\end{enumerate}
\end{abstract}

\section{Introduction}\label{sec:intro}

A subset $A \subseteq \{1, \dots, N\}$ is a \emph{$B_h$ sequence} (generalized Sidon set of order $h$) if all unordered $h$-fold sums $a_1 + \dots + a_h$ ($a_1 \le \dots \le a_h$ in $A$) are distinct; more generally, $A$ is a \emph{$B_h[g]$ set} if every integer admits at most $g$ such unordered representations. Let $F_h(N)$ and $F_{B_h[g]}(N)$ denote the maximum cardinalities of $B_h$ and $B_h[g]$ subsets of $\{1, \dots, N\}$, respectively, and set
\[
  c_h \;\coloneqq\; \limsup_{N \to \infty} \frac{F_h(N)^h}{N}.
\]
The Bose--Chowla construction~\cite{BoseChowla1962} gives $c_h \ge 1$ for every $h \ge 2$, and the Erd\H{o}s--Tur\'an bound establishes $c_2 = 1$~\cite{ErdosTuran1941}, whereas for every $h \ge 3$ the exact value of $c_h$ remains open~\cite{OBryant2004}.

\subsection{Background and Prior Literature}

Elementary counting of $k$-fold sums and differences due to Lindstr\"om~\cite{Lindstrom1969} ($h = 4$), Jia~\cite{Jia1993} (even $h = 2k$), and independently Chen~\cite{Chen1994} and Graham~\cite{Graham1996} (odd $h = 2k - 1$) gave the classical baselines
\begin{equation}\label{eq:jia-cg}
  c_{2k} \;\le\; k\,(k!)^2, \qquad c_{2k-1} \;\le\; (k!)^2.
\end{equation}
Subsequent harmonic-analytic refinements proceeded along two closely related tracks:
\begin{itemize}[leftmargin=1.5em,itemsep=2pt]
\item \emph{$B_h$ sequences ($g = 1$):} Cilleruelo~\cite{Cilleruelo2001} improved~\eqref{eq:jia-cg} using trigonometric test functions, proving $c_3 \le 4/(1 + 16/(\pi+2)^4) \approx 3.9104$, $c_4 \le 8/(1 + 16/(\pi+2)^4) \approx 7.8208$, and sharper constants for higher $h$ (e.g., $c_6 \le 96$). Green~\cite{Green2001} linked $B_{2k}$ and $B_{2k-1}$ sets directly to the continuous $k$-fold $L^2$ autoconvolution infimum
\begin{equation}\label{eq:Ik-def}
  I_k \;\coloneqq\; \inf\Bigl\{\|f^{*k}\|_{L^2(\R)}^2 : f \in \Prob([0,1])\Bigr\},
\end{equation}
where $\Prob([0,1]) \coloneqq \{f \in L^1(\R) : f \ge 0,\; \supp(f) \subseteq [0,1],\; \int_0^1 f = 1\}$ (with $\|f^{*k}\|_2^2 \coloneqq +\infty$ if $f^{*k} \notin L^2(\R)$). For $k = 2$, Green~\cite{Green2001} proved $I_2 \ge 4/7 \approx 0.57143$, giving $c_4 \le 7.0$ and $c_3 \le 3.5$; for large $k$, Green~\cite{Green2001} proved the asymptotic bound $c_{2k} \le \sqrt{\pi k}\,(k!)^2\bigl(1 + \varepsilon(k)\bigr)$ with $\varepsilon(k) \to 0$. Much later, White~\cite{White2024} tightened the $k = 2$ constant to $0.574575 \le I_2 \le 0.57464$, yielding $c_4 \le 6.9617$ and $c_3 \le 3.4808$.
\item \emph{$B_k[g]$ sets ($g \ge 1$):} Beyond the trivial counting bound $F_{B_k[g]}(N)^k \le k\cdot k!\,gN$, Green~\cite{Green2001} established $F_{B_2[g]}(N)^2 \le 3.5\,gN$ (sharpened for small fixed $g$ by Yu~\cite{Yu2007} and via White's $I_2$ bound to $3.4808\,gN$). Cilleruelo, Ruzsa, and Trujillo~\cite{CillerueloRuzsaTrujillo2002} studied $B_h[g]$ sets for general $h \ge 2$ via trigonometric inequalities, and Johnston, Tait, and Timmons~\cite{JohnstonTaitTimmons2022} proved the sharp general-$k$ asymptotic upper bound
\begin{equation}\label{eq:jtt-bound}
  F_{B_k[g]}(N)^k \;\le\; \bigl(1 + o(1)\bigr)\,(\pi / x_k)^k\,(k!\,k / \pi)\,gN,
  \qquad \sin x_k = x_k / k,\quad x_k \in (0, \pi),
\end{equation}
using the same unordered-multiset definition of $B_k[g]$ sets; since $x_k = \pi - \pi/k + O(k^{-2})$, the prefactor $(\pi/x_k)^k (k/\pi)$ grows linearly in $k$ as $(e/\pi)\,k$ (for instance, at $k = 3$, $x_3 \approx 2.27886$ gives $(\pi/x_3)^3 (18/\pi) \approx 15.0113$).
\end{itemize}

\subsection{Summary of Main Contributions}

Although $\mu \mapsto \|\mu^{*k}\|_2^2 = \frac{1}{2\pi}\int_{\R} |\widehat{\mu}|^{2k}\,d\theta$ is strictly convex on $\Meas([0,1])$, turning its first-order optimality condition into tight, formally verified lower bounds for $k \ge 3$ requires both decoupling the dual test function $g$ from the primal anchor $h$ and certifying uniform lower bounds on degree-$(k-1)$ continuous convolutions without floating-point or interval arithmetic. This paper delivers four contributions:

\begin{enumerate}[leftmargin=1.6em,itemsep=3pt]
\item \textbf{Uniqueness, Symmetry, Clarkson Stability, and Decoupled Zero-Gap Duality (Section~\ref{sec:duality}).} We prove that $I_k$ admits a unique, reflection-symmetric minimizer $\mu_{*,k} \in \Meas([0,1])$ for every $k \ge 2$ and derive genuine (vanishing-at-$\mu_{*,k}$) Clarkson--binomial quantitative stability bounds in both global $L^{2k}$ and weighted $L^2$ norms (Theorem~\ref{thm:uniqueness-stability}). We then formulate the decoupled scale-invariant dual functional $\mathcal{D}_k(\mu, g) \le I_k$ (Theorem~\ref{thm:duality}), proving exact attainment at $(\mu_{*,k}, \mu_{*,k}^{*k})$, zero duality gap over rational step functions, and an explicit global optimality criterion.

\item \textbf{Exact Asymptotic Law $\lim_{k \to \infty} \sqrt{k}\,I_k = 1/\sqrt{\pi}$ (Section~\ref{sec:asymp}).} A three-line Gaussian--Jensen--Popoviciu proof yields the explicit non-asymptotic lower bound $I_k \ge (\pi k)^{-1/2}(1 + \frac{1}{k-1})^{(k-1)/2} e^{-1/2}$ for all $k \ge 2$, matching a three-region Fourier upper bound for smoothed two-delta witnesses $f_\varepsilon$ to establish $\lim_{k \to \infty} \sqrt{k}\,I_k = 1/\sqrt{\pi}$ with explicit finite-$k$ rates (Theorem~\ref{thm:asymp}). This sharpens Green's large-$k$ asymptotic with an explicit $1 - \frac{1}{4k} + O(k^{-2})$ finite-$k$ factor and proves that $1/\sqrt{\pi k}$ is the exact barrier of the $L^2$ autoconvolution method.

\item \textbf{Exact Cardinal B-Spline / Bernstein Certification and Pure-Kernel Lean~4 Verification (Section~\ref{sec:certs}).} For symmetric dyadic step witnesses $(h, g)$, both $\|h^{*k}\|_2^2$ and $\Phi_{h,g} = \widetilde{h}^{*(k-1)} * g$ are exact degree-$(k-1)$ rational Bernstein splines (Proposition~\ref{prop:spline-exact}). Using exact Bernstein Gram matrices and integer de Casteljau subdivision, we certify tight brackets on $I_2, \dots, I_6$ (Theorem~\ref{thm:certs}) in pure integer arithmetic, with all five witnesses printed verbatim in Appendix~\ref{app:certs} and verified inside the Lean~4.36.0 kernel via Kronecker base-$2^{128}$ packing (Section~\ref{sec:lean}).

\item \textbf{Explicit Finite-$N$ $B_h$ and $B_k[g]$ Bounds (Section~\ref{sec:bh}).} A unified compactness-free $L$-box reduction yields fully explicit finite-$N$ bounds for $B_{2k}$ and $B_{2k-1}$ sets (Theorem~\ref{thm:bh}) and the exact zero-error finite-$N$ bound $F_{B_k[g]}(N)^k \le \frac{g\cdot k!}{I_k} N$ for all $N, g \ge 1$ (Corollary~\ref{cor:bkg}). For $h = 5,\dots,12$ our certified $I_3,\dots,I_6$ bounds yield sharper explicit constants than Jia~\cite{Jia1993}, Chen--Graham~\cite{Chen1994,Graham1996}, and Cilleruelo's $c_6 \le 96$~\cite{Cilleruelo2001} (Table~\ref{tab:records}); for $B_3[g]$--$B_6[g]$, combining Green's $L^2$ autoconvolution framework with our error-free $L = 1$ reduction and certified $I_3,\dots,I_6$ bounds improves Johnston--Tait--Timmons~\cite{JohnstonTaitTimmons2022} by $5.0\%$--$23.3\%$ for every $N \ge 1$ (Table~\ref{tab:bkg}). For $k = 2$, our compact certificate improves Green's $4/7$ ($c_4 < 7.0$, $c_3 < 3.5$) with zero subdivision, while remaining strictly weaker than White's specialized $k = 2$ bound~\cite{White2024}.
\end{enumerate}

\section{Uniqueness, Clarkson Stability, and Zero-Gap Decoupled Duality}\label{sec:duality}

Throughout, we normalize the Fourier transform of $\mu \in \Meas(\R)$ by $\widehat{\mu}(\theta) \coloneqq \int_{\R} e^{-i\theta x}\,d\mu(x)$, so that Plancherel's identity reads $\|F\|_{L^2(\R)}^2 = \frac{1}{2\pi}\int_{\R} |\widehat{F}(\theta)|^2\,d\theta$ and $\widehat{\mu * \nu} = \widehat{\mu}\,\widehat{\nu}$. The reflection of $u$ is $\widetilde{u}(x) \coloneqq u(-x)$ ($\widehat{\widetilde{u}} = \overline{\widehat{u}}$). For $\mu \in \Meas([0,1])$, write $\|\mu^{*k}\|_2^2 \coloneqq \frac{1}{2\pi}\int_{\R} |\widehat{\mu}(\theta)|^{2k}\,d\theta \in (0, \infty]$; whenever finite, $\mu^{*k}$ has an $L^2(\R)$ density supported in $[0,k]$ of squared $L^2$ norm $\|\mu^{*k}\|_2^2$.

\begin{theorem}[Existence, Uniqueness, Symmetry, and Clarkson--Binomial Stability]\label{thm:uniqueness-stability}
Let $k \ge 2$ be an integer.
\begin{enumerate}[label=(\alph*),leftmargin=1.8em,itemsep=2pt]
\item \emph{Existence, Uniqueness, and Symmetry:} We have
\[
  I_k \;=\; \inf_{f \in \Prob([0,1])} \|f^{*k}\|_2^2 \;=\; \min_{\mu \in \Meas([0,1])} \|\mu^{*k}\|_2^2 \;>\; 0,
\]
and the minimum is attained by a \emph{unique} Radon probability measure $\mu_{*,k} \in \Meas([0,1])$. Moreover, $\mu_{*,k}$ is symmetric about $1/2$: $\mu_{*,k}(1 - E) = \mu_{*,k}(E)$ for every Borel set $E \subseteq [0,1]$.
\item \emph{Genuine Quantitative Stability:} For every $\mu \in \Meas([0,1])$ with $\|\mu^{*k}\|_2^2 < \infty$,
\begin{equation}\label{eq:clarkson-combined}
  \frac{k}{2\pi}\int_{\R} \left|\frac{\widehat{\mu} + \widehat{\mu_{*,k}}}{2}\right|^{2k-2}\!\left|\frac{\widehat{\mu} - \widehat{\mu_{*,k}}}{2}\right|^2 d\theta
  \;+\; \frac{1}{2^{2k}}\bigl\|(\mu - \mu_{*,k})^{*k}\bigr\|_{L^2(\R)}^2
  \;\le\; \frac{1}{2}\Bigl(\|\mu^{*k}\|_{L^2(\R)}^2 - I_k\Bigr).
\end{equation}
In particular, both the global $L^2$ autoconvolution stability bound
\begin{equation}\label{eq:clarkson-global}
  \bigl\|(\mu - \mu_{*,k})^{*k}\bigr\|_{L^2(\R)}^2 \;\le\; 2^{2k-1}\Bigl(\|\mu^{*k}\|_{L^2(\R)}^2 - I_k\Bigr)
\end{equation}
and the local weighted-$L^2$ stability bound
\begin{equation}\label{eq:clarkson-local}
  \frac{k}{2\pi}\int_{\R} \left|\frac{\widehat{\mu} + \widehat{\mu_{*,k}}}{2}\right|^{2k-2}\!\bigl|\widehat{\mu} - \widehat{\mu_{*,k}}\bigr|^2 d\theta
  \;\le\; 2\Bigl(\|\mu^{*k}\|_{L^2(\R)}^2 - I_k\Bigr)
\end{equation}
hold with both left-hand sides vanishing if and only if $\mu = \mu_{*,k}$. Consequently, every minimizing sequence $(f_n) \subset \Prob([0,1])$ converges weak-$*$ to $\mu_{*,k}$ with $\|(f_n - \mu_{*,k})^{*k}\|_2 \to 0$.
\end{enumerate}
\end{theorem}

\begin{proof}
\textbf{Part (a).} Since $\|\mathbf{1}_{[0,1]}^{*k}\|_2^2 \le 1$, we have $I_k \le 1$. Let $(f_n) \subset \Prob([0,1])$ satisfy $\|f_n^{*k}\|_2^2 \to I_k$. By weak-$*$ sequential compactness of $\Meas([0,1])$, a subsequence converges weak-$*$ to some $\mu_* \in \Meas([0,1])$, so $\widehat{f_n}(\theta) \to \widehat{\mu_*}(\theta)$ pointwise for every $\theta \in \R$. Fatou's lemma gives $\|\mu_*^{*k}\|_2^2 \le \liminf \|f_n^{*k}\|_2^2 = I_k$. Conversely, for any $\mu \in \Meas([0,1])$ with $\|\mu^{*k}\|_2^2 < \infty$ and $\delta \in (0,1)$, rescaling $\mu * (\delta^{-1}\mathbf{1}_{[0,\delta]})$ from $[0, 1+\delta]$ onto $[0,1]$ yields $f_\delta \in \Prob([0,1])$ with $|\widehat{f_\delta}(\theta)| \le |\widehat{\mu}(\frac{\theta}{1+\delta})|$, hence $I_k \le \|f_\delta^{*k}\|_2^2 \le (1+\delta)\|\mu^{*k}\|_2^2$; letting $\delta \downarrow 0$ proves $I_k = \min_{\Meas([0,1])} \|\mu^{*k}\|_2^2 = \|\mu_*^{*k}\|_2^2$. Positivity $I_k \ge 1/k$ follows from Cauchy--Schwarz on $[0,k]$.

Uniqueness and symmetry follow immediately from part~(b) (or directly from strict convexity of $z \mapsto |z|^{2k}$): if $\mu \in \Meas([0,1])$ satisfies $\|\mu^{*k}\|_2^2 = I_k$, then~\eqref{eq:clarkson-global} gives $\int_{\R} |\widehat{\mu}(\theta) - \widehat{\mu_*}(\theta)|^{2k}\,d\theta = 0$. Since $\widehat{\mu}$ and $\widehat{\mu_*}$ are continuous on $\R$, $\widehat{\mu} \equiv \widehat{\mu_*}$ everywhere, and Fourier uniqueness forces $\mu = \mu_*$. Finally, the reflection $\mu_*^{\mathrm{ref}}(E) \coloneqq \mu_*(1 - E)$ satisfies $|\widehat{\mu_*^{\mathrm{ref}}}(\theta)| = |\widehat{\mu_*}(\theta)|$, hence $\|(\mu_*^{\mathrm{ref}})^{*k}\|_2^2 = I_k$, so uniqueness forces $\mu_*^{\mathrm{ref}} = \mu_*$.

\textbf{Part (b).} For any $u, v \in \C$, the complex parallelogram identity (formalized in \code{VariationalDuality.complex_parallelogram}) reads
\[
  \left|\frac{u+v}{2}\right|^2 + \left|\frac{u-v}{2}\right|^2 \;=\; \frac{|u|^2 + |v|^2}{2}.
\]
Setting $a \coloneqq |\frac{u+v}{2}|^2 \ge 0$ and $b \coloneqq |\frac{u-v}{2}|^2 \ge 0$, convexity of $t \mapsto t^k$ on $[0,\infty)$ together with the elementary binomial bound $(a+b)^k \ge a^k + k a^{k-1} b + b^k$ for all $k \ge 2$ (formalized in \code{VariationalDuality.bernoulli_clarkson_binomial}) gives
\begin{align*}
  \frac{|u|^{2k} + |v|^{2k}}{2}
  &\ge \left(\frac{|u|^2 + |v|^2}{2}\right)^{\!k} \;=\; (a + b)^k
  \;\ge\; a^k + k\,a^{k-1} b + b^k \\
  &= \left|\frac{u+v}{2}\right|^{2k} + k\left|\frac{u+v}{2}\right|^{2k-2}\!\left|\frac{u-v}{2}\right|^2 + \left|\frac{u-v}{2}\right|^{2k}.
\end{align*}
Substitute $u = \widehat{\mu}(\theta)$ and $v = \widehat{\mu_{*,k}}(\theta)$ and integrate over $\R$ against $\frac{d\theta}{2\pi}$. Since $\frac{\mu + \mu_{*,k}}{2} \in \Meas([0,1])$, we have $\frac{1}{2\pi}\int_{\R} |\frac{\widehat{\mu}+\widehat{\mu_{*,k}}}{2}|^{2k}\,d\theta \ge I_k$. Subtracting $I_k$ from both sides yields~\eqref{eq:clarkson-combined}, and dropping either nonnegative summand gives~\eqref{eq:clarkson-global} and~\eqref{eq:clarkson-local}. Moreover, since $\nu \coloneqq \frac{\mu+\mu_{*,k}}{2} \in \Meas([0,1])$ is a nonzero compactly supported probability measure, $\widehat{\nu}$ extends to a non-identically-zero entire function of exponential type and therefore has only isolated real zeros; hence vanishing of the integral in~\eqref{eq:clarkson-local} forces $\widehat{\mu} \equiv \widehat{\mu_{*,k}}$ by continuity and thus $\mu = \mu_{*,k}$. If $(f_n)$ is any minimizing sequence, every subsequence has a weak-$*$ limit $\mu$, which by Fatou's lemma achieves $I_k$ and therefore equals the unique minimizer $\mu_{*,k}$; thus the full sequence converges weak-$*$ to $\mu_{*,k}$, while~\eqref{eq:clarkson-global} gives $\|(f_n - \mu_{*,k})^{*k}\|_2 \to 0$.
\end{proof}

\begin{remark}[Certified Proximity of Our Dyadic Witnesses to $\mu_{*,k}$]
Inequality~\eqref{eq:clarkson-global} immediately yields an unconditional upper bound on the $k$-fold autoconvolution distance between any explicit primal witness $h_k$ and the unknown true extremizer $\mu_{*,k}$:
\[
  \bigl\|(h_k - \mu_{*,k})^{*k}\bigr\|_{L^2(\R)}^2 \;\le\; 2^{2k-1}\bigl(I_k^{\mathrm{ub}} - I_k^{\mathrm{cert}}\bigr).
\]
For example, our certified $k = 2$ bracket $[0.5717057, 0.5752938]$ implies $\|(h_2 - \mu_{*,2})^{*2}\|_2 \le 0.1695$, and our $k = 3$ bracket $[0.4206613, 0.4296120]$ implies $\|(h_3 - \mu_{*,3})^{*3}\|_2 \le 0.5352$.
\end{remark}

We now present the decoupled convex-analytic dual certificate framework. Write $(t)_+ \coloneqq \max(t, 0)$. For any $\mu \in \Meas(\R)$ with $\mu^{*k} \in L^2(\R)$ and any $g \in L^2(\R) \setminus \{0\}$, set $\Phi_{\mu,g} \coloneqq \widetilde{\mu}^{*(k-1)} * g \in L^2(\R)$ (well-defined by Young's inequality) and define the scale-invariant dual functional
\begin{equation}\label{eq:Dk-def}
  \mathcal{D}_k(\mu, g) \;\coloneqq\;
  \frac{\bigl(\essinf_{x \in [0,1]} (\widetilde{\mu}^{*(k-1)} * g)(x)\bigr)_+^{2k}}{\|g\|_{L^2(\R)}^{2k}\,\bigl(\|\mu^{*k}\|_{L^2(\R)}^2\bigr)^{k-1}}.
\end{equation}
Whereas the standard first-order optimality condition couples $g = \mu^{*k}$, decoupling $g$ from $\mu^{*k}$ in~\eqref{eq:Dk-def} preserves zero duality gap while enabling independent optimization of $g$ (holding a compact step anchor $h$ fixed) to drive $\Phi_{h,g}$ nearly flat across $[0,1]$.

\begin{theorem}[Zero-Gap Decoupled Duality and Global Optimality Criterion]\label{thm:duality}
Let $k \ge 2$ be an integer.
\begin{enumerate}[label=(\alph*),leftmargin=1.8em,itemsep=2pt]
\item \emph{Weak Duality (Universal Lower Bound):} For every $\mu \in \Meas(\R)$ with $\mu^{*k} \in L^2(\R)$ and every $g \in L^2(\R) \setminus \{0\}$,
\begin{equation}\label{eq:weak-duality}
  \mathcal{D}_k(\mu, g) \;\le\; I_k.
\end{equation}
\item \emph{Strong Duality (Exact Attainment and Rational Step-Function Density):} At the unique minimizer $\mu_* = \mu_{*,k}$ of Theorem~\ref{thm:uniqueness-stability} with $g_* \coloneqq \mu_*^{*k} \in L^2([0,k])$, we have $\essinf_{x \in [0,1]} (\widetilde{\mu_*}^{*(k-1)} * \mu_*^{*k})(x) \ge I_k$ and hence
\begin{equation}\label{eq:strong-duality}
  I_k \;=\; \max_{\substack{\mu \in \Meas([0,1]),\; \mu^{*k} \in L^2 \\ g \in L^2([0,k]) \setminus \{0\}}} \mathcal{D}_k(\mu, g)
  \;=\; \mathcal{D}_k(\mu_*, \mu_*^{*k}).
\end{equation}
Moreover, $\sup \mathcal{D}_k(h, g) = I_k$ holds with zero gap over pairs $(h, g)$ of compactly supported rational step functions on $\R$.
\item \emph{Global First-Order Optimality Criterion:} A measure $\mu \in \Meas([0,1])$ with $\mu^{*k} \in L^2(\R)$ equals the unique minimizer $\mu_{*,k}$ \emph{if and only if}
\begin{equation}\label{eq:el-iff}
  \essinf_{x \in [0,1]} \bigl(\widetilde{\mu}^{*(k-1)} * \mu^{*k}\bigr)(x) \;\ge\; \|\mu^{*k}\|_{L^2(\R)}^2.
\end{equation}
\end{enumerate}
\end{theorem}

\begin{proof}
\textbf{Part (a).} Fix any $f \in \Prob([0,1]) \cap L^2([0,1])$ (which is dense in energy by the mollified rescaling in Theorem~\ref{thm:uniqueness-stability}(a)), and set $m \coloneqq \bigl(\essinf_{x \in [0,1]} \Phi_{\mu,g}(x)\bigr)_+$. Assuming $m > 0$, Plancherel--H\"older with conjugate exponents $(\frac{k}{k-1}, k)$ gives
\begin{align}
  \|\mu^{*(k-1)} * f\|_{L^2(\R)}^2
  &= \frac{1}{2\pi}\int_{\R} |\widehat{\mu}(\theta)|^{2(k-1)} |\widehat{f}(\theta)|^2\,d\theta \nonumber\\
  &\le \left(\frac{1}{2\pi}\int_{\R} |\widehat{\mu}(\theta)|^{2k}\,d\theta\right)^{\!\frac{k-1}{k}}
       \left(\frac{1}{2\pi}\int_{\R} |\widehat{f}(\theta)|^{2k}\,d\theta\right)^{\!\frac{1}{k}} \nonumber\\
  &= \bigl(\|\mu^{*k}\|_2^2\bigr)^{\frac{k-1}{k}} \bigl(\|f^{*k}\|_2^2\bigr)^{\frac{1}{k}} \;<\; \infty. \label{eq:plancherel-holder}
\end{align}
By Fubini's theorem and Cauchy--Schwarz in $L^2(\R)$,
\begin{equation}\label{eq:cs-step}
  m \;\le\; \int_0^1 \Phi_{\mu,g}(x)\,f(x)\,dx \;=\; \langle g,\; \mu^{*(k-1)} * f \rangle_{L^2(\R)}
  \;\le\; \|g\|_{L^2(\R)}\,\|\mu^{*(k-1)} * f\|_{L^2(\R)}.
\end{equation}
Squaring~\eqref{eq:cs-step}, raising to the $k$-th power, and substituting~\eqref{eq:plancherel-holder} (formalized in \code{VariationalDuality.master_duality_power_scaling}) gives $m^{2k} \le \|g\|_2^{2k} (\|\mu^{*k}\|_2^2)^{k-1} \|f^{*k}\|_2^2$. Taking the infimum over $f$ yields~\eqref{eq:weak-duality}.

\textbf{Part (b).} Let $f \in \Prob([0,1]) \cap L^2([0,1])$ and set $\mu_t \coloneqq (1-t)\mu_* + t f \in \Meas([0,1])$ for $t \in (0,1)$. By minimality of $\mu_*$,
\[
  0 \;\le\; \frac{\|\mu_t^{*k}\|_2^2 - \|\mu_*^{*k}\|_2^2}{t}
  \;=\; \frac{1}{2\pi}\int_{\R} \frac{|(1-t)\widehat{\mu_*}(\theta) + t\widehat{f}(\theta)|^{2k} - |\widehat{\mu_*}(\theta)|^{2k}}{t}\,d\theta.
\]
For each $\theta \in \R$, convexity of $t \mapsto |(1-t)\widehat{\mu_*}(\theta) + t\widehat{f}(\theta)|^{2k}$ implies that the difference quotient decreases monotonically as $t \downarrow 0^+$ to $2k\,|\widehat{\mu_*}(\theta)|^{2k-2}\operatorname{Re}(\overline{\widehat{\mu_*}(\theta)}(\widehat{f}(\theta) - \widehat{\mu_*}(\theta)))$, bounded above at $t = 1$ by $|\widehat{f}(\theta)|^{2k} - |\widehat{\mu_*}(\theta)|^{2k} \in L^1(\R)$. By monotone convergence and Plancherel,
\[
  \int_0^1 (\widetilde{\mu_*}^{*(k-1)} * \mu_*^{*k})(x)\,f(x)\,dx
  \;=\; \langle \mu_*^{*k},\, \mu_*^{*(k-1)} * f \rangle_{L^2(\R)}
  \;\ge\; \|\mu_*^{*k}\|_2^2 \;=\; I_k.
\]
Testing against normalized indicators of positive-measure Borel subsets of $[0,1]$ yields $\Phi_*(x) \coloneqq (\widetilde{\mu_*}^{*(k-1)} * \mu_*^{*k})(x) \ge I_k$ for Lebesgue-a.e.\ $x \in [0,1]$, hence $\mathcal{D}_k(\mu_*, \mu_*^{*k}) \ge I_k^{2k}/(I_k^k I_k^{k-1}) = I_k$, proving~\eqref{eq:strong-duality}.

For rational step-function density, fix $\delta \in (0, 1/4)$, let $\beta \coloneqq 1 + 2\delta$, and define $\mu_{\star,\beta} \in \Meas([-\delta, 1+\delta])$ as the pushforward of $\mu_*$ under $x \mapsto \beta x - \delta$. By scaling, $\Phi_\beta(x) \coloneqq (\widetilde{\mu_{\star,\beta}}^{*(k-1)} * \mu_{\star,\beta}^{*k})(x) = \beta^{-1}\Phi_*(\frac{x+\delta}{\beta}) \ge \beta^{-1} I_k$ a.e.\ on $[-\delta, 1+\delta]$, while $\|\mu_{\star,\beta}^{*k}\|_2^2 = \beta^{-1} I_k$. Choosing a nonnegative mollifier $\eta \in C_c^\infty((0, \delta/k))$ with $\int \eta = 1$, set $h_\delta \coloneqq \mu_{\star,\beta} * \eta \in C_c^\infty([-1, 2])$ and $g_\delta \coloneqq \mu_{\star,\beta}^{*k} * \eta \in C_c^\infty([-1, k+1])$. Then $\widetilde{h_\delta}^{*(k-1)} * g_\delta = \Phi_\beta * (\widetilde{\eta}^{*(k-1)} * \eta) \ge \beta^{-1} I_k$ everywhere on $[0,1]$ because $\supp(\widetilde{\eta}^{*(k-1)} * \eta) \subseteq [-\delta, \delta]$, while $|\widehat{\eta}| \le 1$ gives $\|h_\delta^{*k}\|_2^2 \le \beta^{-1} I_k$ and $\|g_\delta\|_2^2 \le \beta^{-1} I_k$; thus $\mathcal{D}_k(h_\delta, g_\delta) \ge \frac{I_k}{1+2\delta}$. Now let $(h_n, g_n)$ be nonnegative rational step functions supported in $[-1, 2]$ and $[-1, k+1]$ with $\int h_n = 1$ converging uniformly to $(h_\delta, g_\delta)$. Because the supports are uniformly bounded, $h_n \to h_\delta$ and $g_n \to g_\delta$ in both $L^1(\R)$ and $L^2(\R)$. By Young's convolution inequality ($\|u_1 * \dots * u_m\|_2 \le \|u_1\|_2 \prod_{j=2}^m \|u_j\|_1$) and telescoping, $h_n^{*k} \to h_\delta^{*k}$ in $L^2(\R)$ and $h_n^{*(k-1)} \to h_\delta^{*(k-1)}$ in $L^2(\R)$. Since $\|u * v\|_\infty \le \|u\|_2 \|v\|_2$, it follows that $\widetilde{h_n}^{*(k-1)} * g_n \to \widetilde{h_\delta}^{*(k-1)} * g_\delta$ uniformly on $[0,1]$, hence $\lim_{n\to\infty} \mathcal{D}_k(h_n, g_n) = \mathcal{D}_k(h_\delta, g_\delta) \ge \frac{I_k}{1+2\delta}$. Letting $\delta \downarrow 0$ completes part~(b).

\textbf{Part (c).} Necessity follows from part~(b). Conversely, if $\mu \in \Meas([0,1])$ satisfies~\eqref{eq:el-iff}, then part~(a) with $g = \mu^{*k}$ yields $I_k \ge \mathcal{D}_k(\mu, \mu^{*k}) \ge \|\mu^{*k}\|_2^2 \ge I_k$, so $\|\mu^{*k}\|_2^2 = I_k$ and Theorem~\ref{thm:uniqueness-stability}(a) forces $\mu = \mu_{*,k}$.
\end{proof}

\section{Exact Asymptotic Law \texorpdfstring{$\lim_{k \to \infty} \sqrt{k}\,I_k = 1/\sqrt{\pi}$}{sqrt(k) Ik -> 1/sqrt(pi)}}\label{sec:asymp}

Before presenting our finite-$k$ computer certificates, we establish the exact large-$k$ asymptotic law of $I_k$ via elementary, computer-free non-asymptotic bounds.

\begin{theorem}[Exact Asymptotic Law and Two-Sided Finite-$k$ Bounds]\label{thm:asymp}\leavevmode
\begin{enumerate}[label=(\alph*),leftmargin=1.8em,itemsep=2pt]
\item \emph{Gaussian--Jensen Lower Bound:} For every integer $k \ge 2$,
\begin{equation}\label{eq:gj-lower}
  I_k \;\ge\; \frac{1}{\sqrt{\pi k}}\left(1 + \frac{1}{k-1}\right)^{\!\frac{k-1}{2}} e^{-1/2}
  \;=\; \frac{1}{\sqrt{\pi k}}\Bigl(1 - \frac{1}{4k} + O(k^{-2})\Bigr).
\end{equation}
\item \emph{Explicit Smoothed Two-Delta Upper Bound:} For every integer $k \ge 2$ and every $\varepsilon \in (0, 1/2)$, the probability density $f_\varepsilon(x) \coloneqq \frac{1}{2\varepsilon}\bigl(\mathbf{1}_{[0,\varepsilon]}(x) + \mathbf{1}_{[1-\varepsilon,1]}(x)\bigr) \in \Prob([0,1])$ satisfies
\begin{equation}\label{eq:two-delta-upper}
  I_k \;\le\; \|f_\varepsilon^{*k}\|_{L^2(\R)}^2
  \;\le\; \frac{1}{(1-\varepsilon)\sqrt{\pi k}} + \frac{4}{\pi \varepsilon} e^{-k\varepsilon^2/2} + \frac{4}{\pi (2k-1)\varepsilon} 2^{-2k}.
\end{equation}
For $k \ge 80$, we have $\frac{4\ln k}{k} \le \frac{4\ln 80}{80} < 0.22 < 1/4$, so $\varepsilon = \sqrt{\frac{4\ln k}{k}} \in (0, 1/2)$ is admissible and yields
\[
  \frac{1}{\sqrt{\pi}}\Bigl(1 - \frac{1}{4k} + O(k^{-2})\Bigr)
  \;\le\; \sqrt{k}\,I_k
  \;\le\; \frac{1}{\sqrt{\pi}}\left(1 + 2\sqrt{\frac{\ln k}{k}} + O\!\left(\frac{\ln k}{k}\right)\right).
\]
In particular, $\lim_{k \to \infty} \sqrt{k}\,I_k = 1/\sqrt{\pi} \approx 0.5641896$.
\end{enumerate}
\end{theorem}

\begin{proof}
\textbf{Part (a).} Fix any $f \in \Prob([0,1])$ with $f^{*k} \in L^2(\R)$ and any parameter $a > 0$. Apply H\"older's inequality with conjugate exponents $(k, \frac{k}{k-1})$ to $\int_{\R} |\widehat{f}(\theta)|^2 e^{-a\theta^2}\,d\theta$:
\begin{equation}\label{eq:gauss-holder}
  \int_{\R} |\widehat{f}(\theta)|^2 e^{-a\theta^2}\,d\theta
  \;\le\; \left(\int_{\R} |\widehat{f}(\theta)|^{2k}\,d\theta\right)^{\!\frac{1}{k}}
          \left(\int_{\R} e^{-\frac{k a}{k-1}\theta^2}\,d\theta\right)^{\!\frac{k-1}{k}}
  \;=\; \bigl(2\pi \|f^{*k}\|_2^2\bigr)^{\frac{1}{k}} \left(\frac{\pi(k-1)}{k a}\right)^{\!\frac{k-1}{2k}}.
\end{equation}
For the left-hand side, by Fubini's theorem and the Gaussian Fourier identity $\frac{1}{2\pi}\int_{\R} e^{-a\theta^2 - i\theta u}\,d\theta = (4\pi a)^{-1/2} e^{-u^2/(4a)}$,
\[
  \frac{1}{2\pi}\int_{\R} |\widehat{f}(\theta)|^2 e^{-a\theta^2}\,d\theta
  \;=\; \frac{1}{2\sqrt{\pi a}} \iint_{[0,1]^2} e^{-(x-y)^2/(4a)}\,f(x)\,f(y)\,dx\,dy.
\]
Since $t \mapsto e^{-t/(4a)}$ is convex on $[0,\infty)$, Jensen's inequality applied to the product probability measure $f(x)\,f(y)\,dx\,dy$ yields
\begin{align*}
  \iint_{[0,1]^2} e^{-(x-y)^2/(4a)}\,f(x)\,f(y)\,dx\,dy
  &\ge \exp\!\left(-\frac{1}{4a} \iint_{[0,1]^2} (x-y)^2\,f(x)\,f(y)\,dx\,dy\right) \\
  &= \exp\!\left(-\frac{\Var_f(X)}{2a}\right).
\end{align*}
By Popoviciu's inequality on $[0,1]$ (formalized discretely in \code{VariationalDuality.unit_interval_variance_le_quarter}), $\Var_f(X) = \mathbb{E}[X^2] - \mathbb{E}[X]^2 \le \mathbb{E}[X] - \mathbb{E}[X]^2 \le 1/4$, so $\int_{\R} |\widehat{f}(\theta)|^2 e^{-a\theta^2}\,d\theta \ge \sqrt{\pi/a}\,e^{-1/(8a)}$. Raising both sides of~\eqref{eq:gauss-holder} to the $k$-th power and solving for $\|f^{*k}\|_2^2$ gives
\[
  \|f^{*k}\|_2^2 \;\ge\; \frac{1}{2\sqrt{\pi a}} \left(\frac{k}{k-1}\right)^{\!\frac{k-1}{2}} e^{-k/(8a)}.
\]
Maximizing $a \mapsto a^{-1/2} e^{-k/(8a)}$ at $a = k/4$ yields~\eqref{eq:gj-lower}.

\textbf{Part (b).} Direct integration gives
\[
  |\widehat{f_\varepsilon}(\theta)| \;=\; \left|\cos\!\left(\frac{1-\varepsilon}{2}\theta\right)\right| \cdot \left|\frac{\sin(\frac{\varepsilon}{2}\theta)}{\frac{\varepsilon}{2}\theta}\right|.
\]
By Plancherel's identity and evenness, $\|f_\varepsilon^{*k}\|_2^2 = \frac{1}{\pi}\int_0^\infty |\widehat{f_\varepsilon}(\theta)|^{2k}\,d\theta$. Split $[0,\infty)$ at $\theta_1 \coloneqq \pi / (1 - \varepsilon)$ and $\theta_2 \coloneqq 4 / \varepsilon$ (note $\theta_1 < 2\pi < 8 < \theta_2$ since $\varepsilon < 1/2$).
\begin{enumerate}[leftmargin=1.6em,itemsep=2pt]
\item \emph{Central peak $[0, \theta_1]$:} For every $t \in [0, \pi/2)$, $\tan s \ge s$ gives $\ln \cos t = -\int_0^t \tan s\,ds \le -t^2/2$, so $|\cos t| \le e^{-t^2/2}$. Using $|\operatorname{sinc}(u)| \le 1$,
\[
  \frac{1}{\pi}\int_0^{\theta_1} |\widehat{f_\varepsilon}(\theta)|^{2k}\,d\theta
  \;\le\; \frac{1}{\pi}\int_0^\infty \exp\!\left(-k\,\frac{(1-\varepsilon)^2}{4}\theta^2\right) d\theta
  \;=\; \frac{1}{(1-\varepsilon)\sqrt{\pi k}}.
\]
\item \emph{Intermediate region $[\theta_1, \theta_2]$:} Here $u \coloneqq \frac{\varepsilon\theta}{2} \in [\frac{\pi\varepsilon}{2(1-\varepsilon)}, 2] \subset [\frac{\pi\varepsilon}{2}, 2]$. On $[0, 2]$, Taylor's theorem gives $\frac{\sin u}{u} \le 1 - \frac{u^2}{6} + \frac{u^4}{120} \le 1 - \frac{2}{15}u^2 \le 1 - \frac{u^2}{\pi^2} \le e^{-u^2/\pi^2}$ (since $\frac{2}{15} > \frac{1}{\pi^2}$). Hence $|\widehat{f_\varepsilon}(\theta)|^{2k} \le \exp(-2k u^2/\pi^2) \le \exp(-k\varepsilon^2/2)$, so
\[
  \frac{1}{\pi}\int_{\theta_1}^{\theta_2} |\widehat{f_\varepsilon}(\theta)|^{2k}\,d\theta
  \;\le\; \frac{\theta_2}{\pi} e^{-k\varepsilon^2/2} \;=\; \frac{4}{\pi \varepsilon} e^{-k\varepsilon^2/2}.
\]
\item \emph{High-frequency tail $[\theta_2, \infty)$:} Since $|\cos| \le 1$ and $|\sin u / u| \le 1/u$,
\[
  \frac{1}{\pi}\int_{4/\varepsilon}^{\infty} \left(\frac{2}{\varepsilon\theta}\right)^{\!2k} d\theta
  \;=\; \frac{4}{\pi(2k-1)\varepsilon}\,2^{-2k}.
\]
\end{enumerate}
Summing the three contributions gives~\eqref{eq:two-delta-upper}. Setting $\varepsilon = \sqrt{\frac{4\ln k}{k}}$ for $k \ge 80$ gives $e^{-k\varepsilon^2/2} = k^{-2}$ and $(1-\varepsilon)^{-1} = 1 + \varepsilon + O(\varepsilon^2)$, completing the proof.
\end{proof}

\begin{remark}[Connection to Green's Large-$k$ Bound and Extremizer Geometry]
Theorem~\ref{thm:asymp} clarifies both the asymptotic constant $\sqrt{\pi k}$ appearing in Green's large-$k$ $B_{2k}$ theorem~\cite{Green2001} (making the finite-$k$ factor explicit as $1 - \frac{1}{4k} + O(k^{-2})$ for every $k \ge 2$) and the mechanism behind the twin boundary peaks of $\mu_{*,k}$ near $x \in \{0, 1\}$ (Figure~\ref{fig:extremizers}): pushing $\Var(X)$ toward the Popoviciu ceiling $1/4$ maximizes the Gaussian envelope width $\sqrt{k}/2$, while boundary smoothing width $\varepsilon \sim \sqrt{(\ln k)/k}$ damps the binomial side-peaks of $(\frac12(\delta_0+\delta_1))^{*k}$. Even at small $k$,~\eqref{eq:gj-lower} already achieves $85.8\%$ of $1/\sqrt{\pi k}$ at $k = 2$ and $95.7\%$ at $k = 6$ (Table~\ref{tab:asymp}), while $I_k$ itself exceeds $1/\sqrt{\pi k}$ substantially at small $k$.
\end{remark}

\section{Exact Cardinal B-Spline / Bernstein Certification \texorpdfstring{($k = 2,\dots,6$)}{(k = 2,...,6)}}\label{sec:certs}

To bridge the gap between the asymptotic bound~\eqref{eq:gj-lower} and the true optimum $I_k$ for $k = 2, 3, 4, 5, 6$, we construct compact symmetric dyadic rational witness pairs $(h, g)$ for Theorem~\ref{thm:duality} whose exact norms and continuous infima reduce purely to $\N$ arithmetic.

\subsection{Exact Rational Spline Algebra}

Fix an even grid size $M \ge 2$ and positive integer scales $H_{\mathrm{scale}}, G_{\mathrm{scale}} \in \N$. Consider symmetric piecewise-constant step functions
\[
  h(x) \;=\; \frac{1}{H_{\mathrm{scale}}} \sum_{j=0}^{M-1} h_j\,\mathbf{1}_{[j/M,\,(j+1)/M)}(x), \qquad
  g(x) \;=\; \frac{1}{G_{\mathrm{scale}}} \sum_{j=0}^{kM-1} g_j\,\mathbf{1}_{[j/M,\,(j+1)/M)}(x),
\]
where $h_j, g_j \in \N_{>0}$ satisfy $h_{M-1-j} = h_j$, $g_{kM-1-j} = g_j$, and $\sum_{j=0}^{M-1} h_j = M H_{\mathrm{scale}}$ (so $h \in \Prob([0,1])$).

Let $d \coloneqq k - 1$ and let $N_d \coloneqq \mathbf{1}_{[0,1]}^{*k}$ denote the cardinal B-spline of degree $d$ supported on $[0, k]$. On each unit cell $[m, m+1]$ ($0 \le m \le d$), $N_d(m + s)$ ($s \in [0,1]$) is a degree-$d$ polynomial with exact rational Bernstein coefficients:
\begin{equation}\label{eq:bspline-bern}
  N_d(m + s) \;=\; \frac{1}{B_d} \sum_{r=0}^{d} b^{(d)}_{m,r}\,\binom{d}{r} s^r (1-s)^{d-r},
  \qquad s \in [0,1],
\end{equation}
where $B_d = d!$ and $b^{(d)}_{m,r} \in \N$ satisfy the exact partition of unity $\sum_{m=0}^d b^{(d)}_{m,r} = B_d$ for every $0 \le r \le d$ (verified in Lean~4 for $d = 1,\dots,5$ in \code{BernsteinBSplines.bspline_pou_deg1}--\texttt{5}).

\begin{proposition}[Exact Integer Representation of $\|h^{*k}\|_2^2$, $\|g\|_2^2$, and $\Phi_{h,g}$]\label{prop:spline-exact}
Let $a^{(k)} \coloneqq h_{\mathrm{int}}^{*k}$ (discrete $k$-fold convolution of $(h_0, \dots, h_{M-1})$) and $q^{(k)} \coloneqq h_{\mathrm{int}}^{*(k-1)} * g_{\mathrm{int}}$. Then:
\begin{enumerate}[label=(\alph*),leftmargin=1.8em,itemsep=2pt]
\item On each grid cell $x = \frac{j+s}{M}$ ($0 \le j \le kM-1$, $s \in [0,1]$),
\[
  h^{*k}\!\left(\frac{j+s}{M}\right) \;=\; \frac{1}{M^d H_{\mathrm{scale}}^k B_d} \sum_{r=0}^d C^{(h)}_{j,r} \binom{d}{r} s^r (1-s)^{d-r},
  \qquad C^{(h)}_{j,r} \coloneqq \sum_{m=0}^d a^{(k)}_{j-m}\, b^{(d)}_{m,r} \in \N,
\]
with $a^{(k)}_\ell \coloneqq 0$ outside $0 \le \ell \le kM - k$. Consequently, using the exact Bernstein Gram matrix $G^{(d)}_{r,s} = \frac{\binom{d}{r}\binom{d}{s}}{(2d+1)\binom{2d}{r+s}} = \frac{\Gamma^{(d)}_{r,s}}{\gamma_d}$ ($\gamma_d \in \{6, 30, 140, 630, 2772\}$ for $d = 1,\dots,5$),
\[
  \|h^{*k}\|_{L^2(\R)}^2 \;=\; \frac{\sum_{j=0}^{kM-1} (C^{(h)}_j)^\top \Gamma^{(d)} C^{(h)}_j}{M^{2k-1}\,H_{\mathrm{scale}}^{2k}\,B_d^2\,\gamma_d} \;\in\; \Q_{>0}.
\]
\item Exactly $\|g\|_{L^2(\R)}^2 = \frac{1}{M G_{\mathrm{scale}}^2} \sum_{j=0}^{kM-1} g_j^2 \in \Q_{>0}$.
\item On each cell $x = \frac{j+s}{M} \in [0,1]$ ($0 \le j \le M-1$, $s \in [0,1]$), $\Phi_{h,g}(x) = (\widetilde{h}^{*(k-1)} * g)(x)$ is a degree-$d$ Bernstein polynomial:
\[
  \Phi_{h,g}\!\left(\frac{j+s}{M}\right) \;=\; \frac{1}{M^d H_{\mathrm{scale}}^d G_{\mathrm{scale}} B_d} \sum_{r=0}^d C^{(\Phi)}_{j,r} \binom{d}{r} s^r (1-s)^{d-r},
\]
where $C^{(\Phi)}_{j,r} \coloneqq \sum_{m=0}^d q^{(k)}_{dM + j - m}\, b^{(d)}_{m,r} \in \N$ (with $q^{(k)}_\ell \coloneqq 0$ outside $0 \le \ell \le (d+k)M - k$).
\end{enumerate}
\end{proposition}

\begin{proof}
Let $u_M \coloneqq \mathbf{1}_{[0, 1/M)}$. Since $u_M^{*k}(x) = M^{-d} N_d(M x)$, expanding $h^{*k}$ by bilinearity of convolution yields
\[
  h^{*k}(x) \;=\; \frac{1}{M^d H_{\mathrm{scale}}^k} \sum_{\ell=0}^{kM-k} a^{(k)}_\ell\, N_d(M x - \ell).
\]
At $x = \frac{j+s}{M}$ with $s \in [0,1]$, $N_d(M x - \ell) = N_d(j - \ell + s)$ is nonzero only for $m \coloneqq j - \ell \in \{0,\dots,d\}$; substituting~\eqref{eq:bspline-bern} gives the cell formula in~(a). Integrating on each cell of length $1/M$ via $\int_0^1 \binom{d}{r}s^r(1-s)^{d-r}\binom{d}{s}s^s(1-s)^{d-s}\,ds = G^{(d)}_{r,s}$ yields the exact $L^2$ norm formula in~(a). Part~(b) follows from orthogonality of disjoint grid indicators.

For part~(c), because $h$ is symmetric on $[0,1]$ ($h_{M-1-j} = h_j$), its reflection satisfies $\widetilde{h}(y) = h(-y) = h(1 + y)$ for all $y \in \R$ (modulo endpoint measure zero). Iterating this shift $d = k-1$ times gives $\widetilde{h}^{*(k-1)}(y) = h^{*(k-1)}(y + d)$, and therefore
\begin{align*}
  \Phi_{h,g}(x) &= \bigl(\widetilde{h}^{*(k-1)} * g\bigr)(x) \;=\; \bigl(h^{*(k-1)} * g\bigr)(x + d) \\
  &= \frac{1}{M^d H_{\mathrm{scale}}^d G_{\mathrm{scale}}} \sum_{\ell=0}^{(d+k)M - k} q^{(k)}_\ell\, N_d\bigl(M(x + d) - \ell\bigr).
\end{align*}
Evaluating at $x = \frac{j+s}{M}$ gives $M(x + d) - \ell = dM + j - \ell + s$, which lies in $[m, m+1]$ precisely when $\ell = dM + j - m$ ($0 \le m \le d$); substituting~\eqref{eq:bspline-bern} yields~(c).
\end{proof}

By the all-degree Bernstein convex-hull property (\code{BernsteinBSplines.bern_convex_hull_all}: $\sum_{r=0}^d c_r \binom{d}{r} s^r (1-s)^{d-r} \ge \min_r c_r$ for all $s \in [0,1]$), the minimum of $\Phi_{h,g}$ on any sub-cell is bounded below by the minimum of its Bernstein control points. Whenever a cell's minimum control point falls below the global endpoint minimum, exact integer de Casteljau midpoint subdivision replaces its coefficient vector $c$ by two exact integer vectors $c_L, c_R$ scaled by $2^d$, halving the cell width while preserving the exact polynomial representation on each sub-interval.

\subsection{Certified Lower and Upper Brackets for \texorpdfstring{$k = 2, 3, 4, 5, 6$}{k = 2, 3, 4, 5, 6}}

We synthesized compact symmetric block-encoded witnesses $(h, g)$ for $k = 2, 3, 4, 5, 6$ via sequential quadratic programming on the low-dimensional block space, rounded them to exact positive integers with exact normalization $\sum h_j = M H_{\mathrm{scale}}$, and certified every bound via Proposition~\ref{prop:spline-exact} and Theorem~\ref{thm:duality}.

\begin{theorem}[Certified $k$-Fold $L^2$ Autoconvolution Brackets]\label{thm:certs}
The exact dyadic rational witnesses printed verbatim in Appendix~\ref{app:certs} unconditionally certify:
\begin{align*}
  I_2 &\;\ge\; \frac{5717}{10000} \;=\; 0.57170 \;>\; \frac{4}{7}, & I_2 &\;\le\; 0.5752938 \quad (\text{gap } 0.624\%), \\
  I_3 &\;\ge\; \frac{21033}{50000} \;=\; 0.42066, & I_3 &\;\le\; 0.4296120 \quad (\text{gap } 2.083\%), \\
  I_4 &\;\ge\; \frac{214}{625} \;=\; 0.34240, & I_4 &\;\le\; 0.3545977 \quad (\text{gap } 3.438\%), \\
  I_5 &\;\ge\; \frac{14693}{50000} \;=\; 0.29386, & I_5 &\;\le\; 0.3075142 \quad (\text{gap } 4.438\%), \\
  I_6 &\;\ge\; \frac{13127}{50000} \;=\; 0.26254, & I_6 &\;\le\; 0.2740724 \quad (\text{gap } 4.206\%).
\end{align*}
\end{theorem}

\begin{proof}
For each $k \in \{2, 3, 4, 5, 6\}$, the block widths and positive integer heights in Appendix~\ref{app:certs} define symmetric witnesses $h \in \Prob([0,1])$ and $g \in L^2([0,k])$. Proposition~\ref{prop:spline-exact} yields exact positive rational values $\|h^{*k}\|_2^2 = Q_k / D_{h,k}$ (simultaneously giving the primal upper bound $I_k \le \|h^{*k}\|_2^2$) and $\|g\|_2^2 = S_{g,k} / D_{g,k}$, together with exact integer de Casteljau leaf bounds certifying $\min_{x \in [0,1]} \Phi_{h,g}(x) \ge m_k / D_{\Phi,k} > 0$. Cross-multiplying~\eqref{eq:weak-duality} verifies the exact integer inequality
\[
  m_k^{2k}\, D_{g,k}^k\, D_{h,k}^{k-1}\, q_k \;\ge\; p_k\, D_{\Phi,k}^{2k}\, S_{g,k}^k\, Q_k^{k-1}
\]
for every $(p_k, q_k) \in \{(5717, 10000),\, (21033, 50000),\, (214, 625),\, (14693, 50000),\, (13127, 50000)\}$. Every inequality is machine-checked inside the pure Lean~4.36.0 kernel (Section~\ref{sec:lean}) and independently confirmed by our AST-audited zero-float Python verifier ($668$ exact integer assertions; SHA-256 of \code{data/certificates.json}: \code{e20a5ef654fe6b413cc727cf10ebfe901170b009a251cdc63a4ca254fadd91cd}).
\end{proof}

\begin{table}[t]
\centering
\caption{Comparison of Theorem~\ref{thm:asymp} (non-asymptotic Gaussian--Jensen lower bound $I_k^{\mathrm{GJ}}$ and exact limit $1/\sqrt{\pi k}$) against our pure-kernel certified intervals $[I_k^{\mathrm{cert}}, I_k^{\mathrm{ub}}]$ of Theorem~\ref{thm:certs}.}\label{tab:asymp}
\vspace{4pt}
\small
\begin{tabular}{@{}rccccccr@{}}
\toprule
$k$ & $1/\sqrt{\pi k}$ & $I_k^{\mathrm{GJ}}$~\eqref{eq:gj-lower} & $I_k^{\mathrm{GJ}}\sqrt{\pi k}$ & $I_k^{\mathrm{cert}}$ (exact) & $[I_k^{\mathrm{lb}},\, I_k^{\mathrm{ub}}]$ & $\sqrt{k}\,I_k^{\mathrm{cert}}$ & Gap \\
\midrule
$2$ & $0.398942$ & $0.342198$ & $0.8578$ & $5717/10000$ & $[0.5717057,\, 0.5752938]$ & $0.80851$ & $0.62\%$ \\
$3$ & $0.325735$ & $0.296352$ & $0.9098$ & $21033/50000$ & $[0.4206613,\, 0.4296120]$ & $0.72861$ & $2.08\%$ \\
$4$ & $0.282095$ & $0.263424$ & $0.9338$ & $214/625$ & $[0.3424053,\, 0.3545977]$ & $0.68481$ & $3.44\%$ \\
$5$ & $0.252313$ & $0.239118$ & $0.9477$ & $14693/50000$ & $[0.2938658,\, 0.3075142]$ & $0.65710$ & $4.44\%$ \\
$6$ & $0.230329$ & $0.220371$ & $0.9568$ & $13127/50000$ & $[0.2625450,\, 0.2740724]$ & $0.64310$ & $4.21\%$ \\
\midrule
$20$ & $0.126157$ & $0.124563$ & $0.9874$ & --- & --- & $\to 0.56419$ & --- \\
$100$ & $0.056419$ & $0.056278$ & $0.9975$ & --- & --- & $\to 0.56419$ & --- \\
$256$ & $0.035262$ & $0.035227$ & $0.9990$ & --- & --- & $\to 0.56419$ & --- \\
\bottomrule
\end{tabular}
\end{table}

\begin{figure}[t]
\centering
\includegraphics[width=\textwidth]{../figures/fig1_extremizers_and_duality.pdf}
\caption{Left: Optimized symmetric dyadic step witnesses $h_k \in \Prob([0,1])$ for $k = 2,\dots,6$, illustrating the progressive concentration of mass toward the endpoints $x \in \{0, 1\}$ predicted by Theorem~\ref{thm:asymp}. Right: Exact degree-$(k-1)$ dual potentials $\Phi_{h,g} = \widetilde{h}^{*(k-1)} * g$ normalized by their certified lower bounds, demonstrating near-constant Euler--Lagrange flatness across $[0,1]$.}\label{fig:extremizers}
\end{figure}

\section{Explicit Finite-\texorpdfstring{$N$}{N} Reduction to \texorpdfstring{$B_{2k}$, $B_{2k-1}$, and $B_k[g]$}{B2k, B2k-1, and Bk[g]} Sets}\label{sec:bh}

We now convert every lower bound on $I_k$ into explicit, compactness-free finite-$N$ upper bounds on $B_{2k}$, $B_{2k-1}$, and $B_k[g]$ sets. For any finite set $A \subseteq \{1,\dots,N\}$ and integers $p, q \ge 1$, write
\begin{align*}
  r_{pA}(s) &\coloneqq \bigl|\{(a_1,\dots,a_p) \in A^p : a_1 + \dots + a_p = s\}\bigr|, \\
  r_{pA - qA}(d) &\coloneqq \bigl|\{(a, b) \in A^p \times A^q : \textstyle\sum_{i=1}^p a_i - \sum_{j=1}^q b_j = d\}\bigr|.
\end{align*}
A tuple $(a_1,\dots,a_p, b_1,\dots,b_q) \in A^{p+q}$ is \emph{non-degenerate} if all $p+q$ coordinates are pairwise distinct.

\begin{lemma}[Unified $B_{p+q}$ Difference-Uniqueness Lemma]\label{lem:diff-uniq}
If $A \subseteq \Z$ is a $B_{p+q}$ set, then for every $d \in \Z$ there are at most $p!\,q!$ non-degenerate tuples $(a, b) \in A^p \times A^q$ satisfying $\sum_{i=1}^p a_i - \sum_{j=1}^q b_j = d$.
\end{lemma}

\begin{proof}
Suppose $(a, b)$ and $(a', b')$ are two non-degenerate tuples with the same difference $d$. Rearranging yields $\sum_{i=1}^p a_i + \sum_{j=1}^q b'_j = \sum_{i=1}^p a'_i + \sum_{j=1}^q b_j$. Because $A$ is a $B_{p+q}$ set, the $(p+q)$-element multisets $a \uplus b'$ and $a' \uplus b$ coincide. Since $a$ and $b$ are duplicate-free and disjoint (and likewise $a', b'$), occurrence counting at every $x \in \Z$ forces $a = a'$ and $b = b'$ as multisets (formally verified in \code{FiniteNBhCounting.bh_difference_uniqueness}). Hence $(a', b')$ must be obtained by permuting the $p$ distinct entries of $a$ and the $q$ distinct entries of $b$ independently, giving at most $p!\,q!$ choices.
\end{proof}

\begin{theorem}[Explicit Finite-$N$ $B_{2k}$ and $B_{2k-1}$ Upper Bounds]\label{thm:bh}
Let $k \ge 2$ be an integer, and let $I_k > 0$ be the $k$-fold $L^2$ autoconvolution constant~\eqref{eq:Ik-def}.
\begin{enumerate}[label=(\alph*),leftmargin=1.8em,itemsep=2pt]
\item \emph{Even orders $h = 2k$:} Every $B_{2k}$ set $A \subseteq \{1,\dots,N\}$ of cardinality $m = |A|$ satisfies, for every integer window width $L \ge 1$,
\begin{equation}\label{eq:b2k-L}
  m^{2k} \;\le\; \frac{(k!)^2}{I_k}(N + L) + \frac{k(2k-1)}{I_k}\cdot\frac{(N + L)\,m^{2k-1}}{L}.
\end{equation}
Choosing $L = \lceil N^{1 - \frac{1}{4k}} \rceil$ yields, for every $N \ge 1$,
\begin{align*}
  F_{2k}(N)^{2k} &\le \frac{(k!)^2}{I_k}\,N + C_k^{\mathrm{even}}\,N^{1 - \frac{1}{4k}}, \\
  C_k^{\mathrm{even}} &\coloneqq \frac{2(k!)^2 + 2k(2k-1)\bigl((2k)!\,2k\bigr)^{1-\frac{1}{2k}}}{I_k},
\end{align*}
and consequently $c_{2k} \le (k!)^2 / I_k$.
\item \emph{Odd orders $h = 2k-1$:} Every $B_{2k-1}$ set $A \subseteq \{1,\dots,N\}$ of cardinality $m = |A|$ satisfies, for every $L \ge 1$,
\begin{equation}\label{eq:b2k1-L}
  m^{2k-1} \;\le\; \frac{k!\,(k-1)!}{I_k}(N + L) + \frac{(k-1)(2k-1)}{I_k}\cdot\frac{(N + L)\,m^{2k-2}}{L}.
\end{equation}
Choosing $L = \lceil N^{1 - \frac{1}{4k-2}} \rceil$ yields, for every $N \ge 1$,
\begin{align*}
  F_{2k-1}(N)^{2k-1} &\le \frac{k!\,(k-1)!}{I_k}\,N + C_k^{\mathrm{odd}}\,N^{1 - \frac{1}{4k-2}}, \\
  C_k^{\mathrm{odd}} &\coloneqq \frac{2k!(k-1)! + 2(k-1)(2k-1)\bigl((2k-1)!\,(2k-1)\bigr)^{1-\frac{1}{2k-1}}}{I_k},
\end{align*}
and consequently $c_{2k-1} \le k!(k-1)! / I_k$.
\end{enumerate}
\end{theorem}

\begin{proof}
Set $T \coloneqq N + L$, $u_L \coloneqq \mathbf{1}_{[0, L)}$, and $\nu_A \coloneqq \sum_{a \in A} \delta_{a-1}$. Define the smoothed step density
\[
  f_{A,L}(x) \;\coloneqq\; \frac{T}{m L}\,(\nu_A * u_L)(T x) \;=\; \frac{T}{m L} \sum_{a \in A} \mathbf{1}_{\left[\frac{a-1}{T},\,\frac{a-1+L}{T}\right)}(x).
\]
Since $1 \le a \le N$, we have $f_{A,L} \in \Prob([0,1])$. By scaling of $k$-fold convolution,
\begin{equation}\label{eq:smooth-energy}
  I_k \;\le\; \|f_{A,L}^{*k}\|_{L^2(\R)}^2
  \;=\; \frac{T}{m^{2k} L^{2k}} \|\nu_A^{*k} * u_L^{*k}\|_{L^2(\R)}^2
  \;=\; \frac{T}{m^{2k} L^{2k}} \sum_{d \in \Z} w_{L,k}(d)\, r_{kA - kA}(-d),
\end{equation}
where $w_{L,k}(d) \coloneqq \int_{\R} u_L^{*k}(t)\,u_L^{*k}(t+d)\,dt \ge 0$. Observe two exact properties of $w_{L,k}$:
\begin{enumerate}[leftmargin=1.6em,itemsep=1pt]
\item Since $\sum_{n \in \Z} u_L(t + n) = L$ identically for all $t \in \R$, induction on $k$ gives $\sum_{n \in \Z} u_L^{*k}(t + n) = L^k$ identically, and integrating against $u_L^{*k}(t)$ yields $\sum_{d \in \Z} w_{L,k}(d) = L^k \int u_L^{*k} = L^{2k}$ (for $k=1$, the tent sum $\sum_{|d|<L}(L-|d|) = L^2$ is formalized in \code{FiniteNBhCounting.tentSum_eq_sq}).
\item By Cauchy--Schwarz and $\|u_L^{*k}\|_\infty \le L^{k-1}$, we have $0 \le w_{L,k}(d) \le w_{L,k}(0) = \|u_L^{*k}\|_2^2 \le \|u_L^{*k}\|_\infty \|u_L^{*k}\|_1 \le L^{2k-1}$ for all $d \in \Z$.
\end{enumerate}

\textbf{Part (a).} Split each $2k$-tuple in $r_{kA-kA}(-d)$ into non-degenerate and degenerate tuples. By Lemma~\ref{lem:diff-uniq} with $p = q = k$, $r_{kA-kA}^{\mathrm{nondeg}}(-d) \le (k!)^2$ for every $d \in \Z$, contributing at most $(k!)^2 L^{2k}$ to the sum in~\eqref{eq:smooth-energy}. Any degenerate tuple has at least one matching pair among its $2k$ coordinates; by the union bound over $\binom{2k}{2} = k(2k-1)$ pairs, the total degenerate count across all $d \in \Z$ is at most $k(2k-1)\,m^{2k-1}$, contributing at most $L^{2k-1}\cdot k(2k-1)\,m^{2k-1}$. Substituting both bounds into~\eqref{eq:smooth-energy} and rearranging (formalized in \code{FiniteNBhCounting.b2k_finite_n_implication}) yields~\eqref{eq:b2k-L}. For any $B_h$ set $A \subseteq \{1,\dots,N\}$, the $\binom{m+h-1}{h} \ge m^h / h!$ unordered $h$-multisums of $A$ are distinct integers in $\{h,\dots,hN\}$, so $m^h \le h!\,hN$. Taking $h = 2k$ and $L = \lceil N^{1-1/(4k)} \rceil$ (which satisfies $N^{1-1/(4k)} \le L \le \min(N, 2N^{1-1/(4k)})$ and $N + L \le 2N$ for every $N \ge 1$) gives $L \le 2N^{1-1/(4k)}$ and $(N+L)m^{2k-1}/L \le 2((2k)!\,2k)^{1-1/(2k)} N^{1-1/(4k)}$, yielding the explicit constant $C_k^{\mathrm{even}}$.

\textbf{Part (b).} Split off the last summand $b_k \in A$:
\begin{align*}
  r_{kA-kA}(-d) &= \sum_{s \in \Z} r_{kA}(s)\,r_{kA}(s+d)
  \;=\; \sum_{b_k \in A} \sum_{s \in \Z} r_{kA}(s)\,r_{(k-1)A}(s+d-b_k) \\
  &= \sum_{b_k \in A} r_{kA - (k-1)A}(b_k - d).
\end{align*}
For each $b_k \in A$, split the $(2k-1)$-tuples $(a_1,\dots,a_k, b_1,\dots,b_{k-1})$ into non-degenerate and degenerate tuples. By Lemma~\ref{lem:diff-uniq} ($p = k, q = k-1$), each $(b_k, d)$ admits at most $k!(k-1)!$ non-degenerate tuples summing to $b_k - d$, contributing at most $m\cdot k!(k-1)!\,L^{2k}$. Meanwhile, the union bound over $\binom{2k-1}{2} = (k-1)(2k-1)$ pairs times $m$ choices for $b_k$ limits the total degenerate count across all $d \in \Z$ to $(k-1)(2k-1)\,m^{2k-1}$, contributing at most $(k-1)(2k-1)\,m^{2k-1} L^{2k-1}$. Substituting into~\eqref{eq:smooth-energy} and dividing by $m$ gives~\eqref{eq:b2k1-L}. Applying the same counting bound $m^{2k-1} \le (2k-1)!\,(2k-1)N$ with $L = \lceil N^{1-1/(4k-2)} \rceil$ (so $N + L \le 2N$ and $L \le 2N^{1-1/(4k-2)}$ for all $N \ge 1$) yields the explicit constant $C_k^{\mathrm{odd}}$.
\end{proof}

\begin{corollary}[Exact Zero-Error Finite-$N$ Bound for {$B_k[g]$} Sets]\label{cor:bkg}
For every $k \ge 2$, every $g \ge 1$, and every $N \ge 1$,
\begin{equation}\label{eq:bkg-exact}
  F_{B_k[g]}(N)^k \;\le\; \frac{g\cdot k!}{I_k}\,N.
\end{equation}
Combining~\eqref{eq:bkg-exact} with Theorem~\ref{thm:asymp}(a) yields, for all $k \ge 2$, $g \ge 1$, and $N \ge 1$,
\[
  F_{B_k[g]}(N)^k \;\le\; \sqrt{\pi k}\,e^{1/2}\left(1 + \frac{1}{k-1}\right)^{\!-\frac{k-1}{2}} k!\,gN
  \;=\; \sqrt{\pi k}\Bigl(1 + \frac{1}{4k} + O(k^{-2})\Bigr) k!\,gN,
\]
which makes the large-$k$ $\sqrt{\pi k}$ scaling of Green's $L^2$ autoconvolution method~\cite{Green2001} completely explicit and error-free for $B_k[g]$ sets (improving the linear-in-$k$ constant $(e/\pi)\,k\cdot k!\,gN$ of Johnston--Tait--Timmons~\cite{JohnstonTaitTimmons2022} asymptotically by $\sim (e/\pi^{3/2})\sqrt{k}$). Substituting Theorem~\ref{thm:certs} into~\eqref{eq:bkg-exact} yields explicit zero-error constants beating~\eqref{eq:jtt-bound} by $5.0\%$--$23.3\%$ for $k = 3, 4, 5, 6$ (Table~\ref{tab:bkg}).
\end{corollary}

\begin{proof}
Let $A \subseteq \{1,\dots,N\}$ be a $B_k[g]$ set of size $m = |A|$, and set $f_A(x) \coloneqq \frac{N}{m}\sum_{a \in A} \mathbf{1}_{[\frac{a-1}{N},\,\frac{a}{N})}(x) \in \Prob([0,1])$. Because every integer has at most $g$ unordered $k$-fold sum representations in $A$, we have $r_{kA}(s') \le g\cdot k!$ for every $s' \in \Z$. Applying~\eqref{eq:smooth-energy} with $L = 1$ and $T = N$ (where $\sum_{s'} w_{1,k}(s'-s) = 1$ for every $s \in \Z$) gives
\[
  I_k \;\le\; \|f_A^{*k}\|_2^2
  \;=\; \frac{N}{m^{2k}} \sum_{s, s' \in \Z} r_{kA}(s)\,r_{kA}(s')\,w_{1,k}(s' - s)
  \;\le\; \frac{N\cdot g\cdot k!}{m^{2k}} \sum_{s \in \Z} r_{kA}(s)
  \;=\; \frac{g\cdot k!\,N}{m^k},
\]
which rearranges directly to~\eqref{eq:bkg-exact} with zero error term.
\end{proof}

\begin{table}[t]
\centering
\caption{Certified upper bounds on $c_h = \limsup_{N\to\infty} F_h(N)^h/N$ for $h = 3,\dots,12$ (Theorems~\ref{thm:certs} and~\ref{thm:bh}), compared against Jia~\cite{Jia1993} / Chen--Graham~\cite{Chen1994,Graham1996} (J/CG), explicit bounds from Cilleruelo~\cite{Cilleruelo2001}, Green~\cite{Green2001}, and White~\cite{White2024}, and the large-$k$ asymptotic leading term $\sqrt{\pi k}\,(k!)^2$ (even $h=2k$) or $\sqrt{\pi k}\,k!(k-1)!$ (odd $h=2k-1$) shown for reference only (not a proven finite-$k$ bound).}\label{tab:records}
\vspace{4pt}
\small
\begin{tabular}{@{}rrrcrrr@{}}
\toprule
$h$ & $k$ & J/CG~\eqref{eq:jia-cg} & Explicit Prior Bounds & Asymp.\ ref.\ ($\sqrt{\pi k}$) & \textbf{This work} & vs.\ J/CG \\
\midrule
$3$  & $2$ & $4$ & $3.910$~\cite{Cilleruelo2001}; $3.5$~\cite{Green2001}; $\mathbf{3.4808}$~\cite{White2024} & $5.013$ & $3.49834$ & $-12.5\%$ \\
$4$  & $2$ & $8$ & $7.821$~\cite{Cilleruelo2001}; $7.0$~\cite{Green2001}; $\mathbf{6.9617}$~\cite{White2024} & $10.027$ & $6.99668$ & $-12.5\%$ \\
\midrule
$5$  & $3$ & $36$ & --- & $36.840$ & $\mathbf{28.52661}$ & $-20.8\%$ \\
$6$  & $3$ & $108$ & $96$~\cite{Cilleruelo2001} & $110.520$ & $\mathbf{85.57981}$ & $-20.8\%$ \\
$7$  & $4$ & $576$ & --- & $510.468$ & $\mathbf{420.56075}$ & $-27.0\%$ \\
$8$  & $4$ & $2{,}304$ & --- & $2{,}041.872$ & $\mathbf{1{,}682.24300}$ & $-27.0\%$ \\
$9$  & $5$ & $14{,}400$ & --- & $11{,}414.41$ & $\mathbf{9{,}800.58532}$ & $-31.9\%$ \\
$10$ & $5$ & $72{,}000$ & --- & $57{,}072.07$ & $\mathbf{49{,}002.92657}$ & $-31.9\%$ \\
$11$ & $6$ & $518{,}400$ & --- & $375{,}114.9$ & $\mathbf{329{,}092.70969}$ & $-36.5\%$ \\
$12$ & $6$ & $3{,}110{,}400$ & --- & $2{,}250{,}689.2$ & $\mathbf{1{,}974{,}556.25810}$ & $-36.5\%$ \\
\bottomrule
\end{tabular}
\end{table}

\begin{table}[t]
\centering
\caption{Exact zero-error $B_k[g]$ upper-bound multipliers $C_{k,g}$ in $F_{B_k[g]}(N)^k \le C_{k,g}\,gN$ (Corollary~\ref{cor:bkg}, valid for all $N \ge 1, g \ge 1$), compared against trivial counting $k\cdot k!$ and the asymptotic Johnston--Tait--Timmons (JTT) bound~\eqref{eq:jtt-bound}~\cite{JohnstonTaitTimmons2022}. For $k = 2$, White's $I_2 \ge 0.574575$~\cite{White2024} yields $3.4808\,gN$ (and Yu~\cite{Yu2007} gives tighter bounds for small fixed $g$).}\label{tab:bkg}
\vspace{4pt}
\small
\begin{tabular}{@{}rrrrrr@{}}
\toprule
$k$ & Trivial $k\cdot k!$ & JTT~\cite{JohnstonTaitTimmons2022} ($1+o(1)$) & \textbf{This work (exact $\forall N \ge 1$)} & vs.\ Trivial & vs.\ JTT \\
\midrule
$2$ & $4$ & $3.4976$ & $3.49834$ ($< 3.5$~\cite{Green2001}) & $-12.5\%$ & $+0.02\%$ \\
$3$ & $18$ & $15.0113$ & $\mathbf{14.26331}$ & $-20.8\%$ & $-5.0\%$ \\
$4$ & $96$ & $79.3811$ & $\mathbf{70.09346}$ & $-27.0\%$ & $-11.7\%$ \\
$5$ & $600$ & $495.9588$ & $\mathbf{408.35773}$ & $-31.9\%$ & $-17.7\%$ \\
$6$ & $4{,}320$ & $3{,}577.7320$ & $\mathbf{2{,}742.43925}$ & $-36.5\%$ & $-23.3\%$ \\
\bottomrule
\end{tabular}
\end{table}

\begin{figure}[t]
\centering
\includegraphics[width=\textwidth]{../figures/fig2_bh_records_and_asymptotics.pdf}
\caption{Left: Convergence of $\sqrt{k}\,I_k$ to the exact limit $1/\sqrt{\pi}$ (Theorem~\ref{thm:asymp}), contrasting the certified brackets $[I_k^{\mathrm{lb}}, I_k^{\mathrm{ub}}]$ for $k = 2,\dots,6$ with the computer-free Gaussian--Jensen lower bound~\eqref{eq:gj-lower}. Right: Percentage reductions in the $B_{2k}$ upper-bound constant $c_{2k}$ relative to Jia's baseline $k(k!)^2$ across $B_4$--$B_{12}$.}\label{fig:records}
\end{figure}

\section{Pure-Kernel Lean~4.36.0 Formalization and Zero-Float Audit}\label{sec:lean}

To eliminate floating-point rounding or unverified compiler shortcuts, we formalized both the finite algebraic infrastructure and the verification of all five certificates ($k = 2,\dots,6$) in a standalone, Mathlib-free (\texttt{Init}-only) Lean~4.36.0 library (\texttt{AutoconvolutionBh}) compiled with \texttt{-DwarningAsError=true}, publicly archived together with all Python verification scripts and data at \url{https://github.com/lluiseriksson/kfold-autoconvolution-bh-duality}.

\subsection{Architecture and Kronecker Packing Soundness}

The Lean library comprises four modules totaling $35$ audited theorems:
\begin{itemize}[leftmargin=1.5em,itemsep=2pt]
\item \code{AutoconvolutionBh.VariationalDuality}: Proves the Master Duality power-scaling core (\code{master_duality_power_scaling}), the exact complex parallelogram law (\code{complex_parallelogram}) and all-$k$ Clarkson--binomial inequality (\code{bernoulli_clarkson_binomial}), Hilbert projection deficit (\code{hilbert_stability_deficit}, \code{lagrange_stability_2d}), and the discrete Popoviciu variance bound on $[0, S]$ (\code{unit_interval_variance_le_quarter}).
\item \code{AutoconvolutionBh.BernsteinBSplines}: Proves the \emph{all-degree} Bernstein partition of unity (\code{bern_pou_all}: $\sum_{r=0}^d B_{d,r}(t, u) = (t+u)^d$ for all $d \in \N$) and \emph{all-degree} Bernstein convex-hull lower bound (\code{bern_convex_hull_all}), together with de Casteljau midpoint soundness (\code{deCasteljau_left_deg2}), Bernstein Gram positivity, and cardinal B-spline partition-of-unity checks through degree~$5$.
\item \code{AutoconvolutionBh.FiniteNBhCounting}: Proves the unified $B_{p+q}$ difference-uniqueness lemma (\code{bh_difference_uniqueness}), exact tent-weight summation (\code{tentSum_eq_sq}), and finite-$N$ energy implication (\code{b2k_finite_n_implication}).
\item \code{AutoconvolutionBh.ExactCertificates}: Embeds all five certificates of Appendix~\ref{app:certs} as strictly positive \texttt{Nat} structures and verifies every certificate \emph{directly inside the Lean~4 kernel by definitional equality} (\texttt{rfl}) with zero \texttt{native\_decide} (\texttt{0 Lean.ofReduceBool}).
\end{itemize}

Because every witness satisfies $h_j > 0$ and $g_j > 0$, we pack integer sequences into a single base-$B$ natural number $\mathrm{pack}_B([a_0,\dots,a_{n-1}]) \coloneqq \sum_{j=0}^{n-1} a_j B^j$ with $B = 2^{128}$, verify the strict zero-carry conditions $(\sum h_j)^k < B$ and $(\sum h_j)^{k-1}(\sum g_j) < B$ (for $k = 6$, $(\sum h_j)^6 \approx 1.22 \times 10^{34} < 2^{128} \approx 3.40 \times 10^{38}$), execute $h^{*k}$ and $h^{*(k-1)} * g$ via single GMP \texttt{Nat.pow}/\texttt{Nat.mul} kernel primitives, and unpack the exact convolution coefficients. We prove both the Kronecker homomorphism (\code{packNat_convSpec}: $\mathrm{pack}_B(\mathrm{convSpec}(a, b)) = \mathrm{pack}_B(a)\cdot\mathrm{pack}_B(b)$) and exact zero-carry round-tripping (\code{unpackNat_packNat}) constructively in Lean~4. All five kernel proofs (\code{cert_k2_valid} through \code{cert_k6_valid}) compile in $65$ seconds with zero \texttt{ofReduceBool} and depend solely on \texttt{[propext]}, while all eleven record corollaries (\code{cert_k2_beats_green_4_7}, \code{c3_lt_35_10}, \code{c4_lt_7}, \dots, \code{c12_le_1974557}) depend on \emph{no axioms at all}.

\subsection{Independent AST-Audited Zero-Float Python Verification}

Independently, \code{scripts/verify_autoconvolution.py} parses its own Python AST to enforce \texttt{float\_literals = 0}, \texttt{float\_calls = 0}, and \texttt{ast\_div\_nodes = 0}, and recomputes all cardinal B-spline tables, Bernstein Gram matrices, discrete convolutions, de Casteljau leaves, and cross-multiplied Master Theorem inequalities from \code{data/certificates.json} ($668$ exact integer assertions; $6/6$ adversarial \texttt{pytest} checks verifying rejection of inflated bounds, unnormalized $h$, and perturbed $g$).

\subsection{Scope of Formalization and Honest Trust Boundary}

For complete transparency, we delineate the exact trust boundary between machine-checked Lean~4 proofs and analytic proofs in Sections~\ref{sec:duality}--\ref{sec:bh}:
\begin{itemize}[leftmargin=1.5em,itemsep=2pt]
\item \emph{Machine-checked in Lean~4.36.0 kernel (0 \texttt{sorryAx}, 0 \texttt{ofReduceBool}):} All finite algebraic and combinatorial cores (Master Duality power scaling, complex parallelogram law, all-$k$ Clarkson--binomial stability core, Hilbert stability deficit, discrete Popoviciu bound, all-degree Bernstein partition of unity and convex-hull bound, degree-$2$ de Casteljau soundness, $B_{p+q}$ multiset uniqueness, Kronecker packing/unpacking soundness, exact verification of all five certificates $k = 2,\dots,6$, and all $c_3$--$c_{12}$ rational inequalities).
\item \emph{Proved analytically in text:} Measure-theoretic and Fourier-analytic steps (weak-$*$ compactness and Fourier uniqueness in Theorem~\ref{thm:uniqueness-stability}, Plancherel--H\"older and monotone convergence in Theorem~\ref{thm:duality}, Gaussian Fourier transform and Taylor estimates in Theorem~\ref{thm:asymp}, the continuous-spline integral identity of Proposition~\ref{prop:spline-exact}, and de Casteljau midpoint subdivision identities for degrees $d = 3, 4$, noting that the $k = 2$ and $k = 6$ certificates require zero subdivision).
\end{itemize}

\section{Discussion and Open Problems}\label{sec:open}

Our results point to three concrete open problems:
\begin{enumerate}[leftmargin=1.6em,itemsep=2pt]
\item \emph{Regularity, strict positivity, and boundary singularity of $\mu_{*,k}$ for $k \ge 3$:} Theorem~\ref{thm:uniqueness-stability} establishes existence, uniqueness, and reflection symmetry of the Radon minimizer $\mu_{*,k} \in \Meas([0,1])$, and Figure~\ref{fig:extremizers} exhibits twin boundary peaks near $x \in \{0, 1\}$. Determining whether $\mu_{*,k}$ is absolutely continuous, strictly positive, and real-analytic on $(0,1)$ for every $k \ge 3$---and computing its exact boundary blow-up exponent as $x \to 0^+$---remains open.
\item \emph{Sharp second-order asymptotics of $\sqrt{k}\,I_k$:} Theorem~\ref{thm:asymp} establishes $\lim_{k\to\infty} \sqrt{k}\,I_k = 1/\sqrt{\pi}$ with lower error $-O(k^{-1})$ and upper error $+O(\sqrt{(\ln k)/k})$. For $2 \le k \le 6$, Table~\ref{tab:asymp} places $\sqrt{k}\,I_k$ strictly above $\pi^{-1/2}$, whereas the lower bound~\eqref{eq:gj-lower} approaches $\pi^{-1/2}$ from below; determining whether $\sqrt{k}\,I_k > \pi^{-1/2}$ for all $k \ge 2$ and establishing the exact second-order asymptotic of $\sqrt{k}\,I_k - \pi^{-1/2}$ remain open.
\item \emph{Extension to $L^p$ autoconvolutions and modular $B_h$ problems:} Replacing Plancherel--H\"older by Young--Hausdorff--Young inequalities may yield analogous decoupled dual functionals for the $L^p$ infimum $\inf_{f \in \Prob([0,1])} \|f^{*k}\|_{L^p}^p$ ($p \neq 2$) and for modular $B_h$ sets on $\Z/N\Z$.
\end{enumerate}

\appendix
\section{Compact Dyadic Rational Certificates \texorpdfstring{($k = 2,\dots,6$)}{(k = 2,...,6)}}\label{app:certs}

Every symmetric witness $(h, g)$ is encoded by its left-half run lengths (\texttt{w\_half\_h}, \texttt{w\_half\_g}) and strictly positive integer heights (\texttt{h\_blk\_int}, \texttt{g\_blk\_int}), mirrored to form the length-$M$ vector $h_{\mathrm{int}}$ and length-$kM$ vector $g_{\mathrm{int}}$. Every entry below is reproduced verbatim from \code{data/certificates.json} (SHA-256 \code{e20a5ef654fe6b413cc727cf10ebfe901170b009a251cdc63a4ca254fadd91cd}) and matches \code{AutoconvolutionBh/ExactCertificates.lean} identically.

""" + appendix_tex + r"""
\begin{thebibliography}{12}

\bibitem{BoseChowla1962}
R.~C. Bose and S.~Chowla,
\emph{Theorems in the additive theory of numbers},
Comment.\ Math.\ Helv.\ \textbf{37} (1962/63), 141--147.

\bibitem{Chen1994}
S.~Chen,
\emph{On the size of finite Sidon sequences},
Proc.\ Amer.\ Math.\ Soc.\ \textbf{121} (1994), 353--356.

\bibitem{Cilleruelo2001}
J.~Cilleruelo,
\emph{New upper bounds for finite $B_h$ sequences},
Adv.\ Math.\ \textbf{159} (2001), no.~1, 1--17.

\bibitem{CillerueloRuzsaTrujillo2002}
J.~Cilleruelo, I.~Z. Ruzsa, and C.~Trujillo,
\emph{Upper and lower bounds for finite $B_h[g]$ sequences},
J.\ Number Theory \textbf{97} (2002), no.~1, 26--34.

\bibitem{ErdosTuran1941}
P.~Erd\H{o}s and P.~Tur\'an,
\emph{On a problem of Sidon in additive number theory, and on some related problems},
J.\ London Math.\ Soc.\ \textbf{16} (1941), 212--215.

\bibitem{Graham1996}
S.~W. Graham,
\emph{$B_h$ sequences},
in \emph{Analytic Number Theory, Vol.~1} (Allerton Park, IL, 1995), Progr.\ Math.\ \textbf{138}, Birkh\"auser, Boston, 1996, pp.~431--449.

\bibitem{Green2001}
B.~Green,
\emph{The number of squares and $B_h[g]$ sets},
Acta Arith.\ \textbf{100} (2001), no.~4, 365--390.

\bibitem{Jia1993}
X.-D. Jia,
\emph{On finite Sidon sequences},
J.\ Number Theory \textbf{44} (1993), no.~1, 84--92.

\bibitem{JohnstonTaitTimmons2022}
G.~Johnston, M.~Tait, and C.~Timmons,
\emph{Upper and lower bounds on the size of $B_k[g]$ sets},
Australas.\ J.\ Combin.\ \textbf{83} (2022), no.~1, 129--140.

\bibitem{Lindstrom1969}
B.~Lindstr\"om,
\emph{An inequality for $B_2$-sequences},
J.\ Combin.\ Theory \textbf{6} (1969), 211--212.

\bibitem{OBryant2004}
K.~O'Bryant,
\emph{A complete annotated bibliography of work related to Sidon sequences},
Electron.\ J.\ Combin.\ Dynamic Survey \textbf{DS11} (2004), 39~pp.

\bibitem{White2024}
E.~P. White,
\emph{An almost-tight $L^2$ autoconvolution inequality},
Canad.\ Math.\ Bull.\ \textbf{67} (2024), no.~1, 179--191.

\bibitem{Yu2007}
G.~Yu,
\emph{An upper bound for $B_2[g]$ sets},
J.\ Number Theory \textbf{122} (2007), no.~1, 211--220.

\end{thebibliography}

\end{document}
"""

out = repo / "paper" / "paper.tex"
out.write_text(tex, encoding="utf-8")
print(f"Wrote Revision R2 {out} ({len(tex)} chars)")
