import json, math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

REPO = Path(__file__).resolve().parent.parent
certs = json.loads((REPO / "data" / "certificates.json").read_text(encoding="utf-8"))

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
})

def expand_sym(w_half, vals_half):
    out = []
    for w, v in zip(w_half, vals_half):
        out.extend([v] * w)
    for w, v in zip(reversed(w_half), reversed(vals_half)):
        out.extend([v] * w)
    return np.array(out, dtype=float)

# FIGURE 1: Left = Dyadic near-extremal densities h_k(x) for k=2,3,4,5,6;
#           Right = Dual flatness profiles Phi_k(x) / min(Phi_k) on [0, 1] showing near-zero duality gap!
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2))
colors = {2: "#1f5a99", 3: "#d95f02", 4: "#1b9e77", 5: "#7570b3", 6: "#e7298a"}

for k in [2, 3, 4, 5, 6]:
    c = certs[f"k{k}"]
    M = c["M"]
    h = expand_sym(c["w_half_h"], c["h_blk_int"]) / c["H_scale"]
    g = expand_sym(c["w_half_g"], c["g_blk_int"]) / c["G_scale"]
    xs = (np.arange(M) + 0.5) / M
    ax1.plot(xs, h, color=colors[k], lw=1.6, label=rf"$k={k}$ ($M={M}$, {len(c['h_blk_int'])} blks)")

    # Compute exact spline node values of Phi_k(x) = (tilde(h)^{*(k-1)} * g)(x)
    # Using exact midpoint convolution on fine subgrid S=4 for smooth visual plot
    S = 4
    hf = np.repeat(h, S)
    gf = np.repeat(g, S)
    dx = 1.0 / (M * S)
    ht = hf[::-1].copy()
    for _ in range(k - 2):
        ht = np.convolve(ht, hf[::-1]) * dx
    phi = np.convolve(gf, ht) * dx
    mid = (len(phi) - 1) / 2.0
    m0 = int(round(mid - 0.5 * M * S))
    phi_01 = phi[m0 : m0 + M * S + 1]
    x_phi = np.linspace(0, 1, len(phi_01))
    # Normalize by exact min_phi so all sit right above 1.0!
    ax2.plot(x_phi, phi_01 / np.min(phi_01), color=colors[k], lw=1.5, label=rf"$k={k}$ ($I_{k}\geq {c['I_cert_num']/c['I_cert_den']:.4f}$)")

ax1.set_title(r"Dyadic Near-Extremal Densities $h_k \in \mathcal{P}([0,1])$")
ax1.set_xlabel(r"$x \in [0, 1]$")
ax1.set_ylabel(r"Density $h_k(x)$")
ax1.set_ylim(0, 6.2)
ax1.grid(True, alpha=0.25)
ax1.legend(loc="upper center", frameon=True)

ax2.axhline(1.0, color="black", ls="--", lw=1.0, alpha=0.7, label=r"Euler--Lagrange flat limit $= 1$")
ax2.set_title(r"Normalized Dual Profiles $\Phi_k(x) / \min_{[0,1]} \Phi_k$")
ax2.set_xlabel(r"$x \in [0, 1]$")
ax2.set_ylabel(r"$\Phi_k(x) / \min \Phi_k$")
ax2.set_ylim(0.992, 1.06)
ax2.grid(True, alpha=0.25)
ax2.legend(loc="upper right", frameon=True)

fig.tight_layout()
fig.savefig(REPO / "figures" / "fig1_extremizers_and_duality.pdf", bbox_inches="tight")
fig.savefig(REPO / "figures" / "fig1_extremizers_and_duality.png", dpi=300, bbox_inches="tight")
plt.close(fig)

# FIGURE 2: Left = Exact Asymptotic Law sqrt(k)*I_k -> 1/sqrt(pi) (Gaussian-Jensen LB, exact certified I_2..I_6, f_eps UB)
#           Right = Percentage reduction in B_{2k} constant c_{2k} below trivial k(k!)^2 and CLT sqrt(pi*k)(k!)^2
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2))

ks_asymp = np.arange(2, 65)
gj_lb = np.array([((k / (k - 1.0)) ** ((k - 1.0) / 2.0)) * math.exp(-0.5) / math.sqrt(math.pi) for k in ks_asymp])
# Upper bound via f_eps with eps = min(0.45, 0.8*k^(-0.4))
feps_ub = []
for k in ks_asymp:
    eps = min(0.45, 0.8 * (k ** (-0.4)))
    r = eps / (1.0 - eps)
    U = max(20.0, 6.0 / r)
    u = np.linspace(0, U, 12000)
    ru = r * u
    sinc = np.ones_like(u)
    sinc[1:] = np.sin(ru[1:]) / ru[1:]
    val = (2.0 / (math.pi * (1.0 - eps))) * float(np.trapezoid((np.cos(u)**(2*k)) * (sinc**(2*k)), u))
    feps_ub.append(math.sqrt(k) * val)
feps_ub = np.array(feps_ub)

ax1.axhline(1.0 / math.sqrt(math.pi), color="black", ls="--", lw=1.2, label=r"Exact limit $1/\sqrt{\pi} \approx 0.56419$")
ax1.plot(ks_asymp, gj_lb, color="#1f5a99", lw=1.8, label=r"3-line Gaussian--Jensen lower bound")
ax1.plot(ks_asymp, feps_ub, color="#d95f02", lw=1.6, ls="-.", label=r"Smoothed two-delta $f_\varepsilon$ upper bound")
# Plot our exact certified bounds for k=2..6!
ks_cert = [2, 3, 4, 5, 6]
cert_lbs = [math.sqrt(k) * (certs[f"k{k}"]["I_cert_num"] / certs[f"k{k}"]["I_cert_den"]) for k in ks_cert]
cert_ubs = [math.sqrt(k) * certs[f"k{k}"]["I_ub_float"] for k in ks_cert]
ax1.scatter(ks_cert, cert_lbs, color="#1b9e77", s=42, zorder=5, marker="^", label=r"Certified exact-$\mathbb{Q}$ lower bounds ($k=2..6$)")
ax1.scatter(ks_cert, cert_ubs, color="#7570b3", s=34, zorder=5, marker="v", label=r"Dyadic exact-$\mathbb{Q}$ upper bounds ($k=2..6$)")
ax1.set_xscale("log")
ax1.set_title(r"Sharp Asymptotic Law $\lim_{k\to\infty}\sqrt{k}\,I_k = 1/\sqrt{\pi}$")
ax1.set_xlabel(r"Convolution order $k$ (log scale)")
ax1.set_ylabel(r"$\sqrt{k}\, I_k$")
ax1.set_ylim(0.46, 0.95)
ax1.grid(True, alpha=0.25)
ax1.legend(loc="upper right", frameon=True, fontsize=8.0)

# Right panel: Ratio c_{2k} / (k (k!)^2) (trivial = 1.0) vs CLT sqrt(pi/k) vs our exact certified bounds!
ks_bar = np.array([2, 3, 4, 5, 6])
triv_ratio = np.ones_like(ks_bar, dtype=float)
clt_ratio = np.array([math.sqrt(math.pi / k) for k in ks_bar])
our_ratio = np.array([1.0 / (k * (certs[f"k{k}"]["I_cert_num"] / certs[f"k{k}"]["I_cert_den"])) for k in ks_bar])
ub_ratio = np.array([1.0 / (k * certs[f"k{k}"]["I_ub_float"]) for k in ks_bar])

w = 0.26
ax2.bar(ks_bar - w, clt_ratio, width=w, color="#d95f02", alpha=0.75, label=r"CLT scaling $\sqrt{\pi/k}$")
ax2.bar(ks_bar, our_ratio, width=w, color="#1f5a99", alpha=0.92, label=r"Certified $B_{2k}$ / $B_{2k-1}$ ratio (ours)")
ax2.bar(ks_bar + w, ub_ratio, width=w, color="#1b9e77", alpha=0.78, label=r"Continuum limit $1/(k I_k^{\mathrm{ub}})$")
ax2.axhline(1.0, color="black", ls=":", lw=1.1, label=r"Trivial Cauchy--Schwarz $= 1$")
for x_p, r_v in zip(ks_bar, our_ratio):
    ax2.text(x_p, r_v + 0.02, f"{100*(1-r_v):.1f}%", ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#1f5a99")
ax2.set_xticks(ks_bar)
ax2.set_xticklabels([rf"$k={k}$" + "\n" + rf"($B_{{{2*k-1}}}, B_{{{2*k}}}$)" for k in ks_bar])
ax2.set_ylabel(r"Normalized constant $c_{2k} / (k (k!)^2)$")
ax2.set_title(r"Reduction Below Trivial $k(k!)^2$ & CLT Bounds")
ax2.set_ylim(0, 1.38)
ax2.grid(True, axis="y", alpha=0.25)
ax2.legend(loc="upper right", frameon=True, fontsize=8.0)

fig.tight_layout()
fig.savefig(REPO / "figures" / "fig2_bh_records_and_asymptotics.pdf", bbox_inches="tight")
fig.savefig(REPO / "figures" / "fig2_bh_records_and_asymptotics.png", dpi=300, bbox_inches="tight")
plt.close(fig)
print("FIGURES_GENERATED_OK")
