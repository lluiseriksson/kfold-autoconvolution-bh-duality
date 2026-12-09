"""AST-audited zero-float exact-integer verifier for k-fold L^2 autoconvolution certificates."""
import ast
import hashlib
import json
import math
from pathlib import Path


def audit_own_ast(script_path):
    tree = ast.parse(Path(script_path).read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    div_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            if isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        if isinstance(node, ast.Div):
            div_nodes += 1
    assert float_literals == 0, f"Forbidden float literals: {float_literals}"
    assert float_calls == 0, f"Forbidden float() calls: {float_calls}"
    assert div_nodes == 0, f"Forbidden / Div nodes: {div_nodes}"
    return {
        "float_literals": float_literals,
        "float_calls": float_calls,
        "ast_div_nodes": div_nodes,
    }


def rat_add(a, b):
    return (a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def rat_sub(a, b):
    return (a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def rat_reduce(a):
    g = math.gcd(abs(a[0]), abs(a[1]))
    num = a[0] // g
    den = a[1] // g
    if den < 0:
        num = -num
        den = -den
    return (num, den)


def lcm_list(vals):
    res = 1
    for v in vals:
        res = math.lcm(res, v)
    return res


def cardinal_bspline_bernstein_int(d):
    cells = [[(1, 1)]]
    for deg in range(1, d + 1):
        f_cells = []
        cum = (0, 1)
        for m in range(deg + 1):
            if m < len(cells):
                c_prev = cells[m]
                b = [cum]
                s = (0, 1)
                for j in range(deg):
                    s = rat_reduce(rat_add(s, c_prev[j]))
                    b.append(rat_reduce(rat_add(cum, (s[0], s[1] * deg))))
                cum = b[-1]
                f_cells.append(b)
            else:
                f_cells.append([cum] * (deg + 1))
        new_cells = [f_cells[0]]
        for m in range(1, deg + 1):
            row = [rat_reduce(rat_sub(f_cells[m][r], f_cells[m - 1][r])) for r in range(deg + 1)]
            new_cells.append(row)
        cells = new_cells
    b_den = lcm_list([c[1] for row in cells for c in row])
    b_int = [[c[0] * (b_den // c[1]) for c in row] for row in cells]
    for r in range(d + 1):
        assert sum(b_int[m][r] for m in range(d + 1)) == b_den
    return b_int, b_den


def bernstein_gram_int(d):
    g_rat = []
    for r in range(d + 1):
        row = []
        for s in range(d + 1):
            num = math.comb(d, r) * math.comb(d, s)
            den = (2 * d + 1) * math.comb(2 * d, r + s)
            row.append(rat_reduce((num, den)))
        g_rat.append(row)
    g_den = lcm_list([c[1] for row in g_rat for c in row])
    g_int = [[c[0] * (g_den // c[1]) for c in row] for row in g_rat]
    return g_int, g_den


def conv_int(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        if av:
            for j, bv in enumerate(b):
                res[i + j] += av * bv
    return res


def subdivide_int(c):
    d = len(c) - 1
    tri = [list(c)]
    for _ in range(d):
        prev = tri[-1]
        tri.append([prev[i] + prev[i + 1] for i in range(len(prev) - 1)])
    left = [tri[i][0] << (d - i) for i in range(d + 1)]
    right = [tri[d - i][i] << i for i in range(d + 1)]
    return left, right


def expand_sym_blocks(widths_half, vals_half):
    out = []
    for w, v in zip(widths_half, vals_half):
        out.extend([v] * w)
    for w, v in zip(reversed(widths_half), reversed(vals_half)):
        out.extend([v] * w)
    return out


def verify_single_certificate(cert):
    k = cert["k"]
    m_grid = cert["M"]
    subdiv = cert["subdiv"]
    h_scale = cert["H_scale"]
    g_scale = cert["G_scale"]
    w_half_h = cert["w_half_h"]
    w_half_g = cert["w_half_g"]
    h_blk = cert["h_blk_int"]
    g_blk = cert["g_blk_int"]
    i_cert_num = cert["I_cert_num"]
    i_cert_den = cert["I_cert_den"]

    assert k >= 2
    assert m_grid > 0 and m_grid % 2 == 0
    assert sum(w_half_h) * 2 == m_grid
    assert sum(w_half_g) * 2 == k * m_grid
    assert len(w_half_h) == len(h_blk)
    assert len(w_half_g) == len(g_blk)
    assert all(v > 0 for v in h_blk)

    h_int = expand_sym_blocks(w_half_h, h_blk)
    g_int = expand_sym_blocks(w_half_g, g_blk)
    assert len(h_int) == m_grid
    assert len(g_int) == k * m_grid
    assert sum(h_int) == m_grid * h_scale

    d = k - 1
    b_int, b_den = cardinal_bspline_bernstein_int(d)
    g_gram, g_gram_den = bernstein_gram_int(d)

    # 1. Exact continuous ||h^{*k}||_2^2 = quad_sum / norm_hk_den
    ak = list(h_int)
    for _ in range(k - 1):
        ak = conv_int(ak, h_int)
    l_ak = len(ak)
    quad_sum = 0
    assertions = 4 + len(h_blk)
    for j in range(k * m_grid):
        c_j = [0] * k
        for m in range(k):
            idx = j - m
            if 0 <= idx < l_ak and ak[idx] != 0:
                val = ak[idx]
                bm = b_int[m]
                for r in range(k):
                    c_j[r] += val * bm[r]
        for r in range(k):
            cr = c_j[r]
            if cr:
                gr = g_gram[r]
                for s in range(k):
                    quad_sum += cr * c_j[s] * gr[s]
    norm_hk_den = (m_grid ** (2 * d + 1)) * (h_scale ** (2 * k)) * (b_den ** 2) * g_gram_den
    assert quad_sum > 0
    assertions += 1

    # 2. Exact ||g||_2^2 = g_sq_sum / norm_g_den
    g_sq_sum = sum(x * x for x in g_int)
    norm_g_den = m_grid * (g_scale ** 2)
    assert g_sq_sum > 0
    assertions += 1

    # 3. Exact Phi = tilde(h)^{*(k-1)} * g on [0, 1] in integer Bernstein basis
    h_rev = list(reversed(h_int))
    ht = list(h_rev)
    for _ in range(k - 2):
        ht = conv_int(ht, h_rev)
    d_conv = conv_int(ht, g_int)
    l_d = len(d_conv)
    shift = d * m_grid
    phi_den_base = (m_grid ** d) * (h_scale ** d) * g_scale * b_den

    cells = []
    for j in range(m_grid):
        c_j = [0] * k
        for m in range(k):
            idx = shift + j - m
            if 0 <= idx < l_d and d_conv[idx] != 0:
                val = d_conv[idx]
                bm = b_int[m]
                for r in range(k):
                    c_j[r] += val * bm[r]
        cells.append(c_j)

    ep_min = min(min(c[0], c[-1]) for c in cells)
    max_depth_used = 0
    min_phi_num = None
    min_phi_den = None
    stack = [(c, 0) for c in cells]
    leaves_checked = 0
    while stack:
        c, depth = stack.pop()
        lo = min(c)
        scale_shift = d * depth
        if depth >= subdiv or lo >= (ep_min << scale_shift):
            leaves_checked += 1
            if depth > max_depth_used:
                max_depth_used = depth
            cand_num = lo
            cand_den = phi_den_base << scale_shift
            assert cand_num > 0, f"Non-positive Bernstein lower bound at k={k}"
            assertions += 1
            if min_phi_num is None or cand_num * min_phi_den < min_phi_num * cand_den:
                min_phi_num = cand_num
                min_phi_den = cand_den
        else:
            left, right = subdivide_int(c)
            stack.append((left, depth + 1))
            stack.append((right, depth + 1))

    # 4. Exact cross-multiplied Master Theorem check:
    #   I_lb = min_phi^{2k} / (norm_g_sq^k * norm_hk_sq^(k-1))  >=  I_cert_num / I_cert_den
    lhs_num = (min_phi_num ** (2 * k)) * (norm_g_den ** k) * (norm_hk_den ** d)
    lhs_den = (min_phi_den ** (2 * k)) * (g_sq_sum ** k) * (quad_sum ** d)
    assert lhs_num * i_cert_den >= i_cert_num * lhs_den, (
        f"Certificate failed Master Theorem bound for k={k}!"
    )
    assertions += 1

    # Also verify upper bound I_ub = quad_sum / norm_hk_den >= I_cert_num / I_cert_den
    assert quad_sum * i_cert_den >= i_cert_num * norm_hk_den
    assertions += 1

    # Compute exact scaled decimal strings (integer floor to 7 decimals, zero float!)
    i_lb_1e7 = (lhs_num * 10000000) // lhs_den
    i_ub_1e7 = (quad_sum * 10000000) // norm_hk_den
    fk = math.factorial(k)
    fk1 = math.factorial(k - 1)
    # Upper bound on c_{2k} = (k!)^2 / I_cert (ceiling to 5 decimals)
    c2k_1e5 = ((fk * fk * i_cert_den * 100000) + i_cert_num - 1) // i_cert_num
    codd_1e5 = ((fk * fk1 * i_cert_den * 100000) + i_cert_num - 1) // i_cert_num

    return {
        "k": k,
        "M": m_grid,
        "h_blocks": len(h_blk),
        "g_blocks": len(g_blk),
        "leaves_checked": leaves_checked,
        "max_subdiv_depth": max_depth_used,
        "exact_assertions": assertions,
        "I_cert_exact": f"{i_cert_num}/{i_cert_den}",
        "I_lb_floor_1e7": f"0.{i_lb_1e7:07d}",
        "I_ub_floor_1e7": f"0.{i_ub_1e7:07d}",
        "c_2k_ceil_1e5": f"{c2k_1e5 // 100000}.{c2k_1e5 % 100000:05d}",
        "c_odd_ceil_1e5": f"{codd_1e5 // 100000}.{codd_1e5 % 100000:05d}",
        "passed": True,
    }


def main():
    script_path = Path(__file__).resolve()
    ast_report = audit_own_ast(script_path)
    repo_root = script_path.parent.parent
    cert_path = Path(str(repo_root), "data", "certificates.json")
    cert_bytes = cert_path.read_bytes()
    certs = json.loads(cert_bytes.decode("utf-8"))

    results = {}
    total_assertions = 0
    for key in ["k2", "k3", "k4", "k5", "k6"]:
        res = verify_single_certificate(certs[key])
        results[key] = res
        total_assertions += res["exact_assertions"]
        print(
            f"[PASS] {key} (M={res['M']}, {res['h_blocks']}h+{res['g_blocks']}g, "
            f"{res['leaves_checked']} leaves) | I_k >= {res['I_cert_exact']} "
            f"(exact [{res['I_lb_floor_1e7']}, {res['I_ub_floor_1e7']}]) | "
            f"c_{2*res['k']} <= {res['c_2k_ceil_1e5']} | c_{2*res['k']-1} <= {res['c_odd_ceil_1e5']}"
        )

    report = {
        "ast_audit": ast_report,
        "certificates_sha256": hashlib.sha256(cert_bytes).hexdigest(),
        "total_exact_assertions": total_assertions,
        "all_passed": True,
        "results": results,
    }
    report_path = Path(str(repo_root), "data", "verification_report.json")
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ALL_PASSED | AST={ast_report} | total_assertions={total_assertions}")


if __name__ == "__main__":
    main()
