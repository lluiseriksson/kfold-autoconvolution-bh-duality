# Zero-Gap Self-Dual Variational Theory of k-Fold L^2 Autoconvolutions & Finite B_h Sequences

Exact rational certificates, AST-audited zero-float verification, and standalone `Init`-only Lean 4.36.0 pure-kernel proofs accompanying:

> **Lluís Eriksson**, *Zero-Gap Self-Dual Variational Theory of $k$-Fold $L^2$ Autoconvolutions, Exact $\sqrt{k}\,I_k \to 1/\sqrt{\pi}$ Asymptotics, and Pure-Kernel Lean 4 Certified Upper Bounds for Finite $B_h$ Sequences* (December 2026).

## Main Certified Results

| $k$ | Certified $I_k \ge$ (exact) | Exact Bracket $[I_k^{\mathrm{lb}}, I_k^{\mathrm{ub}}]$ | Gap | $B_{2k-1}$ bound $c_{2k-1} \le$ | $B_{2k}$ bound $c_{2k} \le$ |
|---:|---|---|---:|---:|---:|
| 2 | `5717/10000` (`> 4/7`) | `[0.5717057, 0.5752938]` | 0.62% | $c_3 \le 3.49834$ | $c_4 \le 6.99668$ |
| 3 | `21033/50000` | `[0.4206613, 0.4296120]` | 2.08% | $c_5 \le 28.52661$ | $c_6 \le 85.57981$ |
| 4 | `214/625` | `[0.3424053, 0.3545977]` | 3.44% | $c_7 \le 420.56075$ | $c_8 \le 1682.24300$ |
| 5 | `14693/50000` | `[0.2938658, 0.3075142]` | 4.44% | $c_9 \le 9800.58532$ | $c_{10} \le 49002.92657$ |
| 6 | `13127/50000` | `[0.2625450, 0.2740724]` | 4.21% | $c_{11} \le 329092.70969$ | $c_{12} \le 1974556.25810$ |

## Reproducing All Verifications

### 1. AST-Audited Zero-Float Python Verifier (`0` floats, `0` `/` nodes, `668` integer assertions)
```bash
python scripts/verify_autoconvolution.py
pytest -v
```

### 2. Pure-Kernel Lean 4.36.0 Verification (Standalone `Init`-only, `0 sorryAx`, `0 ofReduceBool`)
```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```

All 5 exact certificates (`cert_k2_valid` through `cert_k6_valid`) are reduced directly inside the Lean 4.36.0 kernel via provably sound Kronecker base-$2^{128}$ polynomial packing (`packNat_convSpec`, `unpackNat_packNat`) with zero `native_decide` / `Lean.ofReduceBool`.

## License
MIT License — see `LICENSE`.
