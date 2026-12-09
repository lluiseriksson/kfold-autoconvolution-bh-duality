import copy
import json
from pathlib import Path
import pytest
import sys

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "scripts"))
import verify_autoconvolution as va


def test_ast_zero_float():
    rep = va.audit_own_ast(REPO / "scripts" / "verify_autoconvolution.py")
    assert rep == {"float_literals": 0, "float_calls": 0, "ast_div_nodes": 0}


def test_all_five_certificates_pass():
    certs = json.loads((REPO / "data" / "certificates.json").read_text(encoding="utf-8"))
    for key in ["k2", "k3", "k4", "k5", "k6"]:
        res = va.verify_single_certificate(certs[key])
        assert res["passed"] is True
    # Confirm k=2 strictly beats Green's 4/7
    c2 = certs["k2"]
    assert c2["I_cert_num"] * 7 > 4 * c2["I_cert_den"]


def test_adversarial_inflated_target_rejected():
    certs = json.loads((REPO / "data" / "certificates.json").read_text(encoding="utf-8"))
    bad = copy.deepcopy(certs["k3"])
    bad["I_cert_num"] = bad["I_cert_num"] + 500
    with pytest.raises(AssertionError):
        va.verify_single_certificate(bad)


def test_adversarial_non_unit_integral_h_rejected():
    certs = json.loads((REPO / "data" / "certificates.json").read_text(encoding="utf-8"))
    bad = copy.deepcopy(certs["k2"])
    bad["h_blk_int"][0] += 1
    with pytest.raises(AssertionError):
        va.verify_single_certificate(bad)


def test_adversarial_corrupted_g_rejected():
    certs = json.loads((REPO / "data" / "certificates.json").read_text(encoding="utf-8"))
    bad = copy.deepcopy(certs["k4"])
    bad["g_blk_int"] = [-x for x in bad["g_blk_int"]]
    with pytest.raises(AssertionError):
        va.verify_single_certificate(bad)


def test_cardinal_bspline_gram_identities():
    # Degree 1 (piecewise linear): Gram = [[1/3, 1/6], [1/6, 1/3]]
    g1, d1 = va.bernstein_gram_int(1)
    assert d1 == 6 and g1 == [[2, 1], [1, 2]]
    # Degree 2 (piecewise quadratic): Gram[0][0] = 1/5, Gram[1][1] = 4/(5*6) = 2/15
    g2, d2 = va.bernstein_gram_int(2)
    assert g2[0][0] * 5 == d2
    assert g2[1][1] * 15 == 2 * d2
