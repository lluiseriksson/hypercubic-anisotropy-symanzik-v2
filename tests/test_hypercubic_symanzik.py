"""Pytest suite for ARR-2026-2A2CRNRPDC9WCRDQ v2 (AST-audited zero-float)."""

from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

from verify_zero_float import (
    audit_zero_float_ast,
    run_all_verifications,
    verify_pillar1_bd_invariants,
    verify_pillar2_lattice_dispersion,
    verify_pillar3_symanzik_stencils,
    verify_pillar4_obstructions,
    verify_pillar5_gaussian_ward_and_cayley,
)


def test_zero_float_ast_guard() -> None:
    res = audit_zero_float_ast([
        ROOT / "src" / "verify_zero_float.py",
        ROOT / "tests" / "test_hypercubic_symanzik.py",
    ])
    assert res["status"] == "PASS"
    assert res["violations"] == 0


def test_pillar1_bd_invariant_theory() -> None:
    res = verify_pillar1_bd_invariants()
    assert res["status"] == "PASS"
    assert res["dimensions"]["d=4"]["group_order"] == 384
    assert res["dimensions"]["d=4"]["deg4_invariant_dim"] == 2
    assert res["dimensions"]["d=4"]["i4_ratio_min_diag"] == "1/4"
    assert res["dimensions"]["d=4"]["h4_ratio_axis"] == "1/2"
    assert res["dimensions"]["d=4"]["h4_ratio_diag"] == "-1/4"


def test_pillar2_lattice_dispersion_anisotropy() -> None:
    res = verify_pillar2_lattice_dispersion()
    assert res["status"] == "PASS"
    assert res["o_a2_phase_velocity_spreads"] == {"d=2": "1/24", "d=3": "1/18", "d=4": "1/16"}


def test_pillar3_symanzik_isotropic_stencils() -> None:
    res = verify_pillar3_symanzik_stencils()
    assert res["status"] == "PASS"
    assert res["dimensions"]["d=4"]["mehrstellen_w1"] == "0"
    assert res["dimensions"]["d=4"]["nonneg_t_interval"] == "[0, 0]"
    assert res["dimensions"]["d=5"]["nonneg_t_interval"] == "empty"
    assert res["d4_o4_splitting"] == "1/720"


def test_pillar4_obstructions_and_rigidity() -> None:
    res = verify_pillar4_obstructions()
    assert res["status"] == "PASS"
    assert res["integer_orthogonal_group_orders"] == {"d=2": 8, "d=3": 48}
    assert res["pythagorean_345_breaks_Z2"] is True


def test_pillar5_gaussian_ward_and_cayley_so2() -> None:
    res = verify_pillar5_gaussian_ward_and_cayley()
    assert res["status"] == "PASS"
    assert res["cayley_t_half_i4"] == "337/625"
    assert res["cayley_t_half_defect"] == "-288/625"


def test_full_summary_generation() -> None:
    summary = run_all_verifications(write_summary=True)
    assert (ROOT / "data" / "verification_summary.json").exists()
    assert summary["record_id"] == "ARR-2026-2A2CRNRPDC9WCRDQ"
