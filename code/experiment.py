"""Numerical and circuit checks accompanying Figures 2-4 and the Supplement."""

from fractions import Fraction as F

from bell_scan import LAGS, exact_power, smooth_power
from certificates import delivery_table, rounded
from contamination import risk_rows
from erasure import shuffled_data, test_bounds
from rolling import guarantee
from streaming import stream_table


def bell_rows():
    for n, v in ((1024, F(1)), (2048, F(1)), (4096, F(19, 20))):
        for h in LAGS:
            m, k, prob, power = exact_power(n, h, v)
            assert len(LAGS) * prob <= F(1, 100)
            if n == 4096:
                assert power >= F(993, 1000)
            if n == 2048:
                assert power >= F(99, 100)
            yield n, str(v), h, m, k, rounded(prob, True, 12), rounded(power, False, 12)


def power_rows():
    for j in range(81):
        v = 0.80 + j / 400
        yield f"{v:.4f}", *(f"{smooth_power(n, 8, v):.9f}" for n in (1024, 2048, 4096))


def order_rows():
    v, w = test_bounds()
    assert F(44272255, 10**8) < v < F(44272256, 10**8)
    assert F(91593704, 10**8) < w < F(91593705, 10**8)
    yield "uniform", rounded(v, True, 14)
    yield "no_error_cap", rounded(w, True, 14)


def packet_rows():
    for fault, k in ((F(), 5), (F(1, 100000), 5), (F(1, 10000), 3)):
        result = guarantee(k=k, flagged=fault)
        assert result["success"] >= F(99, 100)
        assert result["active"] == 20 and result["pending"] == 32
        yield (
            str(fault),
            result["attempts"],
            result["active"],
            result["pending"],
            result["pairs"],
            result["mean_bound"],
            rounded(result["pilot"], True),
            rounded(result["charge"], True, 13),
            rounded(result["noise"], True),
            rounded(result["tail"]),
            rounded(result["success"]),
        )


def emit_experiment(write):
    write(
        "erasure.csv", "weight retained_order_count_law independent_count_law", shuffled_data()
    )
    write("erase_upper.csv", "test upper", order_rows())
    write(
        "chsh.csv",
        "N visibility true_lag comparisons threshold null_tail_upper power_lower",
        bell_rows(),
    )
    write("power.csv", "visibility N1024 N2048 N4096", power_rows())
    header = (
        "profile d data target pilot parity helpers_short helpers_phase bit_tail vote G_lower"
    )
    write("delivery.csv", header, delivery_table())
    write(
        "small_buffer.csv",
        "d pilot_upper storage batches checks target G_lower worst_gates",
        stream_table(),
    )
    write(
        "packets.csv",
        "flagged trials active pending target mean_gates_upper pilot_upper risk_upper readout_upper clean_tail_lower G_lower",
        packet_rows(),
    )
    write(
        "contamination.csv",
        "decoder lambda checks achieved upper G_lower H_nominal_upper H_all_upper H_mixed_upper epsilon",
        risk_rows(),
    )
