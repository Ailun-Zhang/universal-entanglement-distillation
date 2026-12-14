# Reproducing the results

[Overview](README.md) · [Preprint, v1](https://doi.org/10.5281/zenodo.25188344) · [Column definitions](data/README.md)

Commands run from the repository root unless stated otherwise. In an activated Python 3.12 environment use `python` as shown. Without activation, replace it with `.venv/bin/python` on macOS or Linux or `.venv\Scripts\python.exe` on Windows.

## Integrity and precision

Run `python -I make_manifest.py --check` before starting and again after a read-only run. [MANIFEST.sha256](MANIFEST.sha256) lists every distributed file except itself. The check ignores Git metadata, virtual environments, build products and local output directories. Preserve the original line endings, including the control files whose own digests are checked independently.

For the core CSV files, the runner compares the header, row order and fields as strings except for two plots. The largest permitted absolute deviations are `2e-8` for power.csv and `2e-9` for selection.csv. Integer decisions and probability certificates use exact arithmetic or directed rounding as described in each calculation. A simulated history has no role in certifying a probability.

The default checks and the switches for simulations and controls use temporary output paths. Run `--refresh` or `--figures` in a separate copy. The former deliberately rewrites tables. The latter regenerates figures, whose PDF metadata may differ across installations. Running `python -I make_manifest.py` without `--check` creates a new manifest for a modified distribution.

## Three small checks

The following scripts have no third-party dependencies.

| Command | What to look for |
|---|---|
| `python -B ablation/group/script_arm.py` | Joint probability above 0.99558 for 18 pairs with the rounded rule. Upper bound below 0.98955 for 73 pairs with the three specified mechanisms. |
| `python -B ablation/thresholds.py` | The shorter argument in Sec. S6 gives upper bounds below 0.979 and 0.990 for reporting 19 and 73 pairs, respectively, with the indicated schedules. |
| `python -B ablation/bit_interval.py` | Over 12% to 13.6% bit flips, joint probability above 0.9928 for 72 pairs with pilot selection and below 0.748 for preassigned schedules meeting the delay constraint. |

## Core tables

Use Python 3.12 in an isolated environment. The tables were produced with Python 3.12.13 and NumPy 2.5.1. Run these commands in the repository root without Python's optimization switch.

~~~sh
python -m pip install -r requirements.txt
python -B reproduce.py
~~~

The default run checks the finite examples, regenerates twenty-one core tables in a temporary directory and compares them with [data](data/README.md). It also checks the confirmed-receiver and encoded-delivery certificates, two reliability extensions and the digests of the independent controls. It makes no network requests. Use `--refresh` only to overwrite the twenty-one core tables.

| Optional command | What it does |
|---|---|
| `python -m pip install -r requirements-circuits.txt` | Adds Stim 1.16.0 for a separate stabilizer simulation. |
| `python -B reproduce.py --stim --figures` | Checks eight 2048-qubit profiles, the switching receiver, the four frames of Fig. 2(c), 72 fixed-width histories and fault examples. Rebuilds six vector PDFs and two companion diagrams using pdfLaTeX and TikZ. |
| `python -B reproduce.py --paired --workers 4` | Repeats the 48 matched synthetic trials. Add `--stim` to check a complete 32-frame pilot run against a stabilizer simulation. |
| `python -B reproduce.py --pilots` | Regenerates the four sets of 396 lag contests and an independent backward recursion. Otherwise the supplied pilot tables are used. |
| `python -B reproduce.py --columns` | Replays two full Pauli-column histories of the 529-qubit code, including faults on individual physical gates and destructive readout. |
| `python -B reproduce.py --controls` | Recalculates the ordered and shuffled detection probabilities with directed rounding at five settings. |
| `python -B reproduce.py --herald DATA` | Uses two local source archives for the independent [experimental timing control](controls/HeraldAlignment/README.md). Replace DATA with their directory. |
| `python -B reproduce.py --faults --workers 4` | Repeats 49,152 synthetic fault trials. This takes longer than the main tests. |

The optional switches may be combined. The [Lean project](lean/README.md) is independent of the Python runs. From its directory, `python -B verify.py --cache` restores the pinned dependencies and runs the audit and five replays. See the Lean README for prerequisites and the physical assumptions represented as hypotheses. Standalone Wolfram Language checks are in [checks](checks/).

## Paper and data map

| Question | Files |
|---|---|
| How do I score a timing experiment or inspect a circuit? | [Experimental protocol](EXPERIMENT.md), [Bell scan](code/bell_scan.py), [circuit runner](code/test_circuits.py) |
| Which operation gives the feedback in Fig. 2? | [Controller](code/online.py), [receiver](code/receiver.py), [simulated frames](data/trajectories.csv) |
| Which circuit supplies the pairs? | [Filter and grouped code](ablation/README.md), [separation bounds](data/separation.csv), [matched records](data/paired_runs.csv) |
| Why can a finite code work at short horizons? | [Switch and group proof](Switching.md), [group decoder](code/grouping.py), [menu bounds](data/menu.csv) |
| What if the receiver cannot release any qubit before confirmation? | [Bounded storage](confirmed/README.md), [interval bounds](confirmed/Interval.md) |
| How does the physical output interface change the guarantee? | [Soft Golay recovery](encoded/README.md), [single read and physical histories](encoded/Extensions/README.md) |
| Can I measure each local bit only once? | [Destructive readout](code/single.py), [pilot](data/single_pilot.csv), [certificates](data/single.csv) |
| What does a larger buffer buy? | [Parity search](code/delivery.py), [bit checks](code/bit_code.py), [finite probabilities](code/certificates.py) |
| What survives a shuffle? | [Finite order test](code/erasure.py), [matched control](controls/MatchedControl/README.md) |
| What do 784, 799 and nine count? | [Length bounds](code/delay.py), [minimax bounds](code/minimax.py), [Fig. S1 data](data/README.md) |
| How does the risk requirement affect the optimum? | [Replacement risk](code/contamination.py), [two additional analytic results](extras/reliability/README.md) |
| Why can selection after testing be costly? | [Stored-block diagrams and the sharp selection example](extras/selection/README.md) |
| What has been formalized? | [Theorem map](lean/README.md), [audit report](lean/verification.json) |

The receiver uses the same clock at every length. An initial measurement and the released counts determine the choice of code. The finite experiments assume a specified source and apparatus when predicting yield. The false-release bound holds on arbitrary inputs to that interface. No uniform convergence length is asserted. The implemented menu includes every script required by the listed horizons. The unrestricted circuit enumeration is a mathematical construction. The [Lean project](lean/README.md) lists its operational hypotheses. It includes 626 public results and the recorded independent checks.

The only laboratory data analyzed here are the independent records described in [HeraldAlignment](controls/HeraldAlignment/README.md). They probe synchronization of recorded heralds. All delayed-source, circuit and matched-shuffle examples are theoretical calculations or simulations.

## Change the source or the receiver

For a simulated stream, choose a source and a policy independently. The source controls the labels supplied to the device. The receiver can see the pilot and measurement reports. Run these examples after installing the core requirements.

~~~sh
python -B code/receiver.py --n 32768 --source bit --x-rate 0.135 --controller pilot
python -B code/receiver.py --n 32768 --source delay --lag 8 --controller filter
python -B code/ablation.py
~~~

The first two commands print JSON histories. With the example seeds, the first returns 198 pairs and the second 4,800. These are individual realizations. The third command prints probability bounds and tests the transition back to weighted choices on a longer clock. The source and controller options are documented in [receiver.py](code/receiver.py). The controller examples cover the finite menu at the tabulated lengths.

For your own time-ordered measurement record, follow the exact column and trial conventions in [EXPERIMENT.md](EXPERIMENT.md). The standalone `python -B code/bell_scan.py` command generates a synthetic record in memory and prints the lag scan. Use the instrument assumptions in Sec. S5 when interpreting the scores.

## Reference checks

* [Finite groups](ablation/group/README.md) gives the exact one-frame distribution with overlapping packet boundaries. [Weight updates](ablation/weights/comparison.md) quantifies the change from fair choices.
* [Independent timing records](controls/HeraldAlignment/README.md) describes the only optional external data download. Keep both ZIPs under `external_data/` for `python -B reproduce.py --herald external_data`.
* [Wolfram checks](checks/) include [activation and fixed schedules](checks/arms.wl), [thresholds](checks/thresholds.wl), [the interval](checks/bit_interval.wl) and [the delay calculation](checks/pilot.wl). Each of these four files is a standalone Wolfram Language expression.
* The [formalization](lean/README.md) separates mathematical results from operational hypotheses. A full replay uses Lean 4.36.0 and the pinned dependencies. The finite two-source comparison is checked by the probability scripts above. It is outside the Lean claims.
* The preprint source is in the [Zenodo deposit](https://doi.org/10.5281/zenodo.25188344). Its single reference list serves both the Letter and the supplement. Extract the source archive separately and run `pdflatex -no-shell-escape -halt-on-error main.tex` until references settle.
