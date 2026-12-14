# The Quantum Memory Cost of Universal Entanglement Distillation

**Alan Zhang** · McMaster University and Perimeter Institute for Theoretical Physics · [ORCID](https://orcid.org/0009-0000-1187-0755)

[Preprint and supplement](https://doi.org/10.5281/zenodo.25188344) · [Reproduce the results](REPRODUCING.md) · [Table guide](data/README.md) · [Lean theorem map](lean/README.md)

How much quantum memory does a receiver need to distill entanglement from an unknown stationary stream? The answer depends on when a pair has to be confirmed. If it can leave the processor and wait for a classical flag, the leading active memory per side is

$$
\left(\frac{1+\beta}{2}+o(1)\right)\log_2 N
$$

qubits for $N$ input pairs and a joint error bound of $N^{-\beta}$ on every input. If every qubit counts until acceptance, the necessary leading coefficient rises to at least $1+\beta$.

![The phase filter uses two references. A register checks a packet. The number of released pairs guides the next choice.](figures/protocol.png)

*Figure 2. A receiver reuses its register while earlier pairs wait for confirmation. The last panel follows four simulated frames. The pending pairs still need physical storage.*

## Two finite examples

With room for **32 qubits per side**, including the arriving qubit, a receiver can deliver **134 confirmed pairs from 1,024 inputs** at 99% joint success. This guarantee covers unknown delays from 1 to 12, reversal probability 0.02 and independent heralds at rate 0.0001 per local entangling gate. The same rate of silent two-qubit depolarizing faults rules out even one bare pair at 99% under the stated gate model. See [Table I](confirmed/README.md) and the [encoded alternative](encoded/README.md).

A separate streaming receiver uses its pilot record to choose a delay filter or a grouped code. At 32,768 inputs, with ideal gates and nine reads of each projected bit at 1% error per read, it gives the following guarantees.

| Source | Pairs guaranteed at 99% joint success |
|---|---:|
| Phase reversals at delay eight, probability 2% | 4,680 |
| Independent bit flips on one side, probability 13.5% | 72 |

No schedule fixed before calibration attains both targets with the same start and the same two circuits. The [comparison](ablation/README.md) separates the contributions of grouping, calibration and weight updates. Joint success requires the target count and a successful test of the entire delivery.

## Quick start

From the repository root, these checks use only Python 3.12 and its standard library.

~~~sh
python -I make_manifest.py --check
python -B ablation/group/script_arm.py
python -B ablation/thresholds.py
python -B ablation/bit_interval.py
~~~

The first command reports zero changed, missing or extra files. The remaining commands check the 18- and 72-pair thresholds and the interval from 12% to 13.6% bit flips. The interval calculation gives a lower bound above 0.9928 for the pilot rule and an upper bound below 0.748 for preassigned schedules meeting the delay target.

For the full set of core tables, use a fresh virtual environment. The commands below are for macOS and Linux.

~~~sh
python -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B reproduce.py
.venv/bin/python -I make_manifest.py --check
~~~

In Windows PowerShell use the following commands.

~~~powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
.\.venv\Scripts\python.exe -B reproduce.py
.\.venv\Scripts\python.exe -I make_manifest.py --check
~~~

The default run writes temporary files and ends with `Checks passed.` See [REPRODUCING.md](REPRODUCING.md) for Stim, Lean, Wolfram Language, figure generation and the longer checks.

## Find a result

| Paper | Starting point |
|---|---|
| Figs. 1–2 and Sec. S1 | [Switching rule](Switching.md), [receiver](code/receiver.py), [recorded frames](data/trajectories.csv) |
| Memory bounds and Secs. S2–S4 | [Formal statements and hypotheses](lean/README.md) |
| Figs. 3–4 and Sec. S5 | [Measurement protocol](EXPERIMENT.md), [Bell scan](code/bell_scan.py), [shuffling](controls/MatchedControl/README.md) |
| Table I and Sec. S6 | [Confirmed delivery](confirmed/README.md), [circuit choices](ablation/README.md), [paired examples](data/paired_runs.csv) |
| Fig. S1 and Secs. S7–S8 | [Finite lengths](data/lengths.csv), [cost of learning](data/minimax.csv) |
| Silent faults and Sec. S9 | [Gate model](code/gate_faults.py), [logical pairs](encoded/README.md) |

The [data guide](data/README.md) distinguishes analytic bounds from simulated histories. The only laboratory records analyzed here enter a separate [timing control](controls/HeraldAlignment/README.md). The delivery examples use specified noise models. The Lean project states the operational assumptions and the scope of its 626 checked results.

## License and citation

Please cite Alan Zhang, *The Quantum Memory Cost of Universal Entanglement Distillation*, preprint, version 1 (2026), [doi:10.5281/zenodo.25188344](https://doi.org/10.5281/zenodo.25188344). This repository accompanies that preprint as software version **1.0.0**. [CITATION.cff](CITATION.cff) contains the citation metadata.

The [MIT License](LICENSE) covers the original code, formal proofs and numerical results. External inputs and dependencies retain their own terms. The archived preprint and manuscript source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
