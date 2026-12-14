# A timing control for the Rosenfeld Bell records

This directory contains a retrospective calculation from two archived event-ready Bell tests. It measures the effect of associating a **recorded herald** with the wrong accepted event. The two outcomes, the measurement settings, the original pairing and the order of all target events are unchanged. No synthetic events, generated phase noise, or resampled signs enter the calculation.

**Scope.** A Bell-state measurement at a central station provided the herald. It was already present in the experiment. This calculation does not demonstrate recovery of entanglement from separable emissions, a memory effect at any selected lag, or the performance of a new reference-pair or distillation protocol.

## Sources to cite together

1. W. Rosenfeld, D. Burchardt, R. Garthoff, K. Redeker, N. Ortegel, M. Rau, and H. Weinfurter, [Event-Ready Bell Test Using Entangled Atoms Simultaneously Closing Detection and Locality Loopholes](https://doi.org/10.1103/PhysRevLett.119.010402), Phys. Rev. Lett. **119**, 010402 (2017). The [preprint with supplement](https://arxiv.org/abs/1611.04604v2), pp. 2–4, 22–23 and 26–27, specifies the settings, trial selection and the counts in Tables S8–S11.
2. The same authors, [Experimental data and archived website material for the event-ready Bell test](https://doi.org/10.5281/zenodo.22936124), Zenodo, version 1 (2026). The experiments took place in 2016. The archival deposit was published on 24 September 2026.

Use [sources.bib](sources.bib) for both records. Raw archives are not included here.

## Reproduce

From this directory, run the following command with Python 3.10 or later. The analysis uses only the Python standard library. The optional download retrieves two public ZIP files, totaling less than one megabyte, and validates their recorded hashes before saving them.

```sh
python -B herald_alignment.py --download --data data --output reproduced
```

For an offline run, put the two original ZIP archives from Zenodo in a folder named `data` and omit the download flag.

```sh
python -B herald_alignment.py --data data --output reproduced
```

The archive names are `Bell_2016-04-15.zip` and `Bell_2016-06-14.zip`. The script reads ZIP members without extracting them. It verifies the repository MD5, the SHA-256 of the source copies, and the ZIP CRC. No third-party data software or external service is needed after retrieval. Compare the resulting CSV and JSON files with [results](results/). An optional [plot script](plot_alignment.py) requires Matplotlib. It reads only the derived CSV and is independent of the calculation.

## Data handling

The authors' accepted pair table is authoritative for chronology. The script uses the original row indices into both laboratory logs to check the settings, outcomes, exclusion flags, Bell tag and time. Valid pair rows are strictly chronological. All referenced rows have exclusion flag “no,” and the largest discrepancy of the laboratory computer timestamps is 79 ms, within the archive's 100 ms pairing tolerance. No new time-matching window or outcome exclusion is introduced.

The two uses of the data have different sample sizes.

- **Published counts.** Take the first 5,000 accepted events per Bell-state label in each run. The program reproduces all 64 published outcome counts, including 3,876 and 3,899 wins for the April signs and 3,788 and 3,838 for June. These yield the published totals of 7,775 and 7,626 out of 10,000. The authors’ game wins and the CHSH estimates that normalize four correlations separately are different statistics.
- **Timing control.** Use all 10,201 and 10,202 valid archived pair rows. Reserve the first 14 events as possible earlier labels. The same 10,187 and 10,188 subsequent targets are used for all offsets 0 through 14. Offset 1 means the previous accepted event, not the previous emission attempt, a specific delay in seconds, or a periodic wrap. Each run is analyzed separately. Median one-event gaps are 20.492 and 46.2645 seconds. Some gaps include breaks in operation.

Let \(s_t=+1\) for the recorded \(\Psi^+\) and \(-1\) for \(\Psi^-\). Let \(a,b\in\{0,1\}\) denote the two recorded settings and \(x,y\in\{0,1\}\) the two result bits. Define \(P_t=(-1)^{x_t+y_t}\). For integer offset \(h\), use
\[
 C_t(h)=
 \begin{cases}
  -P_t,&a_t=0,\\
  s_{t-h}(2b_t-1)P_t,&a_t=1.
 \end{cases}
\]
The win indicator is \((1+C_t)/2\). The table reports \(S_h=4\overline{C_t(h)}\), equivalently \(8\,\mathrm{wins}/n-4\). The transverse projection is \(\sqrt2\,\overline{C_t(h)}\) on the \(a=1\) subset. The longitudinal control uses \(a=0\). These conventions follow the two \(\pm45^\circ\) settings on Bob's side and \(0^\circ,90^\circ\) settings on Alice's side in the spin basis of the paper. The transverse statistic estimates the corresponding Pauli product via randomized settings. The archive does not contain a simultaneous direct \(X,X\) measurement on every trial.

| Run | Targets | Synchronized \(S_0\) | Previous label \(S_1\) | Highest \(S_h\), \(1\le h\le14\) | Transverse, \(h=0\) | Transverse, \(h=1\) |
|---|---:|---:|---:|---:|---:|---:|
| April | 10,187 | 2.219692 | 1.160302 | 1.167370 | 0.769466 | 0.018374 |
| June | 10,188 | 2.099725 | 1.083628 | 1.118963 | 0.739574 | 0.012087 |

The longitudinal component is invariant by construction. The low displaced scores are an alignment control. They are not a new Bell-locality hypothesis test, and the analysis was devised after the experimental runs.

## Derived files

- [summary.json](results/summary.json) records checksums, time coverage, publication checks and principal values.
- [published_counts.csv](results/published_counts.csv) reconstructs Tables S8 and S10. Archive bit 1 is the first spin outcome in the printed tables.
- [alignment.csv](results/alignment.csv) contains every offset in the fixed-target timing control. Every score can be computed from the included integer totals.
- [subset_sensitivity.csv](results/subset_sensitivity.csv) repeats the calculation on the publication subset. Its accepted-event spacing can differ after the first label reaches its quota.
- [temporal_products.csv](results/temporal_products.csv) is a separate descriptive check using correctly synchronized tags throughout. Among all pairs of valid events separated by \(h\) accepted-event steps with \(a=1\) at both ends, the reported product is \(2\overline{C_t(0)C_{t-h}(0)}\). The factor two reverses two \(1/\sqrt2\) projection factors under ideal independent setting choices. Time gaps need not be equal.

For the last table, the reference mean is analytical. Keep the recorded transcript of both settings and the herald fixed. A stratum \(g\) is one combination of these three labels within one run. Write \(m_g\) for the sample mean of \(C_t(0)\) in that stratum and \(n_g\) for its size. Two observations exchangeably placed at distinct positions have mean product \(m_gm_{g'}\) when the strata differ, and \(m_g^2-(1-m_g^2)/(n_g-1)\) when both belong to \(g\). Average these quantities over the eligible edges and multiply by two. This analytical reference assumes conditional exchangeability. At separation eight, the April product is 0.59548 versus a reference of 0.59041. The June product is 0.54904 versus 0.54612. A large uncentered product alone would therefore provide little evidence of a delayed correlation.

The data establish sensitivity of a known, physically recorded Bell-state label to its event alignment. They do not identify a stochastic phase process or show that an unknown emission lag can be learned. The source experiment, the reanalysis and any separate proposed test should be attributed distinctly.

## Conditional standard deviations in the figure

The optional plot uses the full accepted-event analysis, with the following two distinct operations.

- Panel (a) displaces the herald association and holds the target rows fixed.
- Panel (b) keeps all heralds synchronized and evaluates the product residual at each positive lag. It divides the difference in the last CSV by its reference standard deviation, which accounts for shared endpoints of the eligible edges.

For \(k\) distinct sites in one stratum the expected product of their signs is
\[
 m_g(k)=\frac{\sum_{\ell=0}^k(-1)^\ell
 \binom{n^-_g}{\ell}\binom{n^+_g}{k-\ell}}
 {\binom{n^+_g+n^-_g}{k}}.
\]
Moment factors multiply across strata. In the second moment of a sum of signed edge products, an ordered pair of edges uses four sites unless the edges coincide or form a two-edge path. The repeated edge contributes one. In the latter case the squared middle sign is one, leaving the product of the endpoints. The script groups these cases by strata and uses rational arithmetic before the final square root. No Monte Carlo null is needed. The one-standard-deviation band supplies a descriptive scale. It has no simultaneous coverage guarantee.

To create the figure from the checked-in tables, run `python -B plot_alignment.py` from this directory after installing Matplotlib. The printed version is [alignment_note.pdf](alignment_note.pdf). To rebuild it, use a standard LaTeX installation and run `pdflatex -no-shell-escape -halt-on-error alignment_note.tex` twice from here. The figure is included already so the note can be built without running the plotting step. The short empirical note may also be read independently of any proposed phase-scan protocol.
