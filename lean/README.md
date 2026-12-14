# Lean proofs for streaming entanglement distillation

This project checks rate, memory and reliability bounds under explicit operational hypotheses. It treats two delivery conventions. An output may be sealed and wait outside the processor for a later release flag. Alternatively, every unconfirmed system counts towards storage, and a confirmed release is irrevocable. In the latter convention a later event cannot remove the pair, reassign its partner or change its correction.

For a risk exponent $\beta>0$ the central distinction is as follows.

* With provisional output, the active-memory coefficient is $(1+\beta)/2$ under the hypotheses of [MemoryUpper](UniversalDistillation/MemoryUpper.lean), [TwoStateLower](UniversalDistillation/TwoStateLower.lean) and the packet rate construction.
* With irrevocable delivery, [ConfirmedRate](UniversalDistillation/ConfirmedRate.lean) raises the necessary coefficient to $1+\beta$ for the same family of two-state tests. For the low-spectral-spread class specified in [ConfirmedDivergence](UniversalDistillation/ConfirmedDivergence.lean), attaining unit rate with all-input protection requires memory growing strictly faster than $\log_2 N$.
* [UnifiedReceiver](UniversalDistillation/UnifiedReceiver.lean) gives one triggered policy with a sufficient coherent-storage allowance asymptotic to $g(N)\log_2 N$ for an arbitrarily slowly diverging positive integer multiplier $g$. The theorem uses the experiment laws and finite compiler interface below. Superlogarithmic necessity for unrestricted two-way operations does not follow from the spectral-spread converse.

## Where to start

All names are relative to `UniversalDistillation`. The source statements give the quantifier order and hypotheses.

| Result | Principal declaration | Source |
|---|---|---|
| Combined direct and learned controller | `Controller.unified` | [UnifiedReceiver](UniversalDistillation/UnifiedReceiver.lean) |
| Probability bound with a permanent trigger | `Controller.Switch.comparator` | [TriggeredBound](UniversalDistillation/TriggeredBound.lean) |
| Finite checks at 1024 and 4096 inputs | `Controller.pilot_capacity`, `Controller.identity_1024`, `Controller.four_frames` | [StartingLengths](UniversalDistillation/StartingLengths.lean) |
| Finite opportunity recursion | `Rounded.finite_delivery` | [FiniteOpportunities](UniversalDistillation/FiniteOpportunities.lean) |
| Hard-buffer list verification | `Buffered.packet_safety` | [BufferedCheck](UniversalDistillation/BufferedCheck.lean) |
| Incoming-wire versus two-wire converse | `Confirmed.universal_lower` | [ConfirmedRate](UniversalDistillation/ConfirmedRate.lean) |
| Fixed-time spectral converse | `Confirmed.superlog` | [ConfirmedDivergence](UniversalDistillation/ConfirmedDivergence.lean) |
| Stopped cuts on a perfect or stationary stream | `Stops.clean_stream`, `Stops.stationary_stream` | [StoppedApplications](UniversalDistillation/StoppedApplications.lean) |
| Hidden final component of a Pauli fault | `LastFault.last_invisible` | [LastInvisible](UniversalDistillation/LastInvisible.lean) |
| One or two restricted laboratories with filters | `LastFault.gate_no_go`, `LastFault.exponential_risk` | [FilteredGates](UniversalDistillation/FilteredGates.lean), [ExponentialNoise](UniversalDistillation/ExponentialNoise.lean) |
| Adaptive-channel and stationary-source rates | `Delivery.adaptive_protocol` | [AdaptivePorts](UniversalDistillation/AdaptivePorts.lean) |
| Ergodic components and essential infimum | `Delivery.Mixture.distribution`, `Delivery.Mixture.essential_infimum` | [Mixture](UniversalDistillation/Mixture.lean), [EssentialInfimum](UniversalDistillation/EssentialInfimum.lean) |
| The original provisional-output controller | `Packet.Compiler.streaming` | [ExplicitLibrary](UniversalDistillation/ExplicitLibrary.lean) |

## Reproduce the proofs

Use a fresh copy, Python 3.10 or later, Git and [Elan](https://github.com/leanprover/elan) with access to official Lean releases. Run the following in this directory.

```sh
python3 verify.py --cache
```

On Windows, `py -3` can replace `python3`. Later runs can omit `--cache`. The script uses only the Python standard library and the installed toolchain. It checks dependency commits and tracked files, builds the library, audits the allowed axioms of every public theorem and lemma, exports the selected dependencies and replays that export. If the platform lacks any replay executable, `--basic` performs the build and axiom audit only.

The [toolchain file](lean-toolchain) selects Lean 4.36.0. The [Lake manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and all transitive dependencies. Use `verify.py --packages FILE` for a Lake path-override file pointing to local checkouts of these same revisions. The reference run used these locked checkouts in a fresh build directory.

The ordinary build and axiom audit are also available directly.

```sh
lake build
lake env lean Audit.lean
```

To inspect statements, place the following in `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import UniversalDistillation
open UniversalDistillation

#check Controller.unified
#check Controller.Switch.comparator
#check Rounded.finite_delivery
#check Buffered.packet_safety
#check Confirmed.confirmed_tail
#check Confirmed.mean_excess
#check Confirmed.superlog
#check Stops.branch_comparison
#check Stops.clean_stream
#check Stops.stationary_stream
#check LastFault.example_160
#check LastFault.gate_no_go
#check LastFault.exponential_risk
#check Delivery.adaptive_protocol
#check Delivery.Mixture.essential_infimum
#print axioms Controller.unified
```

## The combined receiver

### One clock and two kinds of arm

For positive input lengths $N$, let $h=\max(1,\lceil\log_2 N\rceil)$ and let $1\le g(N)\le h$ with $g(N)\to\infty$. The following definitions appear in the `Controller` namespace unless otherwise indicated.

| Quantity | Definition | Lean name |
|---|---|---|
| Maximum group size $M_*$ | $4\lceil\sqrt h\rceil$ | `groupCap` |
| Packet length $L$ | $\max(56,M_*,hg)$ | `Growth.packet` |
| Frame length $B$ | $\min(N,\max(1024,hL))$ | `Growth.frame` |
| Frame count $m$ | $\lfloor N/B\rfloor$ | `Growth.schedule.m` |
| Menu and output cap $J=K$ | $2\max(1,\lfloor h^{1/4}\rfloor)$ | `arms` |
| Group charge $s$ | $\lceil\log_2 L\rceil$ | `depth` |
| Fast and general packet counts | $\lfloor(B-176)/L\rfloor_+$ and $\lfloor KB/L\rfloor$ | `Growth.fastCount`, `Growth.menuCount` |
| Register for count $T$ | $\max(2,\lceil\log_4(1+mTN^\beta)\rceil)$ | `bank` |
| Direct target $b_F$ | $T_F(L-2q_F)_+$ | `Growth.directGoal` |

The initial direct mode continues while each delivery reaches $b_F$. [Trigger](UniversalDistillation/Trigger.lean) proves that a never-missing direct path stays in this mode and that at most one short direct frame is charged. After the first miss, the menu is active permanently. Zero-based even slots are reserved for the fast receiver. Odd slot $2j+1$ holds general script $j$ once its width, output size and implementation cost fit the cap. [MixedMenu](UniversalDistillation/MixedMenu.lean) and [ComparisonLimit](UniversalDistillation/ComparisonLimit.lean) prove eventual admission and vanishing overhead.

The direct-mode analysis uses unused auxiliary arm draws with zero feedback. The weights are frozen. [TriggeredMoments](UniversalDistillation/TriggeredMoments.lean) proves concentration and the exact cancellation of sampling probabilities inside enabled history cells. An enabled deficit can be charged against the unconditional mean because the counterfactual deficit is nonnegative. The argument does not assume that activation is independent of the current input.

For a comparison expert of per-site cap $c\le1$ and unconditional site deficit at most $\delta$, [TriggeredBound](UniversalDistillation/TriggeredBound.lean) bounds the probability of falling below

$$
\frac{mB}{N}(1-\gamma)
\left[c-e-\frac{A}{m}
  \left(u\ln J+\frac{m}{u}+\sqrt{2m\ln m}\right)\right]
-\frac{B}{N}\left[m\left(1-\frac{b_F}{B}\right)+1\right]
$$

by $1/m+\delta/e$ for every $e>0$. Here $\gamma=1/\lceil m^{1/4}\rceil$, $u=\max(2,\lceil\sqrt m\rceil)$ and $A=KJ/\gamma$. Only the fixed comparison expert enters this deficit estimate.

### Group recovery and packet safety

[CleanCode](UniversalDistillation/CleanCode.lean) reserves one bit for the all-zero word. A nonzero word uses one leading bit and the original tile flags and literals. The first matching prefix maximizes the remaining candidate length. Even a mistaken earlier match leaves at least the length implied by the true word. The false-match probability for one group is at most $1/L$ by the Kraft bound and a fresh random symplectic prefix.

[Spill](UniversalDistillation/Spill.lean) counts packet boundaries on the stream of actual candidates. A group of at most $L$ candidates can spoil at most two packets. [CleanFrame](UniversalDistillation/CleanFrame.lean) proves the finite expected deficit, in pairs, for $n$ calls of a $k$-pair expert of mean infidelity $e$ in $G$ groups,

$$
 n(1+2ke)+G(s+3)+L+2q_G nk/L.
$$

[SlowCharge](UniversalDistillation/SlowCharge.lean) controls this cost for each fixed expert. In particular $q_Gk/L=O(k/g)$ vanishes even if $g$ grows more slowly than the menu cap. [ReceiverSafety](UniversalDistillation/ReceiverSafety.lean) weights conditional verification errors by the actual masses of the two receiver modes. Each mode has allowance $N^{-\beta}/m$, so the total risk is at most $N^{-\beta}$.

[UnifiedReceiver](UniversalDistillation/UnifiedReceiver.lean) proves the probability lower limit against the full fixed-length benchmark when this benchmark is at most one. It also proves the asymptotic size of the explicit storage allowance

$$
 L+q_0+8\lceil\sqrt h\rceil+K+13,
 \qquad q_0=\max(2,\lceil\log_4(1+N^{1+\beta})\rceil).
$$

This allowance includes the whole packet up to confirmation. The interpretation as a hardware bound requires the stated finite register layout. The schedule has a sentinel value at $N=0$.

### Integer weights and finite deployments

[RoundedWeights](UniversalDistillation/RoundedWeights.lean) and [IntegerPath](UniversalDistillation/IntegerPath.lean) analyze the upward rounding of $Pp_j(1+\lambda x_j)$ with $P=(mJ)^3$. They prove positivity, total integer mass at most $2P+J$, a regret surcharge $mJ/(P\lambda)$ and the vanishing per-frame cost at the specified scale. [Opportunities](UniversalDistillation/Opportunities.lean) and [FiniteOpportunities](UniversalDistillation/FiniteOpportunities.lean) prove the half-menu opportunity floor and an absorbing hitting-probability recursion. The lower-reward coupling is supplied conditionally before the target is reached. The end-to-end statement `Controller.unified` uses the exact update. The rounded estimates and recursion are separate results.

At $N=1024$, $\beta=2$, the standard multiplier $g=\lceil\sqrt h\rceil$ gives $L=56$, $M_*=16$, two slots, and register sizes 12 and 13. A clean direct frame has a target of 480. Running the identity expert separately on clean input proposes 576 pairs and budgets 300 after verification. These are distinct operating paths. The clock gives four frames at $N=4096$.

The hard-buffer receiver uses a separate confirmed-list test. [BufferedCheck](UniversalDistillation/BufferedCheck.lean) combines exact counting of nonzero residual words with the sequential pivot bound. For $M=q+k$ and an admissible closing set of cardinality $W\le2^r$ the risk is at most

$$
 \frac{W(4^k-1)}{(4^M-1)2^r}\le4^{-q}.
$$

The exact subtraction of one permits sixteen packets with $q=12$ at the $1024^{-2}$ risk level.

## Lower bounds for confirmed releases

### One incoming wire

[FirstFailure](UniversalDistillation/FirstFailure.lean) uses nested masses of success through each release. A full leaf is used to sum the events, while each cut hypothesis is imposed after summing out later records. [ConfirmedTail](UniversalDistillation/ConfirmedTail.lean) proves, for segment length at most $\ell$, posterior lower bound $\zeta$, and a bound $W$ on the sum of the incoming widths,

$$
 (r-W)_+[\Pr(Y\ge r)-2H]\le
 \ell\frac{2-\zeta}{\zeta}H .
$$

The bound also has a version with recorded path-dependent incoming charges. [ConfirmedRate](UniversalDistillation/ConfirmedRate.lean) applies the two-state bridge comparison. Under the one-wire rank, posterior and fixed-source delivery hypotheses, a common reserve must eventually exceed $t\log_2 N$ for every $t<1+\beta$. A positive delivery probability floor at a fixed threshold rate suffices in this argument.

[ConfirmedMoment](UniversalDistillation/ConfirmedMoment.lean) separately uses the comparison on the through-current success effect. The whole exponential cost is retained,

$$
 \sum_h \nu(h)\sum_i \zeta_{i,h}
       (2^{(Y_{i,h}-w_{i,h})_+}-1)\le H,
$$

where $\nu$ is the final all-pass submeasure. The file includes a Jensen bound for a common lower value of $\zeta$ and an exponential excess tail.

### Spectral costs and stopped records

[LogCharge](UniversalDistillation/LogCharge.lean) charges the success-weighted negative binary log of each conditional pass probability at a total price at most $H/\ln 2$. [MemoryLedger](UniversalDistillation/MemoryLedger.lean) and [LedgerTelescope](UniversalDistillation/LedgerTelescope.lean) price the residual memory through a telescoping potential. [FlatTradeoff](UniversalDistillation/FlatTradeoff.lean) proves the fixed-time estimate for coherent reserve bounded by $C\log_2 N$ and segment length $\lfloor\alpha\log_2 N\rfloor$,

$$
 R\le \frac{\alpha^2+\beta C}{\alpha(\alpha+\beta)} .
$$

It assumes the local replacement and dimension inequalities of `Confirmed.Ledger` and sublinear total mean defect. [ConfirmedDivergence](UniversalDistillation/ConfirmedDivergence.lean) optimizes over $\alpha$, giving $C\ge\beta R^2/[4(1-R)]$ when the same memory bound works at all such test scales.

[SchmidtAlignment](UniversalDistillation/SchmidtAlignment.lean) computes the aligned-target overlap from complex branch amplitudes and proves the Cauchy bound for arbitrary finite Schmidt ranks. The local comparison uses the ranks before the virtual Bell projection. [OutputCuts](UniversalDistillation/OutputCuts.lean) and [StoppedPrice](UniversalDistillation/StoppedPrice.lean) telescope over the random number of completed intervals and prove the exact Jensen charge. The final incomplete interval has no deficit constraint.

[StoppedApplications](UniversalDistillation/StoppedApplications.lean) and [StoppedRate](UniversalDistillation/StoppedRate.lean) admit a positive success probability on an infinite subsequence. For cut-size allowance $K_N/\log_2 N\to C$, and mean spectral defect $o(\log N)$ per completed interval, the perfect-input result with $N+1$ suffix alternatives is $R\le C/(C+\beta)$. A single stationary comparison with bad-run factor $\eta 2^{-\kappa\ell}$ gives $R\le(1+\kappa)C/(C+1+\beta)$. The physical interpretation uses $K_N=w_N+1$ when cuts can be placed after each release. The local inequalities and disjoint allocation of the first failures at stopped records are explicit hypotheses.

## Unheralded terminal errors

[GateNoise](UniversalDistillation/GateNoise.lean) starts with fault probability $f$ per local two-qubit gate, uniform over the 15 nonidentity Pauli errors. Even after revealing the register component, the maximum coincidence probability on the two data legs is $P=(1-r)^2+r^2/3$ with $r=f/(5-4f)$. [LastInvisible](UniversalDistillation/LastInvisible.lean) derives $H\ge G_{\ge k}(P^{-k}-1)$ under conditional independence of the unrevealed errors. It gives the exact rational implication $f<1.5052\times10^{-8}$ at $N=1024$, $k=160$, $G_{\ge k}\ge0.99$ and $H\le1024^{-2}$.

[DiagonalFilter](UniversalDistillation/DiagonalFilter.lean) proves positivity of the comparison quadratic form for arbitrary squared singular values and the $5/3$ bypass charge from the single-wire inequalities. [FilteredGates](UniversalDistillation/FilteredGates.lean) proves the one- and two-laboratory branch summations. [ExponentialNoise](UniversalDistillation/ExponentialNoise.lean) checks the paired Cauchy bound on flattened amplitudes, the local constants and the final Jensen estimate from the specified per-leaf bound.

## Shared foundations and the provisional-output protocol

### A library chosen before the model

[Menu](UniversalDistillation/Menu.lean) defines `Delivery.Task.fixed` by requiring arbitrarily small error at all sufficiently large lengths. The capacity and probability lower limit use extended-real suprema. For a fixed input size, output size and rational error cutoff, the successful experiments give an open cover of the set on which that cutoff is attainable. A countable subcover for each triple gives a single list. Each comparison code is fixed before the input length grows.

[SeparablePorts](UniversalDistillation/SeparablePorts.lean) derives the countability condition from separable finite-window spaces and contractive error readouts. [AdaptivePorts](UniversalDistillation/AdaptivePorts.lean) handles changes in both the interaction and the signal. It uses the answers on countably many dense probes at each port. A contractive call is continuous along a moving input if it is continuous at every fixed probe. Induction over the wires of an adaptive strategy proves fixed-code continuity. This argument needs no covering-number estimate.

For an explicitly enumerable family, [ExplicitLibrary](UniversalDistillation/ExplicitLibrary.lean) uses natural-number pairing to enumerate the sizes, tolerances and script indices. The compiler hypothesis permits approximation of one fixed experiment on one fixed input to any desired accuracy. The implementation cost of each finite script may be arbitrarily large.

### Learning from released pairs

[CausalTree](UniversalDistillation/CausalTree.lean) starts with the response probabilities of each arm at each history node. [TreeExecution](UniversalDistillation/TreeExecution.lean) constructs the weights, the leaf law and the laws of the earlier records. [InstrumentRate](UniversalDistillation/InstrumentRate.lean) shows that two trees with the same previous choices and deliveries induce the same next policy, even if their hidden registers and leaf spaces differ.

[Delivery](UniversalDistillation/Delivery.lean) and [DeliveryBound](UniversalDistillation/DeliveryBound.lean) use nonnegative, importance-weighted actual deliveries. For a learning frame of $B$ sites, let $c_j$ be the maximum number of pairs per site and $\delta$ a bound on the unconditional mean loss from that cap in each frame. For every $d>0$, the probability of falling below

$$
\frac{mB}{N}(1-\xi)
\left[c_j-d-\frac A m
  \left(u\ln J+\frac m u+\sqrt{2m\ln m}\right)\right]
$$

is at most $1/m+\delta/d$. Here $m$ counts frames, $J$ counts arms, $\xi$ is the exploration fraction, $A=J^2/\xi$ and $u$ controls the step size. The code calls $\xi$ `Design.γ`. [Online](UniversalDistillation/Online.lean) proves pathwise regret for the unrounded update $1+x/(Au)$. [Hoeffding](UniversalDistillation/Hoeffding.lean) and [Azuma](UniversalDistillation/Azuma.lean) prove the finite-history bounds, including cells of zero mass. The conditional arm probability cancels before the marginal is taken. Only a nonnegative deficit is charged by Markov's inequality.

[StationaryWindows](UniversalDistillation/StationaryWindows.lean) gives two ways to supply the equal-window identity. For disjoint ports, the earlier effects sum to the identity. For autonomous memory, summing each step over its branches acts by a single map on the preceding memory marginal for every joint input. Invariance of the initial memory and induction give the required marginal. [QuantumInterfaces](UniversalDistillation/QuantumInterfaces.lean) also proves preservation of the untouched marginal under arbitrary finite Kraus matrices and Pauli dephasing with a spectator reference.

### Two earlier schedules

**Provisional-output packet schedule.** [PacketSchedule](UniversalDistillation/PacketSchedule.lean), [PacketCost](UniversalDistillation/PacketCost.lean), [PacketRate](UniversalDistillation/PacketRate.lean) and [StreamingRate](UniversalDistillation/StreamingRate.lean) give the following correspondence. The maxima and minima below handle short inputs.

| Earlier symbol | Lean expression | Rule |
|---|---|---|
| $z$ | `Packet.level N` | $\max(1,\lceil\log_2 N\rceil)$ |
| Learning frame $B$ | `Packet.length N` | $\min(\max(1,N),z^3)$ |
| Verification packet $L$ | `Packet.size N` | $z^2$ |
| $m$ | `Packet.schedule.m N` | $\max(1,\lfloor N/B\rfloor)$ |
| $J=K$ | `Packet.slots N` | $\max(1,\lfloor z^{1/4}\rfloor)$ |
| $\xi,u$ | `Delivery.explore m`, `Delivery.scale m` | $1/\lceil m^{1/4}\rceil,\ \max(2,\lceil\sqrt m\rceil)$ |
| Group length $g(k)$ | `Packet.groupSize N k` | $\lfloor\sqrt z/k\rfloor$ tiles, with a possible short last group |
| Group charge $h$ | `Packet.penalty N` | $\lceil 3\log_2 B\rceil$ |
| Verifier register $q$ | `Packet.register β N` | $\max(2,\lceil\log_4(1+N^{1+\beta}K/L)\rceil)$ |

The ratio inside the last logarithm is real-valued. A conservative register $q_0=\max(2,\lceil\log_4(1+N^{1+\beta})\rceil)$ suffices for the same packet layout. The proof charges the larger register for the yield estimate. The exponent $\beta>0$ specifies the target error $N^{-\beta}$.

[PrefixCheck](UniversalDistillation/PrefixCheck.lean) proves the false-match bound $2^{-h}$ under a single shared random permutation for all candidate depths. [PacketFrame](UniversalDistillation/PacketFrame.lean) charges the entire learning frame if any group has a false match. Its probability is at most $B^{-2}$, so the resulting expected loss per site is at most $K/B^2$. No independence across groups is needed. A complete, correct frame pays the label descriptions, verifier registers and incomplete final packet. Each candidate's test depth depends on its description and the input length. The probability lower limit follows from the comparison bound and finite truncation.

**Whole-frame schedule.** [Frames](UniversalDistillation/Frames.lean) and [Portfolio](UniversalDistillation/Portfolio.lean) also cover $m\to\infty$, $B\to\infty$, $\ln N/B\to0$ with $m=\lfloor N/B\rfloor$. This version uses list correction inside each frame and reserves $\lceil\log_2(mN^2)\rceil$ additional verification pairs. Its risk is at most $N^{-2}$. The option `Delivery.squareRoot 1024` starts with $B=\min(N,\max(1024,\lfloor\sqrt N\rfloor))$ for positive $N$. [FramePrice](UniversalDistillation/FramePrice.lean) proves that the sole experimental arm in slot zero has selection probability one up to length 1024. The packet schedule uses its own arm count. [Commissioning](UniversalDistillation/Commissioning.lean) allows any finite prefix of either specialized safe experiments or aborts before the packet controller. This preserves both the pointwise risk budget and the probability lower limit.

## Coherent memory and verification

### Streaming upper bound

[Rolling](UniversalDistillation/Rolling.lean) verifies a two-CNOT update with fresh memory permutations. [CommutingPair](UniversalDistillation/CommutingPair.lean) and [TwoFans](UniversalDistillation/TwoFans.lean) prove the alternative that needs a single final permutation. For a uniform ordered pair of distinct commuting nonzero Pauli labels $P,Q$, each of $P,Q,P+Q$ is uniform on the nonzero labels. The update vanishes exactly when the prior memory equals $uP+vQ$ for the incoming binary data label $(u,v)$. The last nonzero datum controls a zero target. The terminal permutation controls a nonzero target. For every fixed contaminated word and fixed comparison suffix the match probability is at most $1/(4^q-1)$.

[MemoryUpper](UniversalDistillation/MemoryUpper.lean) and [PacketMemory](UniversalDistillation/PacketMemory.lean) translate this into an error bound for complete packets. The workspace allowance

$$
q_0+2\lceil\sqrt z\rceil+K+1
$$

counts a verifier register, two group buffers, a live finite code and one arriving qubit. Its ratio to $\log_2 N$ tends to $(1+\beta)/2$. The pointwise accounting lemma `Packet.Occupancy.bound` specifies the register caps that a physical implementation must satisfy.

[Pivot](UniversalDistillation/Pivot.lean) and [PivotGates](UniversalDistillation/PivotGates.lean) give a separate check using a pivot measured along $X$ or $Y$. They include the block-matrix pullback of the product observable and the bound $2^{-s}$ on passing $s$ successive checks while still bad. The bound survives comparison flips of probability at most $1/2$ sampled independently of the fresh axis. For a fixed independent flip rate $f$, even a perfect word survives the comparisons with probability $(1-f)^s$ when a positive output remains. [SymmetricSeed](UniversalDistillation/SymmetricSeed.lean) proves the uniformity of a random binary symmetric matrix applied to any fixed nonzero vector.

### Converse

[AliceCut](UniversalDistillation/AliceCut.lean) computes the local phase average on a $b$-qubit Alice register with arbitrary spectator. Its positive diagonal blocks exhibit the classical-quantum replacement and $2^b\sigma-\rho$ is positive semidefinite. [FramePrice](UniversalDistillation/FramePrice.lean) derives the weighted Jensen bound for separate frames. Unit rate at risk $N^{-2}$ requires $B/\ln N\to\infty$ under the stated branch comparison.

The stronger memory converse uses the following sequence.

1. [MarkovBridge](UniversalDistillation/MarkovBridge.lean) derives the posterior all-bad probability from two-state bridge weights and an arbitrary nonnegative likelihood of the observable record. The bound holds at zero-mass records in unnormalized form.
2. [HiddenMarks](UniversalDistillation/HiddenMarks.lean) counts distinct single flips. [MarkedTail](UniversalDistillation/MarkedTail.lean) also proves the exact finite factor $1-(1-\zeta)^t$ without conditional independence.
3. [MemoryCut](UniversalDistillation/MemoryCut.lean) proves the Bell-overlap inequality for finite Schmidt decompositions. The supplied cut budgets are $2q$ bits on a marked segment and $b+2q$ on every segment. In particular a report beyond the latter size forces at least half the branch probability into error.
4. [MemoryScale](UniversalDistillation/MemoryScale.lean), [MemoryLower](UniversalDistillation/MemoryLower.lean) and [TwoStateLower](UniversalDistillation/TwoStateLower.lean) select fixed source parameters and derive the limiting coefficient. The theorem `Memory.two_state_lower` assumes that rates strictly below the phase entropy benchmark are delivered in probability on each test family, along with the finite hidden-state and Schmidt-cut data. It proves that for every $t<(1+\beta)/2$, eventually $q_N\ge t\log_2 N$. At $\beta=2$ this coefficient is $3/2$.

## Ergodic components and mixtures

[GroupedShift](UniversalDistillation/GroupedShift.lean) applies Mathlib's von Neumann mean ergodic theorem to the $n$th power of a shift. Summing the $n$ starting offsets removes its extra invariant vectors. The proof uses centering only against the invariant space of the one-step shift. [GroupedVariance](UniversalDistillation/GroupedVariance.lean) obtains the finite $C^2/(na)$ diagonal correction from the two-point moments of the translated observable. [Assembly](UniversalDistillation/Assembly.lean) charges the Kraft list, the bad-tile count and a fresh hash. [CappedConverse](UniversalDistillation/CappedConverse.lean) converts subsequential excess of a capped mean into fixed-rate codes at every sufficiently large total length.

[ErgodicRate](UniversalDistillation/ErgodicRate.lean) and [ErgodicTest](UniversalDistillation/ErgodicTest.lean) yield convergence in probability at finite capacity and escape past every finite threshold at infinite capacity. [Mixture](UniversalDistillation/Mixture.lean) proves component-rate measurability from rational tests and convergence of bounded continuous observables by dominated convergence. [EssentialInfimum](UniversalDistillation/EssentialInfimum.lean) proves the essential-infimum formula for an arbitrary supplied probability decomposition, including nonatomic measures.

## Other finite certificates

[OperatorWinner](UniversalDistillation/OperatorWinner.lean) proves the prior-weighted selector inequality for complex positive semidefinite effects with separate candidate POVMs. [Finite](UniversalDistillation/Finite.lean) yields the finite-menu risk bound. [Counterexample](UniversalDistillation/Counterexample.lean) evaluates the unweighted four-draw example as $78081/65536$. The original delayed-role estimator is also covered by [Trial](UniversalDistillation/Trial.lean) and [OnlineFinite](UniversalDistillation/OnlineFinite.lean).

[Walsh](UniversalDistillation/Walsh.lean), [Kraus](UniversalDistillation/Kraus.lean), and [Instrument](UniversalDistillation/Instrument.lean) give the finite product-Kraus phase converse from complex amplitudes. [PhaseProfile](UniversalDistillation/PhaseProfile.lean) connects it to a single shared-shuffle decoder for all thresholds. The proposal $a_y(x)=(1-2^{-y})g_y(x)$ retains at least $(1-\varepsilon)(1-2^{-r})$ of the original correctly matched tail for every word $x$ and threshold $r\ge1$. [Minimax](UniversalDistillation/Minimax.lean) proves the fractional Neyman–Pearson and disjoint-class packing inequalities. [Merge](UniversalDistillation/Merge.lean) controls the cost of merging cumulative length tables.

## Physical scope

The formal results keep the following inputs visible.

* **Protocol classes.** The quantum model supplies the codebook, the finite compiler's approximation property, fresh private randomness and the ability to truncate or pad deliveries. The adaptive-port results take the finite wiring and contractive port descriptions as inputs. The actual response rows can depend on the state. The policy is a function of the prior observable record.
* **Confirmed delivery.** The combined theorem assumes finite response trees, the direct-mode trigger and the available activated-history comparison charges. The physical grouping, seed independence, correct release of uncontaminated packets, feasible register layout and association of error flags with terminal tests are part of those hypotheses. Circuit synthesis, gate counts and fault distributions of complete implementations require separate arguments.
* **Cuts.** The physical reduction to refined pre-test Schmidt decompositions, domination of the appropriate positive effects, causality of the chosen release boundaries and hidden-source trajectory weights belong to the model. The flat-spectrum conclusions require the stated spectral hypotheses. The distinction between current and future records matters even for a pure input.
* **Ergodicity.** The disjoint-output second moments and a centered Hilbert-space shift representation are inputs, as are the existence of the ergodic decomposition and its finite-length affine laws. The distributional limit is formalized in the whole-frame interface. The combined controller has a separate lower-limit result for all positive risk exponents.
* **Hardware.** The terminal-gate converse starts with specified branch or Kraus comparisons. It supplies bounds under those assumptions. It gives no independent derivation of the full hardware noise model. The numerical pilot distributions and the specific laboratory yield tables have their own validation.

## Replay record

[Audit.lean](Audit.lean) names every public theorem and lemma selected for replay. [verification.json](verification.json) records the compiler and dependency revisions, hashes of the sources, the theorem names grouped by axiom set, and success signals for all five replay commands. Text hashes use UTF-8 with LF line endings. Proof exports are regenerated locally and their serialization may vary across builds.

The full command invokes `leanchecker`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche --verified` and `con-ron --verified`. Some of these are variants of the same checker family. The tools count generated declarations differently. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Local logs, the proof export and a fresh report are written under `.lake/replay/`. The basic mode writes `basic.json` there.
