(* Independent exact check of the two-fan memory update at q=2.
   All one- and two-qubit label vectors are binary, X bits before Z bits.
   The data wire precedes the two memory wires. Paulis are Hermitian.
   The second site acts by the complex conjugate. Local conjugation
   therefore gives the Bell-label action up to global phase.
   The run checks every ordered pair of distinct nonzero commuting labels. *)
Module[{bits, ds, pairList, sp, one, mem, control, had, tests, check, tally, pairStats},
  bits = Tuples[{0, 1}, 4];
  ds = Tuples[{0, 1}, 2];
  sp[x_, y_] := Mod[Take[x, 2].Take[y, -2] + Take[x, -2].Take[y, 2], 2];
  one[{0, 0}] = IdentityMatrix[2];
  one[{1, 0}] = {{0, 1}, {1, 0}};
  one[{0, 1}] = {{1, 0}, {0, -1}};
  one[{1, 1}] = {{0, -I}, {I, 0}};
  mem[v_] := mem[v] = KroneckerProduct[one[v[[{1, 3}]]], one[v[[{2, 4}]]]];
  control[v_] := control[v] =
    KroneckerProduct[{{1, 0}, {0, 0}}, IdentityMatrix[4]] +
    KroneckerProduct[{{0, 0}, {0, 1}}, mem[v]];
  had = KroneckerProduct[{{1, 1}, {1, -1}}, IdentityMatrix[4]]/Sqrt[2];
  pairList = Select[Tuples[Rest[bits], 2], (Unequal @@ #) && (sp @@ #) == 0 &];
  pairStats = Map[Union[Values[Counts[#]]] &,
    {pairList[[All, 1]], pairList[[All, 2]], Mod[Total /@ pairList, 2]}];
  check[{p_, q_}] := Module[{u, adj},
    u = Expand[had.control[q].had.control[p]];
    adj = ConjugateTranspose[u];
    Table[
      With[{out = Mod[d + {sp[q, w], sp[p, w]}, 2],
        last = Mod[w + d[[1]] p + (d[[2]] + sp[p, w]) q, 2]},
        With[{actual = u.KroneckerProduct[one[d], mem[w]].adj,
          predicted = KroneckerProduct[one[out], mem[last]]},
          Abs[Tr[ConjugateTranspose[actual].predicted]] == 8]],
      {d, ds}, {w, bits}]];
  tests = Flatten[check /@ pairList];
  tally = Counts[tests];
  <|"orderedPairs" -> Length[pairList], "uniformMarginalCounts" -> pairStats,
    "tests" -> Length[tests], "passed" -> Lookup[tally, True, 0],
    "failedOrUndecided" -> Length[tests] - Lookup[tally, True, 0]|>
]
