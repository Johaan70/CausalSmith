# Completeness of `idAlgorithm`, with PearlDoCalculus vendored

Causalean proves that its executable ID checker is sound (`idAlgorithm_sound`): a `true`
answer identifies the interventional query. This PR proves the converse. It builds on the
completeness of the ID algorithm in PearlDoCalculus (`Hedge.idCheck_iff`), vendored
unmodified at tag v4.285.

## What is proved

All the new results are in `Causalean/SCM/ID/DiscreteID/Completeness/`, namespace
`Causalean.SCM.ID.Completeness`. The common hypotheses are: a standard SWIG graph `G`, an
intervention set `X` of observed variables, an outcome set `Y ⊆ G.observed` disjoint from
`X`, and fuel at least `card N + 1`.

**(a) Checker agreement, no further hypothesis** (`CheckerAgreement.lean`)

- `idAlgorithm_eq_idCheck`: `idAlgorithm fuel G X Y` equals PearlDoCalculus's `IdAlgo.idCheck`
  on the translated graph `G.toPearlDAG`. Its latents are the variables whose random copy is
  not observed, and they are roots.
- `idAlgorithm_eq_true_iff_identifiable`: combined with `Hedge.idCheck_iff`, `idAlgorithm`
  returns `true` exactly when the effect is identifiable in PearlDoCalculus's sense for every
  choice of nonempty value types.

**(b) Causalean's own `IdentifiableUnder`, under `hlat`** (`NotIdentifiable.lean`)

- `not_identifiableUnder_of_idAlgorithm_eq_false`: suppose every observed node has a latent
  parent (`hlat`) and `idAlgorithm` returns `false`. Then there are finite, nonempty,
  discrete, standard Borel value spaces `Ω : N → Type u` with both of these properties:
  - some `StandardDiscretePositive` model has graph `G`;
  - `interventionalQuery X Y` is not `IdentifiableUnder` that class.
- `idAlgorithm_eq_true_iff_identifiableUnder`: under `hlat`, `idAlgorithm` returns `true`
  exactly when the query is `IdentifiableUnder` for every such `Ω` whose class is inhabited.
  The forward direction is `idAlgorithm_sound`; the backward direction is the theorem above.

Route for (b):
1. Part (a) gives `idCheck = false`, hence a hedge (`Hedge.idCheck_false_hedge`).
2. The hedge gives `¬ Identifiable` with the parity value types `PM.Val2`
   (`Hedge.PM.hedge_not_ident_Y`).
3. Unfolding that yields two PearlDoCalculus models. Their observed marginals are equal and
   positive at every point, and their post-intervention marginals differ.
4. `respSCM` turns each into a Causalean SCM on `G`: the noise of each observed node moves
   into response functions carried by a chosen latent parent.
5. The response model has the same observed law (`respSCM_obsKernel_singleton`). So
   positivity and observational equivalence carry over (`respSCM_discretePositive`,
   `respSCM_obsEquiv`).
6. It also has the same interventional laws (`respSCM_doKernelY_singleton`). So the two
   Causalean queries differ.

Steps 5 and 6 use point-mass formulas on both sides:
- Causalean: `obsKernel_singleton_eq_sum`, `doKernelY_singleton_eq_sum`.
- PearlDoCalculus: `marginal_apply_eq_sum`, `doModel_marginal_apply_eq_sum`.

## The hypothesis `hlat`, and why

`hlat : ∀ w ∈ G.observed, ∃ ℓ ∈ G.unobserved, G.dag.edge ℓ w` is needed for this route, and
without it the statement of (b) is false. In a positive model, an observed node with no latent
parent is a deterministic function of its observed parents. Positivity then forces its value
space to have one element.

Counterexample, with observed `x, r, y`, latent `u`, edges `u→x`, `u→r`, `x→r`, `r→y`,
`X = {x}` and `Y = {y}`:
- `{r}` and `{x, r}` form a hedge, so `idAlgorithm` returns `false`.
- Every inhabited class has a one-element `Ω y`, so the query is identified for every `Ω`.

This argument is written up in
[`notes/part-b-analysis.md`](https://github.com/Johaan70/CausalSmith/blob/bridge-notes/notes/part-b-analysis.md). It is not formalized, and that
file is not part of this PR. The same note sketches the hypothesis-free variant: run the
checker on `G` with the nodes that have no latent parent isolated.

The `NotIdentifiable` overview says only what Lean proves: `hlat` is not proved necessary
there, and it points to that note.

As asked by email: if you prefer the hypothesis-free variant, or a change to the positivity
notion instead, I can follow up in a separate PR.

## Contents

- **`third_party/PearlDoCalculus/`**
  - An unmodified copy of v4.285 (commit `bc7c481`, Apache-2.0): 125 module files, its
    lakefile and LICENSE, plus `UPSTREAM.md`.
  - `lakefile.toml` requires it as `pearldocalculus` before `mathlib`, which stays last.
  - The path entries in `lake-manifest.json` and `CausalSmith/lake-manifest.json` were added
    by hand, mirroring `optlib` and `FoML`, so that `lake update` (which runs Mathlib's cache
    hook) did not have to run.
- **`Causalean/SCM/ID/DiscreteID/Completeness/`**: 14 files, about 3,700 lines, all at most
  620 lines. The barrel `Completeness.lean` is imported from `Causalean/SCM.lean`.
- **`Causalean/SCM/ID/DiscreteID/Checker.lean`**: one overview sentence. It no longer says
  that no converse is formalized; it names the Completeness module.
- **`doc/library_review/SCM.json`**: headline entries for every new theorem-bearing file
  (1–2 per file).

## Left for regeneration

These artefacts are not regenerated here, because regenerating them needs a full
`lake build` of Causalean, which was out of reach on the machine used:

- `doc/library_index.json`;
- the library embeddings;
- the `doc/API.md` sections.

Please run:

```
lake build && lake exe library_index
cd CausalSmith/tools && npm run embed:library && npm run lint:embeddings
# doc/API.md: add <!-- GEN:Causalean.SCM.ID.DiscreteID.Completeness… --> marker pairs, then
npm run doc:gen
```

## How it was checked

- **Builds.**
  - Each unit was built at module level, and the barrel builds:
    `lake build Causalean.SCM.ID.DiscreteID.Completeness`. The new files produce no
    warnings.
  - A full `lake build Causalean` was not run. Only `Causalean/SCM.lean` imports the
    Completeness barrel. `Causalean.SCM` is imported only by the root `Causalean.lean`, and
    the root only by the umbrella barrel `CausalSmith/CausalSmith.lean`. No content module
    downstream can therefore break.
  - The CausalSmith manifest entry was not exercised by a CausalSmith build.
- **No sorry.** The source of every Completeness file has no `sorry`, `admit` or `axiom`.
- **Axioms.** `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`, for
  the four theorems above and for the transfer lemmas (`respSCM_obsEquiv`,
  `respSCM_doKernelY_singleton`, `respSCM_obsKernel_singleton_eq_sum_lat`,
  `respSCM_latentSum_off`).
- **Docstring links.** `npm run lint:nl-links` passes with 0 incomplete. The Completeness
  modules add 155 declarations; 131 have annotated docstrings, all with every binder linked.
  The lint ran against a local index: the committed `doc/library_index.json` with the
  entries of the Completeness modules and `Checker` merged in. That index was produced by
  `runIndex` from `LibraryIndexCore` on the Completeness barrel, and then discarded.
- **Vendored copy.** PearlDoCalculus v4.285 is identical to its upstream tag, where it passes
  the project's own CHECK and audits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
