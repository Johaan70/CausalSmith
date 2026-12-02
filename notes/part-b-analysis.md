# Part (b): completeness for Causalean's `IdentifiableUnder` — analysis

*2 December 2026. Analysis only; no Lean is written. Branch `bridge-notes`, based on
`id-completeness` at `8c36501c`.*

Part (a) is done: `idAlgorithm_eq_idCheck` and `idAlgorithm_eq_true_iff_identifiable`
(`Causalean/SCM/ID/DiscreteID/Completeness/CheckerAgreement.lean`). There, identifiability
is PearlDoCalculus's `Identification.Identifiable` on the translated graph
`G.toPearlDAG`, with latents `G.pearlLatents`. Part (b) is the same converse for
Causalean's own `IdentifiableUnder … StandardDiscretePositive (interventionalQuery X Y)`.

**Marking.** **[read]**: checked in the source. **[guess]**: an inference or an estimate
that only a proof or a build can settle.

**Naming.** PearlDoCalculus swaps the paper's names for a hedge. Its `F` is the smaller set
and `F'` the larger, `F ⊊ F'` (`Hedge/Defs.lean:49`). These notes use PearlDoCalculus's
names.

## 0. The headline as first posed is false

The headline as first posed: *if `idAlgorithm` with fuel at least `card N + 1` returns
`false`, then for some finite value spaces the class of `StandardDiscretePositive` models
on `G` is nonempty and the query is not `IdentifiableUnder`.*

**Why it fails.** In a positive model, an observed node `v` with no latent parent must have a
one-element value type. On a standard graph, `structFun v` reads only observed parents. So an
observed assignment with `x v ≠ structFun v (x on the parents)` has mass 0. `DiscretePositive`
forbids that, so `Ω v` must have one element **[read: `SCM.structFun`, `DiscretePositive`,
`localConsistent_iff_structFun_dispatch`]**.

**Counterexample.** Observed `x, r, y` and latent `u`, with edges `u→x`, `u→r`, `x→r` and
`r→y`. Take `X = {x}` and `Y = {random y}`.

- `idAlgorithm = false`, because the pair `F = {r}`, `F' = {x, r}` (with `u`) is a hedge.
- Every `Ω` with an inhabited class has a one-element `Ω y`.
- `interventionalQuery` is then a Markov kernel into a one-point space. Two such kernels are
  equal, so `IdentifiableUnder` holds for every `Ω`.

This is not an artificial case. Causalean draws noise latents only when it wants to:
`Examples/IV.lean` has `Z` with no latent parent **[read]**.

## 1. The headline, stated in Lean

Context: `namespace Causalean.SCM.ID.Completeness`, with
`open Causalean.Graph Causalean.SCM.ID.DiscreteID`. The variables are
`{N : Type*} [DecidableEq N] [Fintype N]`. The hypotheses are those of part (a).

### Option A: hypothesis `hlat`

```lean
theorem not_identifiableUnder_of_idAlgorithm_eq_false
    (G : SWIGGraph N) (hG : G.isStandard)
    (hlat : ∀ v ∈ G.observed, ∃ u ∈ G.unobserved, G.dag.edge u v)
    (X : Finset N) (Y : Finset (SWIGNode N))
    (hX : ∀ d ∈ X, SWIGNode.random d ∈ G.observed)
    (hY : Y ⊆ G.observed) (hXY : ∀ d ∈ X, SWIGNode.random d ∉ Y)
    (fuel : ℕ) (hfuel : Fintype.card N + 1 ≤ fuel)
    (h : idAlgorithm fuel G X Y = false) :
    ∃ (Ω : N → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (_ : ∀ n, Fintype (Ω n))
      (_ : ∀ n, Nonempty (Ω n)) (_ : ∀ n, MeasurableSingletonClass (Ω n))
      (_ : ∀ n, StandardBorelSpace (Ω n)),
      (∃ M : Causalean.SCM N Ω, M.toSWIGGraph = G ∧ StandardDiscretePositive M) ∧
      ¬ IdentifiableUnder G (fun _ => True) StandardDiscretePositive
          (interventionalQuery (Ω := Ω) X Y)
```

- **The first conjunct** is implied by the second, since a failure of identifiability
  produces two models in the class. It is kept for readability.
- **`StandardBorelSpace`** is included so that the headline combines with
  `idAlgorithm_sound`. Mathlib gives it for countable types
  (`MeasureTheory/Constructions/Polish/Basic.lean:122`) **[read: the instance exists;
  [guess]: its side conditions are met by `⊤`]**.
- **Corollary under `hlat`** (a few lines): `idAlgorithm fuel G X Y = true` holds exactly
  when `IdentifiableUnder` holds for every finite family `Ω` whose class is inhabited.
  - `→` is `idAlgorithm_sound`, whose `hNonempty` is the inhabited class.
  - `←` is the contrapositive of the headline.

### Option B: no hypothesis on `G`, the checker run on a reduced graph

Let `D` be the observed nodes with no latent parent. In every inhabited class these are
constant, so the edges at them carry no information. Run the checker on `G` with those
edges removed:

```lean
/-- The observed nodes with no latent parent. -/
def SWIGGraph.noLatentParent (G : SWIGGraph N) : Finset (SWIGNode N) :=
  G.observed.filter (fun v => ∀ u ∈ G.unobserved, ¬ G.dag.edge u v)

/-- `G` with every edge at a node of `D` removed; node classes unchanged. -/
def SWIGGraph.isolate (G : SWIGGraph N) (D : Finset (SWIGNode N)) : SWIGGraph N

theorem not_identifiableUnder_of_idAlgorithm_isolate_eq_false
    (G : SWIGGraph N) (hG : G.isStandard) (X : Finset N) (Y : Finset (SWIGNode N))
    (hX : ∀ d ∈ X, SWIGNode.random d ∈ G.observed)
    (hY : Y ⊆ G.observed) (hXY : ∀ d ∈ X, SWIGNode.random d ∉ Y)
    (fuel : ℕ) (hfuel : Fintype.card N + 1 ≤ fuel)
    (h : idAlgorithm fuel (G.isolate G.noLatentParent) X Y = false) :
    ∃ (Ω : N → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (_ : ∀ n, Fintype (Ω n))
      (_ : ∀ n, Nonempty (Ω n)) (_ : ∀ n, MeasurableSingletonClass (Ω n))
      (_ : ∀ n, StandardBorelSpace (Ω n)),
      (∃ M : Causalean.SCM N Ω, M.toSWIGGraph = G ∧ StandardDiscretePositive M) ∧
      ¬ IdentifiableUnder G (fun _ => True) StandardDiscretePositive
          (interventionalQuery (Ω := Ω) X Y)
```

- **The class is still on `G` itself**, not on the reduced graph.
- **Part (a) applies to `G.isolate D` unchanged**, because the reduced graph is standard and
  has the same observed set.
- **Under `hlat`**, `D = ∅`, and `G.isolate ∅ = G` gives Option A as a corollary.
- **On the counterexample**, `y` is isolated, the checker says `true`, and no claim is made.
  That is correct.
- **The converse** would make Option B an exact characterisation: `idAlgorithm` on the
  reduced graph is `true` when every inhabited class identifies. It needs a transport of
  models between `G` with constant `D` and the reduced graph, followed by soundness. It is
  optional, and its cost is estimated in section 4 **[guess: it holds]**.

### Comparison with the unconditional headline

| | Unconditional (as asked) | Option A (`hlat`) | Option B (reduced graph) |
|---|---|---|---|
| True? | **No** (section 0) | Yes **[guess, with the plan below]** | Yes **[guess]** |
| Hypothesis on `G` | none | every observed node has a latent parent | none |
| What the checker runs on | `G` | `G` | `G.isolate G.noLatentParent` |
| Covers the IV example (`Z` has no latent parent) | — | no | yes |
| Uses PearlDoCalculus internals | — | no: `idCheck_iff` as a black box | no: `idCheck_false_hedge` and `hedge_not_ident_Y`, public, plus the fields of `IsHedge` |
| Cost (section 4) | — | about 1,250–2,050 lines | about 440–790 lines more |
| Exact characterisation | — | with soundness, yes, under `hlat` | with the optional converse |

No version without a hypothesis can be proved with the checker run on `G`: section 0
refutes it. Option B is the closest true statement to the one asked for. Option A is
Option B's special case, and it is the cheaper first step.

## 2. Are the hedge countermodels deterministic at observed nodes?

**No.**

- **Parity models `M`, step H3** (`Hedge/ParityModels.lean`, `PM.kern`) **[read]**:
  - an observed node of `F'` other than `r0` is a point mass at `sb`: deterministic given
    its parents, latents included (`kern_obs`, `kfac_obs`);
  - `r0` is `sb + noise`, with `noise` equal to `1` with probability `1/4` (`kern_r0`,
    `kfac_r0`);
  - an observed node outside `F'` is uniform (`kern_out`);
  - a latent is uniform (`kern_lat`, `kfac_lat`).
- **Product models `MP`, step H4** (`Hedge/Product.lean`, `kern2`) **[read]**. These are the
  witnesses behind `idCheck_iff`, through `hedge_not_ident_Y`. Every node, observed or
  latent, gets a second bit `b_v = bIn_v + η_v` with `η_v ~ noise`. So no observed node is
  deterministic.

### Moving the noise into a latent parent

Pick a latent parent `ℓ(v)` for each observed `v`. Give each latent `u` the value type

    α u × ∏_{v : ℓ(v) = u} ((values of v's parents in α) → α v)

drawn with the law of `u` times, for each such `v`, the product over parent values `p` of
`kernel v p`.

- Let `structFun v` apply `ℓ(v)`'s function for `v` to the first components of its parents.
- Reading original components avoids any circularity between types.
- The graph does not change.
- A latent parent of `v` is in `v`'s c-component by definition (`ccomp`, closure under
  `latStep`), so "the same c-component" holds automatically.
- This works for any PearlDoCalculus model, not only the hedge models. So the parity models
  never need to be opened.

### Which nodes have such a parent

- **Observed nodes of `F'`: yes.** `CConn G U F'` (`Defs.lean:44`) asks every pair of nodes
  of `F'` to be joined within the graph induced on `F'`. `F'` has at least two observed nodes:
  `r0 ∈ F` with `r0 ∉ U` (`Good.r0R`, `Good.r0U`, from `hedge_data`), and some `x ∈ X ∩ F'`
  (`IsHedge.meet`), with `x ≠ r0` because `F ∩ X = ∅` (`IsHedge.out`). The first step from an
  observed node toward another goes through a latent parent **[read: the definitions;
  [guess]: the exact unfolding of `latStep`]**. Your observation is right.
- **Outside `F'`: not in general.** This covers the tail nodes of `AY \ F'` that carry `b`
  down to `Y`, the nodes of `Y \ F'`, and the nodes of `X \ F'`.

### Can the countermodels have nontrivial values on the hedge only?

**Only for the outcome `RO`, not for `Y`.**

- **Restricted to the hedge, the construction is H3.**
  - Inside `F'`, the kernels of `M` read only the latents `lat(·)`, the tree children `CH` and
    the `nxt` children `NX`, all in `F'` (`sb`, `sbV`, `sb_read`) **[read]**.
  - So the nodes outside `F'` and outside `{lat c}` are not read by any kernel of `F'`. They
    can be made one-element without changing the joint law on the rest **[guess: needs a
    re-typing lemma]**.
  - What H3 proves is `hedge_not_ident`: `¬ Identifiable G (Val U) Uᶜ X (RO G U F)`
    (`Hedge/Roots.lean:232`). This is non-identifiability of the roots of `F`, not of `Y`.
- **Reaching `Y` needs more than the hedge.**
  - In a hedge, `RO ⊆ ancIn (cutIn G X) univ Y` (`IsHedge.anc`), so in general `Y ⊄ F'`.
  - H4 carries the parity from `RO` to `Y` along tails through `AY = ancIn (cutIn G X) univ Y`
    (`Hedge/Tails.lean:75`). Every tail node's `b_v` needs its own noise for positivity.
  - In a positive Causalean model, a tail node with no latent parent must be one-element, so
    the parity cannot pass through it.
- **Section 0 shows that no variant avoids this.** There, the only path from the hedge to `y`
  ends at a node with no latent parent.

### The smallest variant that works

The nodes that need nontrivial values are the observed nodes of `F'`, those of `AY` on the
tails used, and the latents.

- `MP`'s kernels read only `F'`, `AY` and the latents.
  - `bIn` reads `TC v ⊆ AY` and its own `a` when `v ∈ RO`.
  - The first coordinate of a node outside `F'` is uniform and read by no one.
  - A node outside `AY` has `TC v = ∅` and is not in `RO`, so `b_v = η_v`, read by no one.

  **[read: `kern2`, `bIn`, `TC`, `sb`; [guess]: that nothing else reads them]**
- So the variant "`MP` with one-element types off `F' ∪ AY`" needs latent parents only on
  `AY ∩ observed` (`F'` already has them).
- This is weaker than `hlat`, but it depends on the query and opens `MP`.
- Option B gets the same effect without opening `MP`. It removes the edges at the
  latent-parentless nodes before running the checker, so every surviving tail has latent
  parents, and the isolated nodes are summed out in the conversion (sections 4–5). A
  `hlat`-on-`AY` corollary of Option B would also need an invariance lemma:
  `idCheck (G.isolate D) = idCheck G` when `D ∩ AY = ∅` **[guess: about 150–250 lines]**.

## 3. How Causalean's SCM gives point probabilities

- **The observational law:** `obsKernel M s = (latentProduct.map (evalMap s)).map randomToObserved`
  (`jointKernel_apply_eq`, `obsKernel`, `SCM/Model/Kernel.lean`). A point mass is
  `μ {x}` (`singletonMass`, `SCM/ID/DiscreteID/Mass.lean`) **[read]**.
- **Existing lemmas** **[read]**:
  - `obsKernel_marginal_singleton_eq_latentProduct_agree` (`SCM/ID/Density/MassBridge.lean:72`):
    the mass of a projected observed assignment is the latent-product mass of
    `{ℓ | evalMap s ℓ agrees with x on P}`. Use it with `P = observed`, with the projection
    the identity, as in `qLocalMass_pos_of_positiveObs`.
  - `evalMap_agree_iff_localConsistent` (`SCM/ID/Density/LatentBlocks.lean:723`) and
    `localConsistent_iff_structFun_dispatch` (`:400`): the event becomes "for every observed
    `v`, `structFun v` of the parents read from `ℓ`, `s` and `x` equals `x v`", without casts.
  - `latentProduct_singleton_eq_prod` (`SCM/ID/Density/QMass/LatentBlocks.lean:44`):
    `latentProduct {ℓ₀} = ∏ᵤ latentDist u {ℓ₀ u}`.
  - `obsKernel_marginal_singleton_eq_prod_qLocalMass`
    (`SCM/ID/Density/QMass/Factorization.lean:572`): the factorisation over c-components,
    as a product of `qLocalMass` terms (latent-product masses of consistency events).
  - **Do side:** `localConsistent_fixSet_iff` (`LatentBlocks.lean:543`),
    `fixSetExtend_apply_new_fixed` (`SCM/Do/Rule2Kernel/Helpers.lean:190`) and
    `doKernelY` (`SCM/ID/Backdoor.lean:115`).
- **What is missing:** no lemma states the explicit sum
  `obsKernel s {x} = Σ_ℓ ∏ᵤ latentDist u {ℓ u} · 1[∀ v, localConsistent s x v ℓ]`. It is
  assembled from the lemmas above and a finite-sum lemma for `μ` over singletons in Mathlib
  **[guess: name]**. This is unit U1.

## 4. Units

### Option A (`hlat`)

The plan: `false` gives `¬ ∀ α, Identifiable` by `idAlgorithm_eq_true_iff_identifiable`. That
gives two PearlDoCalculus models with equal positive marginals and different do-marginals.
Each is converted to a Causalean SCM with the response-function model.

| Unit | Content | Main lemma | Lines [guess] |
|---|---|---|---|
| U1 | Explicit-sum mass formula for `obsKernel` (general; could move to Causalean's main library) | `obsKernel_singleton_eq_sum` | 120–200 |
| U2 | The same for `doKernelY` through `fixSet`: sum out the random copies of `X` (they have no children after the split), then use `localConsistent_fixSet_iff` | `doKernelY_singleton_eq_sum` | 250–400 |
| U3 | PearlDoCalculus side: `marginal` and `(doModel …).marginal` as sums of `∏ kfac` (`fullJoint_apply_prod`, `kfac_doModel`) | `marginal_apply_eq_sum`, `doModel_marginal_apply_eq_sum` | 100–200 |
| U4 | The response-function model: `latPar` from `hlat`, the value family `RespΩ` with its instances, `respSCM M : SCM N RespΩ` with graph `G`, translation of parent types | `respSCM_toSWIGGraph` | 200–300 |
| U5 | Observational transfer: mass equals the PearlDoCalculus marginal (sum out the response functions with `Finset.prod_univ_sum`); positivity iff; equal marginals give `obsEquiv` | `respSCM_obsKernel_singleton` | 250–400 |
| U6 | Interventional transfer: `interventionalQuery (respSCM M) t {y}` equals the PearlDoCalculus do-marginal | `respSCM_interventionalQuery_singleton` | 200–350 |
| U7 | The headline, the corollary with soundness, docstrings, sidecar entries | `not_identifiableUnder_of_idAlgorithm_eq_false` | 120–200 |

Total: **about 1,250–2,050 lines**.

### Option B: extra units on top of A

The plan: `idCheck_false_hedge` on the reduced graph gives a hedge for `Y`. That is a hedge
for `Y \ D`, because a root of `F` has a latent parent (section 2), so it is not isolated and
reaches `Y \ D`. `hedge_not_ident_Y` then gives non-identifiability for `Y \ D` with
`PM.Val2`. Convert with one-element types on `D`, summing out the `D` coordinates. Finally,
different `Y \ D` marginals give different `Y` kernels on the Causalean side.

| Unit | Content | Lines [guess] |
|---|---|---|
| B1 | `noLatentParent`, `isolate`, the `SWIGGraph` invariants of `isolate`, `isolate ∅ = G` | 140–240 |
| B2 | A hedge for `Y` on the reduced graph is a hedge for `Y \ D` (`IsHedge.anc`, `ancIn` on isolated nodes) | 60–120 |
| B3 | In U5 and U6: one-element `Ω` on `D`, summing out the isolated coordinates of the PearlDoCalculus model; the do-marginal on `Y \ D` does not depend on `t` at isolated nodes of `X` | 180–310 |
| B4 | Causalean side: if two kernels on `Y` push forward to different kernels on `Y \ D`, they differ; final assembly | 60–120 |

Extra: **about 440–790 lines**, roughly 35–40% on top of A. With A, about 1,700–2,850 lines
in total.

Optional exact characterisation for B (the converse via soundness on the reduced graph):
transport of models between `G` with constant `D` and `G.isolate D`, with the same
`obsKernel` and `doKernelY` up to the constant coordinates. **About 300–500 lines.**

Variant "`MP` with one-element types off `F' ∪ AY`" (section 2) as a standalone route:
re-typing lemma 300–500 lines, plus proofs that `MP` does not read those nodes, 100–200
lines. It is more expensive than B and depends on the query, so it is not recommended.

## 5. Risks, largest first

1. **Choosing the statement.** The unconditional headline is false (section 0). Options A and
   B are the candidates. Everything else depends on this choice.
2. **The do side (U2).**
   - `fixSet` is built on `splitMono`, and `doKernelY` combines `comap fixSetExtend` with a
     `valuesProjection` that carries a cast.
   - Summing out the random copies of `X` needs the fact that they have no children after
     the split. I have not located that lemma yet.
3. **Parent-type translation (U4–U6).** Causalean's `{w // w ∈ G.dag.parents (random v)}`
   with `swigΩ` must match PearlDoCalculus's `{u // u ∈ PG.parents v}` with `α`. `swigΩ`
   reduces only after case analysis on the node, so this needs dependent-type care. B adds
   the inclusion of the reduced graph's parents into `G`'s.
4. **`Fintype` instances.** A black-box `α` from `idCheck_iff` carries its instances inside
   each model (`M.fin`), and `M₁` and `M₂` may carry different ones. The fix is to use the
   concrete `PM.Val2` through `idCheck_false_hedge` and `hedge_not_ident_Y`, both public,
   whose models use global instances. B uses that route anyway.
5. **Measure-theory side conditions.**
   - With `⊤` on each `Ω n`, the σ-algebra on `ValuesOn` is the product σ-algebra, which is
     not definitionally `⊤`.
   - The instance searches for `MeasurableSingletonClass` and `Fintype` on `ValuesOn` and
     `LatentValues` need checking.
   - `StandardBorelSpace` comes from Mathlib's countable instance.

   Low to medium.
6. **Small risks.**
   - Universes: `idCheck_iff` quantifies over `α : N → Type`, which matches `Ω : N → Type`.
   - The build closure: the new files import `Density/*`, `Backdoor` and
     `Do/Rule2Kernel/Helpers`, which should already be in the closure of `Checker` and
     `CheckerAgreement` **[guess]**.
   - Build limits on this machine: build module by module only.
7. **`design-bridge.md` is out of date.** It predates the move into Causalean and the
   `toPearlDAG` direction. Its steps (b1)–(b3) are replaced by U4–U6 (and B1–B4).
