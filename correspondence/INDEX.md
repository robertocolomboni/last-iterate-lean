# Claim and dependency index

Arrows are read from prerequisite to consumer. Each entry gives the current manuscript location, its Lean targets, and the use made of each prerequisite. The exact per-hop kernel paths are in [uses.jsonl](uses.jsonl).

| Boxed result | PDF | Statement | Proof |
|---|---:|---|---|
| [Lemma 1: One-step inequality](#models) | [p. 6](../paper/main.pdf#page=6) | [L437–447](../paper/main.tex#L437) | [L1421–1478](../paper/main.tex#L1421) |
| [Proposition 2: Average-iterate guarantees](#avg) | [p. 7](../paper/main.pdf#page=7) | [L524–546](../paper/main.tex#L524) | [L1530–1762](../paper/main.tex#L1530) |
| [Theorem 3: Last-iterate guarantees](#main) | [p. 9](../paper/main.pdf#page=9) | [L652–675](../paper/main.tex#L652) | [L1353–1412](../paper/main.tex#L1353) |
| [Theorem 4: Sharpness of the last-iterate guarantees](#thm-sharp) | [p. 11](../paper/main.pdf#page=11) | [L749–766](../paper/main.tex#L749) | [L4155–4270](../paper/main.tex#L4155) |
| [Lemma B.1: Excursion of the trajectory](#aux-excursion) | [p. 29](../paper/main.pdf#page=29) | [L1482–1489](../paper/main.tex#L1482) | [L1490–1522](../paper/main.tex#L1490) |
| [Lemma C.1: Last-iterate guarantees on bounded domains](#aux-bounded) | [p. 32](../paper/main.pdf#page=32) | [L1768–1794](../paper/main.tex#L1768) | [L1796–1864](../paper/main.tex#L1796) |
| [Lemma C.2: Population proximal descent](#aux-population-descent) | [p. 34](../paper/main.pdf#page=34) | [L1953–1964](../paper/main.tex#L1953) | [L1966–1973](../paper/main.tex#L1966) |
| [Lemma 5: Displacement and slope along the population proximal trajectory](#orbit-est) | [p. 35](../paper/main.pdf#page=35) | [L1977–1984](../paper/main.tex#L1977) | [L1986–1999](../paper/main.tex#L1986) |
| [Lemma 6: Distance from the population trajectory](#orbit-tracking) | [p. 35](../paper/main.pdf#page=35) | [L2003–2011](../paper/main.tex#L2003) | [L2013–2028](../paper/main.tex#L2013) |
| [Lemma 7: Proximal displacement and iterate motion on the final $m$ steps](#orbit-diss) | [p. 35](../paper/main.pdf#page=35) | [L2032–2041](../paper/main.tex#L2032) | [L2043–2054](../paper/main.tex#L2043) |
| [Lemma C.3: A checkpoint on the population trajectory](#aux-checkpoint) | [p. 36](../paper/main.pdf#page=36) | [L2063–2071](../paper/main.tex#L2063) | [L2073–2084](../paper/main.tex#L2073) |
| [Lemma 8: Change in predicted risk up to time index $n-j$](#orbit-variation) | [p. 36](../paper/main.pdf#page=36) | [L2086–2092](../paper/main.tex#L2086) | [L2094–2115](../paper/main.tex#L2094) |
| [Lemma C.4: Suffix motion and terminal forecast variation](#aux-suffix) | [p. 37](../paper/main.pdf#page=37) | [L2119–2134](../paper/main.tex#L2119) | [L2136–2139](../paper/main.tex#L2136) |
| [Lemma 9: Probability of a large midpoint slope at a prescribed risk level](#orbit-steep) | [p. 37](../paper/main.pdf#page=37) | [L2149–2156](../paper/main.tex#L2149) | [L2158–2346](../paper/main.tex#L2158) |
| [Lemma 10: Probability of reaching a high risk level before the cutoff](#orbit-outer) | [p. 40](../paper/main.pdf#page=40) | [L2348–2353](../paper/main.tex#L2348) | [L2355–2360](../paper/main.tex#L2355) |
| [Theorem 11: A one-sided bound for nested partial sums in every direction](#sign-theorem) | [p. 40](../paper/main.pdf#page=40) | [L2375–2394](../paper/main.tex#L2375) | [L2398–2479](../paper/main.tex#L2398) |
| [Lemma D.1: Growth and one-sided fluctuations](#aux-sign-scalar) | [p. 42](../paper/main.pdf#page=42) | [L2507–2517](../paper/main.tex#L2507) | [L2519–2553](../paper/main.tex#L2519) |
| [Lemma 12: Products of normalized projections](#sign-products) | [p. 42](../paper/main.pdf#page=42) | [L2563–2573](../paper/main.tex#L2563) | [L2575–2609](../paper/main.tex#L2575) |
| [Lemma 13: Positive projections of independent vectors](#sign-rows) | [p. 43](../paper/main.pdf#page=43) | [L2626–2635](../paper/main.tex#L2626) | [L2637–2693](../paper/main.tex#L2637) |
| [Lemma 14: A sample subgradient whose mean controls the population risk](#panel-tangent) | [p. 45](../paper/main.pdf#page=45) | [L2745–2759](../paper/main.tex#L2745) | [L2763–2818](../paper/main.tex#L2763) |
| [Lemma 15: Comparisons with earlier points on a common sample suffix](#panel-local) | [p. 45](../paper/main.pdf#page=45) | [L2823–2855](../paper/main.tex#L2823) | [L2857–2968](../paper/main.tex#L2857) |
| [Lemma 16: Choosing a direction from a convex hull](#panel-minimax) | [p. 48](../paper/main.pdf#page=48) | [L2979–2986](../paper/main.tex#L2979) | [L2987–2999](../paper/main.tex#L2987) |
| [Lemma 17: Counting directions with small cone projection](#panel-budget) | [p. 48](../paper/main.pdf#page=48) | [L3006–3011](../paper/main.tex#L3006) | [L3012–3038](../paper/main.tex#L3012) |
| [Lemma 18: Choosing a point using the current forecast](#cross-commit) | [p. 49](../paper/main.pdf#page=49) | [L3066–3087](../paper/main.tex#L3066) | [L3088–3105](../paper/main.tex#L3088) |
| [Theorem 19: Tail of the last-iterate excess risk](#cross-pac) | [p. 50](../paper/main.pdf#page=50) | [L3119–3126](../paper/main.tex#L3119) | [L3128–3245](../paper/main.tex#L3128) |
| [Lemma F.1: Exceptional starting time indices](#aux-tail-start) | [p. 52](../paper/main.pdf#page=52) | [L3250–3256](../paper/main.tex#L3250) | [L3258–3273](../paper/main.tex#L3258) |
| [Lemma F.2: A successful comparison at a level crossing](#aux-tail-comparison) | [p. 52](../paper/main.pdf#page=52) | [L3275–3301](../paper/main.tex#L3275) | [L3303–3374](../paper/main.tex#L3303) |
| [Lemma F.3: Geometric obstruction to too many successful comparisons](#aux-tail-geometry) | [p. 53](../paper/main.pdf#page=53) | [L3376–3378](../paper/main.tex#L3376) | [L3380–3395](../paper/main.tex#L3380) |
| [Theorem 20: Refined dimension dependence of the expected last-iterate risk](#refine-expectation) | [p. 54](../paper/main.pdf#page=54) | [L3413–3417](../paper/main.tex#L3413) | [L3421–3574](../paper/main.tex#L3421) |
| [Lemma G.1: The expected budget for all recorded comparisons](#aux-expect-budget) | [p. 57](../paper/main.pdf#page=57) | [L3579–3588](../paper/main.tex#L3579) | [L3590–3604](../paper/main.tex#L3590) |
| [Lemma G.2: Many level crossings force envelope growth](#aux-expect-charge) | [p. 57](../paper/main.pdf#page=57) | [L3606–3614](../paper/main.tex#L3606) | [L3616–3695](../paper/main.tex#L3616) |
| [Lemma 21: Expected envelope change across intervals](#refine-energy) | [p. 59](../paper/main.pdf#page=59) | [L3728–3739](../paper/main.tex#L3728) | [L3741–3750](../paper/main.tex#L3741) |
| [Lemma G.3: Envelope change before choosing the grid ratio](#aux-envelope-grid) | [p. 59](../paper/main.pdf#page=59) | [L3754–3773](../paper/main.tex#L3754) | [L3775–3832](../paper/main.tex#L3775) |
| [Lemma G.4: Risk comparisons at one selected lag](#aux-envelope-row) | [p. 61](../paper/main.pdf#page=61) | [L3837–3845](../paper/main.tex#L3837) | [L3847–3874](../paper/main.tex#L3847) |
| [Lemma G.5: Inner products on predictable grids](#aux-envelope-pairs) | [p. 62](../paper/main.pdf#page=62) | [L3876–3882](../paper/main.tex#L3876) | [L3884–3936](../paper/main.tex#L3884) |
| [Lemma H.1: Failure without the lower approximation bound](#aux-boundary-example) | [p. 63](../paper/main.pdf#page=63) | [L3950–3956](../paper/main.tex#L3950) | [L3958–3973](../paper/main.tex#L3958) |
| [Proposition 22: Last-iterate risk for bounded scalar regression](#prop-squared-last) | [p. 64](../paper/main.pdf#page=64) | [L3977–3996](../paper/main.tex#L3977) | [L3997–4049](../paper/main.tex#L3997) |
| [Lemma I.1: Statistical lower bounds for all learners](#aux-statistical-lower) | [p. 66](../paper/main.pdf#page=66) | [L4087–4097](../paper/main.tex#L4087) | [L4099–4115](../paper/main.tex#L4099) |
| [Lemma I.2: Statistical lower bounds for hinge-loss learning](#aux-hinge-statistical-lower) | [p. 66](../paper/main.pdf#page=66) | [L4118–4120](../paper/main.tex#L4118) | [L4122–4148](../paper/main.tex#L4122) |
| [Proposition 23: Impossibility of confidence-independent tuning on an unbounded domain](#prop-average-confidence) | [p. 69](../paper/main.pdf#page=69) | [L4275–4285](../paper/main.tex#L4275) | [L4287–4323](../paper/main.tex#L4287) |
| [Proposition 24: The cost of confidence-independent constant stepsizes](#prop-constant-confidence) | [p. 70](../paper/main.pdf#page=70) | [L4336–4359](../paper/main.tex#L4336) | [L4361–4438](../paper/main.tex#L4361) |
| [Theorem 25: Expected change in the Moreau envelope on a fixed time interval](#spectral-cut) | [p. 72](../paper/main.pdf#page=72) | [L4472–4481](../paper/main.tex#L4472) | [L4485–4556](../paper/main.tex#L4485) |
| [Corollary 26: Dependence on dimension and horizon](#spectral-global) | [p. 73](../paper/main.pdf#page=73) | [L4558–4567](../paper/main.tex#L4558) | [L4569–4580](../paper/main.tex#L4569) |
| [Lemma J.1: One-step drift of the shrinking envelope](#aux-envelope-drift) | [p. 74](../paper/main.pdf#page=74) | [L4585–4593](../paper/main.tex#L4585) | [L4595–4607](../paper/main.tex#L4595) |
| [Lemma J.2: Conditional envelope estimate with an entry cost](#aux-envelope-entry) | [p. 74](../paper/main.pdf#page=74) | [L4609–4615](../paper/main.tex#L4609) | [L4617–4662](../paper/main.tex#L4617) |

<a id="model-data"></a>
### `model:data` · premise

Jointly measurable losses, finite-dimensional closed convex H, finite attained population minimum, uniform sample Lipschitz bound.

Statement: [L259–278](../paper/main.tex#L259). Argument or source context: [L293–310](../paper/main.tex#L293).

[`LastIterate.Paper.Data`](../LastIterate/PaperAssumptions.lean). The actual nonempty closed convex domain and attainment of the integral's minimum are explicit; the integrable anchor in PopulationLossOn is equivalent, by its integrable theorem, to finiteness at all feasible points.

[`LastIterate.PopulationLossOn`](../LastIterate/PopulationRisk.lean), [`LastIterate.populationRisk`](../LastIterate/PopulationRisk.lean), [`LastIterate.excessRisk`](../LastIterate/PopulationRisk.lean). The law and jointly measurable on-domain loss, its per-sample convexity, uniform Lipschitz bound, integral and excess above the feasible infimum.

[Proof note](notes/additional-arguments.txt). The actual integral on H under the common law; joint measurability on H x Z and one integrable feasible anchor imply all feasible slices integrable. Attainment and closedness are not inferred from boundedness.

<a id="population-regular"></a>
### `population:regular` · unboxed

Integrability at one point suffices; population risk is convex and G-Lipschitz.

Statement: [L304–312](../paper/main.tex#L304). Argument or source context: [L304–312](../paper/main.tex#L304).

[`LastIterate.PopulationLossOn.integrable`](../LastIterate/PopulationRisk.lean), [`LastIterate.PopulationLossOn.convexOn`](../LastIterate/PopulationRisk.lean), [`LastIterate.PopulationLossOn.lipschitzOnWith`](../LastIterate/PopulationRisk.lean), [`LastIterate.PopulationLossOn.abs_risk_sub_le`](../LastIterate/PopulationRisk.lean). Integral on feasible domain, anchor integrable, under finite/probability measure as appropriate. See the population-risk proof note.

[Proof note](notes/population-risk.txt). An integrable anchor and the pointwise uniform Lipschitz bound give fixed-slice integrability; integration on the feasible domain preserves convexity and the same Lipschitz bound. Specialize the real normed space to Euclidean space.

Proof inputs:

- [`model:data`](#model-data) — Risk regularity (premise, [L304–311](../paper/main.tex#L304)): Use uniform sample Lipschitz domination from the reference point and integrate convexity and differences.

<a id="population-empirical"></a>
### `population:empirical` · unboxed

Every realized empirical risk, the average of the observed sample functions, is convex and has the same Lipschitz constant.

Statement: [L314–316](../paper/main.tex#L314). Argument or source context: [L314–316](../paper/main.tex#L314).

[`LastIterate.FiniteSum.empirical`](../LastIterate/Applications/FiniteSum.lean). For each sample with any repetitions and k>0, the actual finite average is convex on H and G-Lipschitz, with no claim that an ERM exists.

[Proof note](notes/independent-final-reading.txt). The actual average for any realized list is convex and G-Lipschitz on H; no minimizer of the empirical risk is asserted.

Proof inputs:

- [`population:regular`](#population-regular) — Convex Lipschitz empirical objective (specialization, [L314–316](../paper/main.tex#L314)): View a fixed observed sample as a finite list, apply population regularity under the uniform index law, and identify its integral with the arithmetic mean.

<a id="model-update"></a>
### `model:update` · premise

Independent seed, adapted measurable convex model, simultaneous lower and upper model bounds, positive constant step, prescribed initial distance.

Statement: [L329–379](../paper/main.tex#L329). Argument or source context: [L329–379](../paper/main.tex#L329).

[`LastIterate.Paper.ModelInput`](../LastIterate/PaperAssumptions.lean). All joint measurability, lower semicontinuity and adaptation requirements, fresh iid observations with independent initial information, deterministic start, distance and step. model_run derives the simultaneous one-step event, not an extra assumption.

[`LastIterate.ProximalModelStep`](../LastIterate/OneStep.lean). The deterministic realization: feasibility, convexity, true constrained minimization of the quadratic-regularized model, and both bounds simultaneously at all comparators.

[Proof note](notes/additional-arguments.txt). The same observations, filtration, positive step, joint random-model measurability and lower/upper model inequalities. Lower semicontinuity is used for well-posedness and need not be imposed a second time once the minimizer already exists.

<a id="prob-seed-family"></a>
### `prob:seed-family` · proof-ingredient

The independent seed and mutually independent observations form one independent family of sigma-fields.

Statement: [L330–335](../paper/main.tex#L330). Argument or source context: [L1881–1881](../paper/main.tex#L1881).

[`LastIterate.iIndep_with_seed`](../LastIterate/History.lean). The independent seed and mutually independent observations form one independent family of sigma-fields.

[Proof note](notes/proof-route-details.txt). Disjoint history and fresh-observation subsets of this family are independent.

<a id="app-sandwich"></a>
### `app:sandwich` · unboxed

Any measurable convex model between a bounded supporting plane and the loss satisfies the model inequalities.

Statement: [L355–399](../paper/main.tex#L355). Argument or source context: [L355–399](../paper/main.tex#L355).

[`LastIterate.ClassicalSteps.sandwich`](../LastIterate/Applications/ClassicalSteps.lean), [`LastIterate.ClassicalSteps.projected_model`](../LastIterate/Applications/ClassicalSteps.lean), [`LastIterate.ClassicalSteps.exact_model`](../LastIterate/Applications/ClassicalSteps.lean). Cauchy-Schwarz on the bounded relative supporting plane implies the actual lower side; the upper side is unchanged. Completing the square identifies genuine Euclidean projection over H and the exact loss model requires only on-domain Lipschitzness.

[Proof note](notes/applications-secondary-review.txt). Norm at most G for the current support and the two pointwise comparisons on H imply the required lower Lipschitz cone and upper sample model. The application stipulates a measurable model and actual minimizing next iterate.

Proof inputs:

- [`model:update`](#model-update) — Model eligibility (premise, [L355–399](../paper/main.tex#L355)): The bounded supporting slope controls the lower side of a sandwiched model.

<a id="ext-beck-existence"></a>
### `ext:beck-existence` · external-input

Specialized existence and uniqueness of the strongly convex penalized finite model (Beck 5.25(a)); the closed-domain lower-cone hypotheses are the actual ones.

Statement: [L359–365](../paper/main.tex#L359). Argument or source context: [L359–365](../paper/main.tex#L359).

[`LastIterate.existsUnique_modelStep`](../LastIterate/ProxExistence.lean). This is the actual constrained minimization under the manuscript's lower cone, positive eta, lower semicontinuity and convexity; not an assumption of a project axiom.

[Proof note](notes/model-and-oracle-bridges.txt). The actual finite model plus quadratic has the asserted minimizer; coercivity and lower semicontinuity on the closed domain establish the cited specialization.

<a id="update-wellposed"></a>
### `update:wellposed` · unboxed

Existence, uniqueness and adapted measurability via coercivity, dense relative-interior search and strong convexity.

Statement: [L363–367](../paper/main.tex#L363). Argument or source context: [L363–367](../paper/main.tex#L363).

[`LastIterate.exists_relInterior_search`](../LastIterate/MeasurableProx.lean), [`LastIterate.exists_measurable_modelStep`](../LastIterate/MeasurableProx.lean), [`LastIterate.exists_adapted_model_path`](../LastIterate/MeasurableProx.lean). A fixed countable search in the relative interior, convergence by the three-point inequality, and finite induction construct measurable exact updates on the original sigma-fields. Valid on every realization with the manuscript model bounds; no completion or measurable-good-set assumption.

[Proof note](notes/measurable-update.txt). Set each information sigma-field equal to sample-and-seed history; Fin n is represented by indices i<n. The path is measurable without completing that sigma-field and its update is unique on every good realization, hence almost surely as in the paper. The countable search uses the relative, not ambient, interior.

Proof inputs:

- [`model:update`](#model-update) — Proximal minimizer and measurable search (premise, [L363–367](../paper/main.tex#L363)): The actual model's lower cone and closed convex domain give unique minimization and the measurable dense-search approximation converges.
- [`ext:beck-existence`](#ext-beck-existence) — Existence and uniqueness (external, [L363–367](../paper/main.tex#L363)): Use the actual closed-domain strongly convex minimizer; the measurable search then converges.

<a id="population-degenerate"></a>
### `population:degenerate` · clause

Returning the deterministic starting point has zero excess if D or G vanishes; no assertion that every update remains optimal.

Statement: [L379–379](../paper/main.tex#L379). Argument or source context: [L371–379](../paper/main.tex#L371).

[`LastIterate.PopulationLossOn.zero_initial_when_degenerate`](../LastIterate/Applications/FreshRisk.lean). Deterministic public output W0 has zero excess, since its gap is nonnegative and bounded by GD.

[Proof note](notes/independent-final-reading.txt). A constant public output is statistically optimal if either scale vanishes. No claim about the subsequent behavior of all adapted updates.

Proof inputs:

- [`population:nearest`](#population-nearest) — Trivial feasible output at a zero scale (ingredient, [L371–379](../paper/main.tex#L371)): The nearest attained minimizer and population Lipschitzness bound the starting excess by GD.

<a id="app-ambient-extension"></a>
### `app:ambient-extension` · unboxed

The on-domain sample loss admits one jointly measurable finite convex G-Lipschitz extension to all of Euclidean space, agreeing at every feasible point and observation; the deterministic constraint remains inside the prox.

Statement: [L390–394](../paper/main.tex#L390). Argument or source context: [L390–394](../paper/main.tex#L390).

[`LastIterate.PopulationLossOn.ambient_extension`](../LastIterate/ModelBridges/AmbientExtension.lean), [`LastIterate.PopulationLossOn.ambient_population`](../LastIterate/ModelBridges/AmbientExtension.lean), [`LastIterate.PopulationLossOn.ambient_support_of_relative`](../LastIterate/ModelBridges/AmbientExtension.lean), [`LastIterate.PopulationLossOn.ambient_risk_agrees`](../LastIterate/ModelBridges/AmbientExtension.lean). Jointly measurable actual loss, arbitrary measurable observations, no compactness, with the same G, original integrable anchor and exact agreement on H.

[Proof note](notes/model-and-oracle-bridges.txt). For positive G use the infimum of loss(u,z)+G dist(x,u) over feasible u. Convexity and the countable dense formula give the exact extension for any observation space; support and risk agreement are also verified.

Proof inputs:

- [`model:data`](#model-data) — Extend the actual sample losses (premise, [L390–394](../paper/main.tex#L390)): Preserve the on-domain hypotheses, measurable observations and single integrable anchor.

<a id="model-projected-form"></a>
### `model:projected-form` · unboxed

Completing the square for a bounded supporting affine model gives the actual Euclidean projection at the shifted old iterate.

Statement: [L395–424](../paper/main.tex#L395). Argument or source context: [L395–424](../paper/main.tex#L395).

[`LastIterate.ClassicalSteps.squared_translate`](../LastIterate/Applications/ClassicalSteps.lean), [`LastIterate.ClassicalSteps.projected_iff`](../LastIterate/Applications/ClassicalSteps.lean), [`LastIterate.ClassicalSteps.projected_model`](../LastIterate/Applications/ClassicalSteps.lean). Exact completed square and original constrained minimum, not projection of an unrelated proximal update.

[Proof note](notes/model-and-oracle-bridges.txt). The same completed square yields the exact constrained projection after dropping only terms independent of the variable.

<a id="models"></a>
### `models` · boxed

One-step inequality

Statement: [L437–447](../paper/main.tex#L437). Argument or source context: [L1421–1478](../paper/main.tex#L1421).
Restated at [L1419–1419](../paper/main.tex#L1419).

[`LastIterate.one_step`](../LastIterate/OneStep.lean), [`LastIterate.one_step_ae`](../LastIterate/OneStep.lean). For given model minimizers; AE is outside all times and feasible comparators. Does not itself construct an adapted random minimizer.

[Proof note](notes/one-step.txt). Instantiate the Hilbert space by Euclidean d-space, the abstract sample and model by the current observation and rule, and the model-step fields by feasibility, convexity, actual update and the two model inequalities. Independence and adaptation are unnecessary here. The exact eta^2 G^2 remainder and the simultaneous almost-sure quantifiers are unchanged.

Proof inputs:

- [`step:three`](#step-three) — One-step inequality (ingredient, [L1458–1477](../paper/main.tex#L1458)): Substitute the lower and upper model bounds into (12), then apply 2ab-b²<=a².
- [`model:update`](#model-update) — Loss vs model (premise, [L1449–1457](../paper/main.tex#L1449)): Test the lower bound at the new iterate and upper bound at the comparator.

<a id="step-hyp"></a>
### `step:hyp` · premise

Almost surely simultaneously for every time and every comparator. Abstract step hypothesis, not an assumed existence theorem or a restriction to model updates.

Statement: [L437–447](../paper/main.tex#L437). Argument or source context: [L437–447](../paper/main.tex#L437).

[`LastIterate.HasSteps`](../LastIterate/Trajectory.lean). All times strictly below the horizon and all feasible comparators; comparator may be chosen after seeing observations. The probability-one quantifier encloses this whole predicate in the run contract.

[`LastIterate.FiniteSampleRun`](../LastIterate/AverageExpectation.lean). On the real experiment the steps field places the entire HasSteps contract on one probability-one event, without requiring model generation.

[Proof note](notes/additional-arguments.txt). One full-measure event for every time and comparator, not a separate event for each comparator.

<a id="trajectory-motion"></a>
### `trajectory:motion` · unboxed

Displacement at one step is at most eta G.

Statement: [L450–459](../paper/main.tex#L450). Argument or source context: [L450–459](../paper/main.tex#L450).

[`LastIterate.HasSteps.motion`](../LastIterate/Trajectory.lean), [`LastIterate.modelSteps_ae`](../LastIterate/Trajectory.lean). Single-step motion and transfer from AE proximal model runs. The pathwise theorem does not require a particular learner.

[Proof note](notes/one-step.txt). Use the old iterate as comparator on the simultaneous event; nonnegative step and slope give the unsquared displacement bound ηG. No fresh independence is used here.

Proof inputs:

- [`step:hyp`](#step-hyp) — Single step (premise, [L450–458](../paper/main.tex#L450)): The previous iterate is a valid pathwise comparator; its loss difference vanishes.

<a id="trajectory-cap"></a>
### `trajectory:cap` · unboxed

Initial and pathwise risk caps DG and DG+t eta G squared.

Statement: [L460–479](../paper/main.tex#L460). Argument or source context: [L460–479](../paper/main.tex#L460).

[`LastIterate.HasSteps.population_excess_cap`](../LastIterate/Localization.lean). Actual population excess bound from the infimum distance and the single-step inequality, with both t and the additive constant unchanged.

[Proof note](notes/averaged-iterate.txt). At time zero the actual population risk is at most DG above its minimum. Triangle and the per-step movement bound give DG+tηG² through the last iterate.

Proof inputs:

- [`population:regular`](#population-regular) — Excess cap (ingredient, [L460–476](../paper/main.tex#L460)): Use Lipschitzness relative to a minimizer and along the path.
- [`trajectory:motion`](#trajectory-motion) — Excess cap (ingredient, [L469–478](../paper/main.tex#L469)): Triangle inequality bounds displacement by the sum of t single-step lengths.

<a id="avg-raw-fresh"></a>
### `avg:raw-fresh` · clause

The old iterate is independent of the next sample; the uncentered fresh loss is integrable and conditionally unbiased for its population risk.

Statement: [L490–497](../paper/main.tex#L490). Argument or source context: [L490–497](../paper/main.tex#L490).

[`LastIterate.FiniteSampleRun.raw_fresh_risk`](../LastIterate/Applications/FreshRisk.lean). Independence of the old iterate and current observation, original-integrable raw loss and exact conditional unbiasedness given the actual prefix and independent seed. Only a single integrable anchor in PopulationLossOn.

[Proof note](notes/independent-final-reading.txt). Same finite iid/seed experiment, integrable raw loss from one anchor, equality of its conditional expectation to the actual population risk at the old hypothesis.

Proof inputs:

- [`avg:history`](#avg-history) — Old iterate and incoming sample (ingredient, [L490–497](../paper/main.tex#L490)): Independence from the full prefix and seed implies the conditional substitution.
- [`population:regular`](#population-regular) — The uncentered loss is genuinely integrable (ingredient, [L490–497](../paper/main.tex#L490)): A single finite integrable anchor and the bounded finite-horizon motion justify the raw expectation.

<a id="bg-avg-history"></a>
### `bg:avg-history` · background

Related average-iterate results and their hypotheses in Asi--Duchi, Davis--Drusvyatskiy, and Liu et al.; the shifted-average consequence proved here is separately mapped.

Statement: [L497–518](../paper/main.tex#L497). Argument or source context: [L497–518](../paper/main.tex#L497).

<a id="avg-shifted-identity"></a>
### `avg:shifted-identity` · proof-ingredient

The shifted average minus the original average equals (W_n-W_0)/n; triangle inequality bounds that endpoint displacement by the sum of displacements.

Statement: [L504–512](../paper/main.tex#L504). Argument or source context: [L502–514](../paper/main.tex#L502).

[`LastIterate.shifted_average_sub`](../LastIterate/ModelBridges/ShiftedAverage.lean), [`LastIterate.endpoint_displacement_le_sum`](../LastIterate/ModelBridges/ShiftedAverage.lean). Zero-based implementation agrees with both n-term sums; exact telescoping and triangle bound.

[Proof note](notes/model-and-oracle-bridges.txt). The n old and n new summands cancel except W_n and W_0; induction applies the triangle inequality to the true path.

<a id="avg-shifted-risk"></a>
### `avg:shifted-risk` · unboxed

The full displayed absolute-risk comparison and all intermediate inequalities hold on the simultaneous one-step event, yielding eta G squared.

Statement: [L504–515](../paper/main.tex#L504). Argument or source context: [L502–515](../paper/main.tex#L502).

[`LastIterate.HasSteps.shifted_average_chain`](../LastIterate/ModelBridges/ShiftedAverage.lean), [`LastIterate.FiniteSampleRun.shifted_average_risk_ae`](../LastIterate/ModelBridges/ShiftedAverage.lean). The original population risk, same original path, and all intermediate inequalities on its probability-one event.

[Proof note](notes/model-and-oracle-bridges.txt). The actual two feasible averages, the exact endpoint identity, uniform risk Lipschitzness, and (5) give the displayed chain with coefficient one.

Proof inputs:

- [`population:regular`](#population-regular) — Lipschitz population risk (ingredient, [L504–510](../paper/main.tex#L504)): Apply its original G-Lipschitz bound to the two feasible averages.
- [`avg:shifted-identity`](#avg-shifted-identity) — Endpoint difference (ingredient, [L504–512](../paper/main.tex#L504)): Subtract the averages and bound the remaining two endpoints by the step-length sum.
- [`trajectory:motion`](#trajectory-motion) — Displacement by the one-step inequality (ingredient, [L502–514](../paper/main.tex#L502)): Each of the n distances is at most eta G.

<a id="avg-shifted-guarantees"></a>
### `avg:shifted-guarantees` · unboxed

Both average guarantees transfer to the post-update average on the very same iid experiment, with explicit 3/2 coefficient of eta G squared in mean and uniform PAC constant 19.

Statement: [L516–516](../paper/main.tex#L516). Argument or source context: [L502–516](../paper/main.tex#L502).

[`LastIterate.PopulationLossOn.shifted_average_guarantees`](../LastIterate/ModelBridges/ShiftedAverage.lean). Same eta, D,G, horizon and law as Proposition 2, no restriction to model minimizers; transfer of both mean and actual PAC event.

[Proof note](notes/model-and-oracle-bridges.txt). Transfer the certified mean plus eta G squared and the certified PAC good event using log(e/delta)>=1, so 19 is sufficient. This does not change the original average definition or its sharper coefficient.

Proof inputs:

- [`avg:shifted-risk`](#avg-shifted-risk) — Transfer the same experiment (ingredient, [L502–516](../paper/main.tex#L502)): Bound the post-update excess above by the pre-update excess plus eta G squared on one full-measure event.
- [`avg`](#avg) — Both original average guarantees (ingredient, [L516–516](../paper/main.tex#L516)): Invoke the actual expectation and PAC theorem on the pre-update average before transferring it.

<a id="avg"></a>
### `avg` · boxed

Average-iterate guarantees

Statement: [L524–546](../paper/main.tex#L524). Argument or source context: [L1530–1762](../paper/main.tex#L1530).
Restated at [L1528–1528](../paper/main.tex#L1528).

[`LastIterate.PopulationLossOn.average_guarantees`](../LastIterate/AveragePAC.lean). Single theorem for both clauses on one arbitrary adapted run; no bounded-domain or gradient-oracle hypothesis. The average is of W_0 through W_(n-1).

[Proof note](notes/averaged-iterate.txt). Apply to the actual finite independent sample with independent learner seed, original closed convex domain, attained risk minimum and initial infimum-distance bound. The old-iterate average, expectation constants 1/2 and the confidence quantifiers agree; C=18 instantiates only an unspecified universal constant. The source's finite Euclidean spaces have the required properness and second countability.

Proof inputs:

- [`avg:mean`](#avg-mean) — Mean clause (assembly, [L1609–1615](../paper/main.tex#L1609)): The tower argument gives the stated finite-constant expectation bound.
- [`avg:pac`](#avg-pac) — PAC clause (assembly, [L1722–1761](../paper/main.tex#L1722)): Remove the stop and absorb the mixed term in the claimed universal-constant PAC rate.
- [`population:nearest`](#population-nearest) — Distance assumption (ingredient, [L1531–1533](../paper/main.tex#L1531)): Choose one fixed minimizer realizing the prescribed distance for both mean and PAC arguments.

<a id="avg-mean"></a>
### `avg:mean` · clause

Expected bound on averaged iterates, separately from PAC.

Statement: [L524–532](../paper/main.tex#L524). Argument or source context: [L1598–1615](../paper/main.tex#L1598).

[`LastIterate.PopulationLossOn.expected_average_le`](../LastIterate/AverageExpectation.lean). Full exact expectation clause of avg from iid sample, independent seed, joint history adaptation and pathwise steps. Does not prove the PAC clause or the entire proposition.

[Proof note](notes/averaged-iterate.txt). Integrate Jensen, replace the old risk gaps by expectations of their observed differences, and telescope. The hypothesis is the adapted simultaneous one-step inequality, not an exact update.

Proof inputs:

- [`avg:observed`](#avg-observed) — Expected average (ingredient, [L1609–1615](../paper/main.tex#L1609)): Bound the expectation of the observed empirical sum by its pathwise comparator bound.
- [`avg:fresh`](#avg-fresh) — Expected average (ingredient, [L1605–1610](../paper/main.tex#L1605)): Replace predictable population excess by conditional expectation of observed difference, then use tower.
- [`avg:jensen`](#avg-jensen) — Expected average (ingredient, [L1599–1605](../paper/main.tex#L1599)): Risk at the averaged pre-update hypotheses is no greater than their average risk.

<a id="avg-pac"></a>
### `avg:pac` · clause

Stopped martingale and excursion yield the averaged-iterate confidence bound.

Statement: [L533–546](../paper/main.tex#L533). Argument or source context: [L1617–1762](../paper/main.tex#L1617).

[`LastIterate.PopulationLossOn.average_pac`](../LastIterate/AveragePAC.lean), [`LastIterate.FiniteSampleRun.average_quantile`](../LastIterate/AveragePAC.lean). Exact stopped-sum quantile with half-range GR, trajectory localization, union bound and Young inequality; numerical uniform C=18, valid even at delta=1.

[Proof note](notes/averaged-iterate.txt). The explicit universal constant 18 implies the source's unspecified C for every δ in (0,1); the integral replacement, stopped MGF, and use of the exit event are at the actual observations.

Proof inputs:

- [`avg:observed`](#avg-observed) — PAC average (ingredient, [L1618–1635](../paper/main.tex#L1618)): Move the observed-loss sum out of the random deviations before concentration.
- [`avg:fresh`](#avg-fresh) — PAC average (ingredient, [L1637–1644](../paper/main.tex#L1637)): Difference of predictable risk and observed loss is a martingale difference.
- [`trajectory:excursion`](#trajectory-excursion) — PAC average (ingredient, [L1648–1657](../paper/main.tex#L1648)): Select a high-probability radius before constructing the predictable stopped sum.
- [`ext:hoeffding`](#ext-hoeffding) — Stopped concentration (external, [L1695–1706](../paper/main.tex#L1695)): Conditional range length controls the exponential moment; iterate and optimize Markov bound.
- [`avg:azuma-terminal`](#avg-azuma-terminal) — Exact constituent (ingredient, [L1695–1729](../paper/main.tex#L1695)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="avg-tuned-mean"></a>
### `avg:tuned-mean` · clause

At eta=D/(G sqrt n), expected excess of averaged iterates is at most DG/sqrt n.

Statement: [L549–561](../paper/main.tex#L549). Argument or source context: [L549–561](../paper/main.tex#L549).

[`LastIterate.PopulationLossOn.expected_average_tuned`](../LastIterate/AverageExpectation.lean). Expectation only, at positive canonical parameters; confidence tuning is not claimed.

[Proof note](notes/averaged-iterate.txt). At the prescribed positive D/(G√n) the two summands of the mean bound are exactly half the claimed DG/√n.

Proof inputs:

- [`avg:mean`](#avg-mean) — Expected tuned rate (ingredient, [L549–561](../paper/main.tex#L549)): Substitute the positive canonical stepsize and balance the two terms.

<a id="avg-tuning"></a>
### `avg:tuning` · unboxed

Stepsizes optimized separately for expectation and prescribed confidence, including cap for very small confidence.

Statement: [L549–590](../paper/main.tex#L549). Argument or source context: [L549–590](../paper/main.tex#L549).
Also at [L223–231](../paper/main.tex#L223): Same two rates for the averaged iterate with universal constants.

[`LastIterate.MinimaxUpper.expected_upper`](../LastIterate/Lower/MinimaxUpper.lean), [`LastIterate.MinimaxUpper.quantile_upper`](../LastIterate/Lower/MinimaxUpper.lean), [`LastIterate.MinimaxUpper.extreme_cap`](../LastIterate/Lower/MinimaxUpper.lean), [`LastIterate.MinimaxUpper.minimax_all`](../LastIterate/Lower/MinimaxUpper.lean). The two tuned step sizes have their own explicit learner witnesses. The more general underlying arbitrary-run estimates are avg:tuned-mean and avg:tuned-pac. The deterministic extreme-confidence cap is 2DG; the affine lower bound proves the comparison with best possible rates.

[Proof note](notes/minimax-upper.txt). The same averaged algorithm attains the mean rate and its analogous confidence-tuned algorithm the capped quantile rate. The matching statistical lower comparison has the confidence range of the manuscript's lower bounds, not δ near one.

Proof inputs:

- [`trajectory:cap`](#trajectory-cap) — Extreme confidence (ingredient, [L569–580](../paper/main.tex#L569)): Use deterministic bound when the logarithm is at least n.
- [`sharp:affine`](#sharp-affine) — Optimality (ingredient, [L589–590](../paper/main.tex#L589)): All-learners two-point lower bounds match tuned mean and PAC rates.
- [`avg:tuned-mean`](#avg-tuned-mean) — Mean tuning (assembly, [L549–561](../paper/main.tex#L549)): This is the expectation branch; the following PAC argument chooses a different stepsize.
- [`avg:tuned-pac`](#avg-tuned-pac) — PAC tuning (assembly, [L562–588](../paper/main.tex#L562)): Combine the confidence-dependent and pathwise regimes before comparing the rate to lower bounds.
- [`avg:mean`](#avg-mean) — Tuning (ingredient, [L549–568](../paper/main.tex#L549)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`avg:pac`](#avg-pac) — Tuning (ingredient, [L549–568](../paper/main.tex#L549)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="avg-tuned-pac"></a>
### `avg:tuned-pac` · clause

At the prescribed-confidence step, the PAC bound has the minimum of 1 and sqrt(log(e/delta)/n), including the extreme-confidence branch.

Statement: [L562–588](../paper/main.tex#L562). Argument or source context: [L562–588](../paper/main.tex#L562).

[`LastIterate.PopulationLossOn.average_pac_tuned`](../LastIterate/AverageTuning.lean). Same prescribed-confidence stepsize and both confidence regimes; constant 36. This does not assert confidence-independent tuning or a minimax lower bound.

[Proof note](notes/averaged-iterate.txt). Prescribe D/(G√(n log(e/δ))) before the run. The actual-path cap handles log(e/δ)≥n; combining it with the exponential tail gives 36DG times the displayed minimum.

Proof inputs:

- [`avg:pac`](#avg-pac) — Prescribed-confidence tuning (ingredient, [L562–568](../paper/main.tex#L562)): Substitute the log-dependent stepsize in the probability bound for the averaged iterate.
- [`trajectory:cap`](#trajectory-cap) — Extreme confidence (ingredient, [L569–583](../paper/main.tex#L569)): For log(e/delta) at least n, Jensen plus the deterministic cap gives at most 2DG.

<a id="intro-average-conf"></a>
### `intro:average-conf` · unboxed

Statement of the failure of law-, sample- and confidence-independent constant-step tuning for the average on an unbounded domain.

Statement: [L592–596](../paper/main.tex#L592). Argument or source context: [L592–596](../paper/main.tex#L592).

[`LastIterate.ConfidenceScalar.average_confidence`](../LastIterate/Manuscript/AverageConfidence.lean). Same result as the appendix proposition.

[Proof note](notes/statistical-and-stopping-bridges.txt). Exact proposition on the unbounded domain, not a bound for only deterministic eta.

<a id="avg-single-learner"></a>
### `avg:single-learner` · construction

Construct the single law-blind learner realizing the restricted-domain upper bounds for every confidence, rather than choosing paths after the sampling law.

Statement: [L597–602](../paper/main.tex#L597). Argument or source context: [L549–602](../paper/main.tex#L549).

[`LastIterate.MinimaxRestricted.single_learner`](../LastIterate/Lower/MinimaxRestricted.lean). The existential algorithm for the known-D paragraph: one full learner, no sampling law in its input, mean <= DG/sqrt(n) and all upper quantiles <= 4 times the capped rate. This is not a distinct witness for every confidence.

[Proof note](notes/minimax-upper.txt). The single procedure runs a publicly constructed sample proximal map on the ball intersection, then averages. Its output is feasible for the original input, the optimum is unchanged, and the quantifier over confidence is inside the statement for this learner.

Proof inputs:

- [`avg:single-step`](#avg-single-step) — Law-blind learner (construction, [L598–601](../paper/main.tex#L598)): Instantiate the confidence-independent restricted-domain bound with the same public exact sample-prox rule on every valid instance.
- [`update:wellposed`](#update-wellposed) — Measurable update rule (construction, [L598–601](../paper/main.tex#L598)): Apply the measurable construction with the public loss, before specifying any hidden sampling law.

<a id="avg-single-step"></a>
### `avg:single-step` · unboxed

Known D permits restricting H to a ball to tune the average once for all confidence levels.

Statement: [L597–602](../paper/main.tex#L597). Argument or source context: [L597–602](../paper/main.tex#L597).

[`LastIterate.PopulationLossOn.average_confidence_independent`](../LastIterate/RestrictedAverage.lean). One run for all delta at fixed eta=D/(G sqrt n) on the actual ball intersection. Proves equality of original and restricted optima; unit mean constant and PAC constant 4 including the cap. Uses concentration on the whole sample space, with no exit event.

[Proof note](notes/averaged-iterate.txt). The restricted procedure and eta are fixed before confidence is quantified; the expected and confidence guarantees concern the original risk infimum. The cap has constant 4 uniformly over confidence. It is the prescribed restricted-domain procedure, not a claim for the original unbounded trajectory.

Proof inputs:

- [`population:nearest`](#population-nearest) — Restricted domain (ingredient, [L597–601](../paper/main.tex#L597)): Original risk minimum is attained inside the known-radius ball.
- [`ext:hoeffding`](#ext-hoeffding) — Unstopped concentration (external, [L599–601](../paper/main.tex#L599)): The uniform 2D distance bound allows the centered-loss conditional exponential bound on every history.
- [`avg:tuned-mean`](#avg-tuned-mean) — Expectation on the restricted domain (specialization, [L598–601](../paper/main.tex#L598)): Apply the already tuned expected-risk theorem after proving the two optimum values are equal.
- [`avg:azuma-terminal`](#avg-azuma-terminal) — Single-step tuning (ingredient, [L599–601](../paper/main.tex#L599)): The single-step tuned result repeats the observed-loss and martingale argument with its own deterministic step. The full PAC conclusion is not a premise.
- [`avg:observed`](#avg-observed) — Single-step tuning (ingredient, [L599–601](../paper/main.tex#L599)): The single-step tuned result repeats the observed-loss and martingale argument with its own deterministic step. The full PAC conclusion is not a premise.

<a id="bg-optimization-history"></a>
### `bg:optimization-history` · background

Rates and oracle-model lower bounds cited in the related stochastic optimization setting; these are not invoked to prove the main statistical theorem.

Statement: [L617–625](../paper/main.tex#L617). Argument or source context: [L617–625](../paper/main.tex#L617).
Also at [L234–234](../paper/main.tex#L234): The planar numerical oracle lower bound is cited from a separate observation model; it is not proved by the statistical nonrepresentability example.

<a id="oracle-statistical-inclusion"></a>
### `oracle:statistical-inclusion` · unboxed

For every admissible history-measurable projected sample supporting vector the conditional mean is a norm-bounded support of the original population risk, simultaneously for all feasible comparators; it is also a global support after the concrete ambient extension.

Statement: [L626–641](../paper/main.tex#L626). Argument or source context: [L626–641](../paper/main.tex#L626).

[`LastIterate.FiniteSampleRun.conditional_support_fixed`](../LastIterate/ModelBridges/OracleSupport.lean), [`LastIterate.FiniteSampleRun.conditional_sample_support`](../LastIterate/ModelBridges/OracleSupport.lean), [`LastIterate.FiniteSampleRun.conditional_ambient_support`](../LastIterate/ModelBridges/OracleSupport.lean). Conditional expectation on the full past including independent seed, with actual current-sample bounded support, for every feasible comparator on one full-measure event. The extension version also supports the ambient population objective globally.

[Proof note](notes/model-and-oracle-bridges.txt). Conditional support on the actual sample path at any date; first condition at each fixed comparator, then use a countable dense set and continuity. The global extension version preserves the exact constraint and the same sample subgradients. The reverse inclusion remains false by example:oracle-flat.

Proof inputs:

- [`avg:raw-fresh`](#avg-raw-fresh) — Condition on the old history (ingredient, [L626–630](../paper/main.tex#L626)): The conditional expectation of the old loss at the new sample is the actual population risk; a fixed comparator has the same population substitution.
- [`app:ambient-extension`](#app-ambient-extension) — Ambient formulation when needed (specialization, [L626–630](../paper/main.tex#L626)): The jointly measurable convex extension preserves all bounded relative supporting vectors, so the same conditional mean also supports its population risk.

<a id="example-oracle-flat"></a>
### `example:oracle-flat` · example

A centered sign oracle on the flat interval objective need not be realizable by supporting slopes of the same convex sample loss at two points.

Statement: [L627–641](../paper/main.tex#L627). Argument or source context: [L626–641](../paper/main.tex#L626).

[`LastIterate.OracleSeparation.oracle_unbiased_and_coefficients`](../LastIterate/OracleSeparation.lean), [`LastIterate.OracleSeparation.no_common_sample_representation`](../LastIterate/OracleSeparation.lean). The fair-sign oracle has zero mean at every x. The supports of any hypothetical common sample are monotone for the two test points, contradicting their marginal responses; no independence between the two candidate slopes is imposed.

[Proof note](notes/foundation-examples.txt). The fair sign is present only at negative queries, so the stochastic reply has mean zero for the constant objective. The two marked marginals violate monotonicity required of every common convex sample.

<a id="main"></a>
### `main` · boxed

Last-iterate guarantees

Statement: [L652–675](../paper/main.tex#L652). Argument or source context: [L1353–1412](../paper/main.tex#L1353).
Restated at [L1351–1351](../paper/main.tex#L1351).

[`LastIterate.last_iterate_complete`](../LastIterate/MainModels.lean). Both original units and one common constant, on every adapted finite iid one-step trajectory; separate model-generated specialization without assuming the one-step inequality.

[Proof note](notes/uniform-last-iterate.txt). Drop the optional separate model-generated converse specialization and the complementary probability formulation. The two original bounds hold on exactly the paper's adapted one-step experiment with the same positive constant.

Proof inputs:

- [`main:expected`](#main-expected) — Expected clause (assembly, [L1399–1410](../paper/main.tex#L1399)): Combines sharper bounded mean and cost of localization.
- [`main:pac`](#main-pac) — PAC clause (assembly, [L1382–1382](../paper/main.tex#L1382)): Union bound establishes unrestricted confidence estimate.
- [`models`](#models) — Model-generated trajectories (specialization, [L1353–1355](../paper/main.tex#L1353)): Suffices to prove the stronger theorem for abstract adapted one-step trajectories; model lemma supplies those steps on actual model runs.
- [`trajectory:excursion`](#trajectory-excursion) — Localization exit bound (ingredient, [L1360–1383](../paper/main.tex#L1360)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`units:expected`](#units-expected) — Bounds on the coupled learner (ingredient, [L1360–1410](../paper/main.tex#L1360)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`units:pac`](#units-pac) — Bounds on the coupled learner (ingredient, [L1360–1410](../paper/main.tex#L1360)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="main-expected"></a>
### `main:expected` · clause

Sharper expectation from bounded expectation, dimension-dependent localization, and Cauchy-Schwarz.

Statement: [L653–664](../paper/main.tex#L653). Argument or source context: [L1384–1410](../paper/main.tex#L1384).

[`LastIterate.last_iterate_expected`](../LastIterate/Main.lean). Original initial-distance bound with sharp dimension penalty, no bounded-domain premise. The path uses the bounded original-unit estimate, localization and true L2 exceptional-event cost.

[Proof note](notes/uniform-last-iterate.txt). The sharper d²/log(ed) mean is unconditional on the original initial-distance class. The method restores units and charges the bad event by Cauchy–Schwarz rather than integrating the coarse PAC bound as the final step.

Proof inputs:

- [`local:sharp-transfer`](#local-sharp-transfer) — Conditional transfer of the bounded sharp mean (ingredient, [L1391–1409](../paper/main.tex#L1391)): Take the dimension-calibrated localization radius and apply the normalized refined mean on the coupled run.
- [`local:ball`](#local-ball) — Localize with the dimension-dependent radius (ingredient, [L1391–1401](../paper/main.tex#L1391)): Apply the same coupling at a different radius, leaving agreement with the original path off exit intact.
- [`main:l2`](#main-l2) — Exit cost (ingredient, [L1391–1398](../paper/main.tex#L1391)): Cauchy-Schwarz multiplies the unrestricted second moment norm by sqrt(exit probability).
- [`trajectory:excursion`](#trajectory-excursion) — Sharper radius (ingredient, [L1391–1393](../paper/main.tex#L1391)): Set a proportional to sqrt(log(ed)) to obtain dimension-polynomially small exit probability.
- [`local:coupling`](#local-coupling) — No-exit term (construction, [L1393–1399](../paper/main.tex#L1393)): Compare original and localized terminal risks before bounding restricted expectation.
- [`units:expected`](#units-expected) — Sharper mean coefficient (ingredient, [L1399–1410](../paper/main.tex#L1399)): Use bounded-domain expected bound and absorb localization logarithm without losing d²/log(ed).

<a id="main-pac"></a>
### `main:pac` · clause

Use bounded-domain tail on coupled path and remove restriction with excursion estimate.

Statement: [L665–674](../paper/main.tex#L665). Argument or source context: [L1357–1382](../paper/main.tex#L1357).

[`LastIterate.last_iterate_confidence`](../LastIterate/Localization/Confidence.lean). Full confidence clause (main:pac), on arbitrary closed convex H, infimum distance to the set of actual minimizers, original B-P at the coupled iterate, both success and failure formulations with one universal constant.

[Proof note](notes/main-confidence.txt). InitialConfidence unfolds to the prescribed point, actual finite iid experiment and all-comparator update, arbitrary domain, initial infimum-distance bound, and the exact success probability 1-delta and rate with one universal constant.

Proof inputs:

- [`local:pac-room`](#local-pac-room) — Cost of localization (ingredient, [L1370–1381](../paper/main.tex#L1370)): The coupled tail and exit probability with this actual radius together pay the advertised threshold and probability.
- [`local:coupling`](#local-coupling) — Restricted trajectory (construction, [L1365–1373](../paper/main.tex#L1365)): Use same output on no-exit event and apply bounded-domain confidence to the auxiliary trajectory.
- [`local:ball`](#local-ball) — Pay for disagreement only on exit (ingredient, [L1369–1369](../paper/main.tex#L1369)): The cutoff radius bounds both the diameter of the restricted run and the mismatch probability.
- [`trajectory:excursion`](#trajectory-excursion) — Exit error (ingredient, [L1370–1381](../paper/main.tex#L1370)): Make first-exit probability at most half the confidence budget.
- [`units:pac`](#units-pac) — PAC coefficient (ingredient, [L1382–1382](../paper/main.tex#L1382)): Apply scaled tail with diameter twice localization radius and combine probabilities.

<a id="minimax-all"></a>
### `minimax:all` · unboxed

Worst case among all learners, mean and upper quantiles; upper and lower arguments have different witnesses.

Statement: [L704–718](../paper/main.tex#L704). Argument or source context: [L704–718](../paper/main.tex#L704).
Also at [L223–231](../paper/main.tex#L223): The two minimax benchmarks compared to these upper bounds.

[`LastIterate.MinimaxUpper.minimax_all`](../LastIterate/Lower/MinimaxUpper.lean). Matching unrestricted infimum–supremum for mean and upper quantile, same input classes for both sides. The mean constants are 1/32 and 1; the PAC constants are 1/8 and 36, with 0<delta<=1/8.

[Proof note](notes/minimax-upper.txt). Both infima range over the same original full-sample law-blind class; upper and lower suprema use the same instance type. The mean comparison is independent of delta (take delta=1/8). The PAC clause has precisely the paper's confidence interval and capped rate. Constants are explicit and universal.

Proof inputs:

- [`sharp:affine`](#sharp-affine) — Lower benchmarks (ingredient, [L704–705](../paper/main.tex#L704)): The two-point test applies without a one-pass restriction to arbitrary randomized learners.
- [`aux:statistical-lower`](#aux-statistical-lower) — Unrestricted lower half (ingredient, [L704–718](../paper/main.tex#L704)): Combine with attained upper benchmark.
- [`avg:mean`](#avg-mean) — Upper benchmarks (ingredient, [L704–716](../paper/main.tex#L704)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`avg:pac`](#avg-pac) — Upper benchmarks (ingredient, [L704–716](../paper/main.tex#L704)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="minimax-nonnegative"></a>
### `minimax:nonnegative` · unboxed

Shifting the specific common affine sample loss by DG preserves excess risk, so both statistical minimax rates hold over the nonnegative subclass, including algorithms defined only there.

Statement: [L719–719](../paper/main.tex#L719). Argument or source context: [L704–719](../paper/main.tex#L704).

[`LastIterate.Nonnegative.nonnegative_minimax`](../LastIterate/Manuscript/NonnegativeMinimax.lean). Actual restricted infima, exact additive offset and same statistical two-law experiment.

[Proof note](notes/statistical-and-stopping-bridges.txt). The affine testing instance is shifted by DG. The population optimum shifts by the same amount. Lower bounds quantify over all restricted full-sample learners; upper bounds restrict a concrete full learner.

Proof inputs:

- [`avg:mean`](#avg-mean) — Upper benchmark (ingredient, [L719–719](../paper/main.tex#L719)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`avg:pac`](#avg-pac) — Upper benchmark (ingredient, [L719–719](../paper/main.tex#L719)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`testing:seeded-law`](#testing-seeded-law) — Shift the testing losses (ingredient, [L719–719](../paper/main.tex#L719)): The common public-input experiment is shifted by DG and uses the very same two-law testing calculation. The unrestricted minimax result alone cannot imply a lower bound for a restricted class.
- [`testing:chosen-error`](#testing-chosen-error) — Shift the testing losses (ingredient, [L719–719](../paper/main.tex#L719)): The common public-input experiment is shifted by DG and uses the very same two-law testing calculation. The unrestricted minimax result alone cannot imply a lower bound for a restricted class.
- [`testing:separation-rate`](#testing-separation-rate) — Shift the testing losses (ingredient, [L719–719](../paper/main.tex#L719)): The common public-input experiment is shifted by DG and uses the very same two-law testing calculation. The unrestricted minimax result alone cannot imply a lower bound for a restricted class.

<a id="main-tuning"></a>
### `main:tuning` · unboxed

Prescribed-confidence and expectation optimizations of the last-iterate rates in fixed dimension.

Statement: [L721–728](../paper/main.tex#L721). Argument or source context: [L652–728](../paper/main.tex#L652).
Also at [L223–230](../paper/main.tex#L223): Prescribed-confidence and expected last-iterate rates, allowing d-dependent constants.

[`LastIterate.last_iterate_tuned`](../LastIterate/Tuned.lean). Both rates at the paper's two prescribed positive steps for arbitrary adapted one-step runs. The common constant depends only on d. Includes the pathwise cap at confidence with log(e/delta)>=n and the boundary n=1.

[Proof note](notes/additional-arguments.txt). Both prescribed steps in the actual unconstrained-in-diameter model; the upper cap is invoked exactly in the very-small-confidence regime.

Proof inputs:

- [`main`](#main) — Fixed dimension (ingredient, [L723–728](../paper/main.tex#L723)): Choose the displayed confidence/expectation steps in the full last-iterate guarantee.

<a id="cor-classical"></a>
### `cor:classical` · unboxed

Both actual projected subgradient and sample proximal point methods inherit the earlier last-iterate guarantees; the compiled statement is stronger.

Statement: [L730–740](../paper/main.tex#L730). Argument or source context: [L730–740](../paper/main.tex#L730).
Also at [L233–233](../paper/main.tex#L233): Application to the two named updates; the historical priority qualifier is not a kernel conclusion.

[`LastIterate.ClassicalSteps.classical_methods`](../LastIterate/Applications/Classical.lean). Both actual public methods exist. Universal last-iterate results with the two prescribed steps, all confidence levels, unrestricted minimax and positive fixed-step worst-case comparisons. Follows main and thm:sharp.

[Proof note](notes/statistical-and-stopping-bridges.txt). The classical Lean theorem proves fixed, tuned and worst-case claims. Only the inheritance of the last-iterate guarantees by the two specified updates is needed here.

Proof inputs:

- [`app:sandwich`](#app-sandwich) — Classical methods eligible (ingredient, [L730–731](../paper/main.tex#L730)): The two model extremes satisfy the model inequalities.
- [`main`](#main) — Upper bounds (ingredient, [L730–731](../paper/main.tex#L730)): Choose the two steps and apply the main theorem.
- [`trajectory:cap`](#trajectory-cap) — Confidence cap (ingredient, [L730–731](../paper/main.tex#L730)): For log(e/delta)>=n the terminal deterministic cap supplies the constant-order bound.
- [`minimax:all`](#minimax-all) — Statistical minimax optimality (ingredient, [L730–735](../paper/main.tex#L730)): Use the previously established universal statistical lower bounds.

<a id="bg-classical-history"></a>
### `bg:classical-history` · background

Prior projected-subgradient and finite-sum proximal convergence results, and novelty claims. New statistical corollary is separately mapped.

Statement: [L732–740](../paper/main.tex#L732). Argument or source context: [L732–740](../paper/main.tex#L732).

<a id="related-finite-sum"></a>
### `related:finite-sum` · unboxed

A uniformly sampled finite sum is a specialization of the iid statistical experiment: its objective is the arithmetic mean and the paper's tuned fixed-dimensional rate applies. The cited prior logarithmic upper bound is historical context.

Statement: [L739–740](../paper/main.tex#L739). Argument or source context: [L730–740](../paper/main.tex#L730).

[`LastIterate.FiniteSum.uniform_tuned`](../LastIterate/Applications/FiniteSum.lean), [`LastIterate.FiniteSum.risk_eq_average`](../LastIterate/Applications/FiniteSum.lean), [`LastIterate.FiniteSum.of_components`](../LastIterate/Applications/FiniteSum.lean). An actual uniform component law, iid sample stream, literal mean objective and one fixed-dimensional constant preceding the number of components and horizon. No assertion about reshuffling.

[Proof note](notes/independent-final-reading.txt). Independent uniformly drawn finite components, actual arithmetic mean and its infimum, and one positive d-dependent constant prior to both component count and sample horizon.

Proof inputs:

- [`main:tuning`](#main-tuning) — Specialize to independent uniform components (specialization, [L739–740](../paper/main.tex#L739)): Apply the tuned main result to the true finite-sum population and actual independent draws.

<a id="thm-sharp"></a>
### `thm:sharp` · boxed

Sharpness of the last-iterate guarantees

Statement: [L749–766](../paper/main.tex#L749). Argument or source context: [L4155–4270](../paper/main.tex#L4155).
Restated at [L4153–4153](../paper/main.tex#L4153).

[`LastIterate.Nonnegative.sharp_complete`](../LastIterate/Manuscript/NonnegativeSharp.lean). Both full and nonnegative-only learner classes, same worst mean/quantile scaling and constants.

[Proof note](notes/statistical-and-stopping-bridges.txt). The stated upper rates retain the same constants on both classes. The lower proof uses actual nonnegative clipped and slow witnesses; the theorem quantifies over both whole and restricted learner classes.

Proof inputs:

- [`sharp:small`](#sharp-small) — Lower clauses (ingredient, [L4267–4269](../paper/main.tex#L4267)): Two affine instances establish both the mean and quantile lower bounds.
- [`trajectory:cap`](#trajectory-cap) — Small step (ingredient, [L4158–4165](../paper/main.tex#L4158)): When n eta G<=D the pathwise bound is at most 2DG; reuse at extreme confidence.
- [`main:expected`](#main-expected) — Non-small steps (ingredient, [L4166–4169](../paper/main.tex#L4166)): Upper-bound mean by the unrestricted expectation clause.
- [`main:pac`](#main-pac) — Moderate confidence (ingredient, [L4168–4174](../paper/main.tex#L4168)): Use unrestricted PAC upper bound up to horizon-sized log and deterministic cap thereafter.

<a id="bg-det-history"></a>
### `bg:det-history` · background

Other deterministic subgradient history and cited worst-case results; the precise lower comparison used in this paper is a separate certified node.

Statement: [L796–811](../paper/main.tex#L796). Argument or source context: [L796–811](../paper/main.tex#L796).

<a id="dim-physical-best-step"></a>
### `dim:physical-best-step` · unboxed

The cited lower comparison eta G squared min(d,1+ln n) holds for the actual worst expected risk over admissible selections; the corresponding optimized lower bound is also proved for all positive steps.

Statement: [L812–825](../paper/main.tex#L812). Argument or source context: [L807–825](../paper/main.tex#L807).

[`LastIterate.Illustrations.physical_best_step`](../LastIterate/Illustrations/Dimension.lean), [`LastIterate.Illustrations.physical_tuned_witness`](../LastIterate/Illustrations/Dimension.lean), [`LastIterate.Illustrations.physical_rate_le_formula`](../LastIterate/Illustrations/Dimension.lean). Positive n,d,D,G. The same rate holds below the gap of a deterministic full-space example for each step and below the infimum over all positive steps of the actual worst mean.

[Proof note](notes/statistical-and-stopping-bridges.txt). The actual deterministic/full-space stationary-selector lower bound is stronger than the new explicit eta G squared height term and gives the optimized lower bound; the separate deterministic upper comparisons are cited literature context.

Proof inputs:

- [`ext:det`](#ext-det) — Optimize deterministic fixed-step lower bound (external, [L812–821](../paper/main.tex#L812)): The internally proved deterministic full-space fixed-step inequality is uniform in the step; optimize over all positive steps.

<a id="ext-det"></a>
### `ext:det` · external-input

The deterministic lower-bound specialization of the cited Theorems 3--4 and equation (5) that is needed in this manuscript, over genuine bounded measurable selectors. The proof is reconstructed internally; the entire external characterization is not asserted.

Statement: [L812–825](../paper/main.tex#L812). Argument or source context: [L807–825](../paper/main.tex#L807).

[`LastIterate.Dimension.dim_full`](../LastIterate/Dimension/Full.lean). Internally certified deterministic fixed-step lower bound c=1/1600 on the actual full-space subclass, with the same population risk and bounded stationary measurable selectors.

[Proof note](notes/matching-regimes.txt). The exact fixed-step lower bound used to deduce the cited optimized order is proved internally in Dimension.dim_full; the broader external characterization is not made an axiom.

<a id="dim-matching-regimes"></a>
### `dim:matching-regimes` · unboxed

For the best constant step of the explicit method, fixed dimension gives DG/sqrt n up to dimension-only constants; when d is at least a fixed positive multiple of 1+log n the uniform rate is DG sqrt((1+log n)/n).

Statement: [L870–875](../paper/main.tex#L870). Argument or source context: [L812–875](../paper/main.tex#L812).

[`LastIterate.Illustrations.matching_regimes`](../LastIterate/Illustrations/Regimes.lean), [`LastIterate.Illustrations.best_sandwich`](../LastIterate/Illustrations/Regimes.lean). Explicit two-sided inequalities on the same infimum of worst-case mean risk. One K works simultaneously for all dimensions, n, D and G. Both comparisons retain the n and D,G scaling.

[Proof note](notes/matching-regimes.txt). For fixed d the lower coefficient is 1/1600 and the upper coefficient is K sqrt(d squared / log(ed)). For any c in (0,1], if d is at least c(1+log n), the lower and upper coefficients of DG sqrt((1+log n)/n) are sqrt(c)/1600 and K; for a threshold constant above one use c=1. The matched risk is an actual infimum over positive steps of a supremum over data and stationary selectors.

Proof inputs:

- [`dim:physical-best-step`](#dim-physical-best-step) — Nonasymptotic lower rate for the optimized risk (ingredient, [L870–875](../paper/main.tex#L870)): Compare the displayed deterministic lower bound with the tuned spectral upper bound for the same algorithm class.
- [`spectral:global`](#spectral-global) — Tuned horizon-sensitive upper bound (ingredient, [L870–875](../paper/main.tex#L870)): Use the upper bound with B and compare it with min(d,1+log n).

<a id="open-dimension"></a>
### `open:dimension` · open

Conjectured universal constant-step upper curve D squared/(n eta)+eta G squared min(d,1+log n) for projected stochastic subgradient updates; not asserted.

Statement: [L876–887](../paper/main.tex#L876). Argument or source context: [L876–887](../paper/main.tex#L876).

<a id="prox-deterministic-sharp"></a>
### `prox:deterministic-sharp` · external-comparison

The deterministic proximal point estimate cited from Taylor et al. has exact coefficient one quarter. Consequently deterministic losses alone cannot rule out the proposed dimension-free stochastic upper bound; the matching example is additional certified material.

Statement: [L891–897](../paper/main.tex#L891). Argument or source context: [L891–906](../paper/main.tex#L891).

[`LastIterate.ExactProximalRun.sharp_comparator`](../LastIterate/Exact/SharpDeterministic.lean), [`LastIterate.ExactProximalRun.sharp_attained`](../LastIterate/Exact/SharpDeterministic.lean). Constant-step sharp upper plus a matching one-dimensional feasible affine example. Not a claim about variable steps or the external performance-estimation certificate.

[Proof note](notes/deterministic-sharp-and-mean.txt). The quoted deterministic sharp coefficient is one quarter; it is attained in dimension one.

<a id="open-exact"></a>
### `open:exact` · open

Conjectured dimension-independent expected constant-step curve for exact stochastic proximal point; not asserted.

Statement: [L899–906](../paper/main.tex#L899). Argument or source context: [L890–906](../paper/main.tex#L890).

<a id="intro-constant-conf"></a>
### `intro:constant-conf` · unboxed

Both asymptotic costs for the actual bounded last-iterate uniform optimization problem.

Statement: [L910–919](../paper/main.tex#L910). Argument or source context: [L910–919](../paper/main.tex#L910).

[`LastIterate.ConstantConfidence.constant_confidence_cost`](../LastIterate/Manuscript/ConstantMain.lean). Same result as the appendix proposition.

[Proof note](notes/statistical-and-stopping-bridges.txt). The actual bounded class and both methods, not optimization of an upper bound alone.

<a id="app-truncated"></a>
### `app:truncated` · unboxed

A measurable real sample lower bound gives the truncated model and the capped Polyak formula when the unconstrained candidate is feasible, including the zero-slope case. For the particular choice of the sample infimum one also needs a samplewise lower bound.

Statement: [L936–984](../paper/main.tex#L936). Argument or source context: [L936–995](../paper/main.tex#L936).

[`LastIterate.Applications.trunc_sandwich`](../LastIterate/Applications/Truncated.lean), [`LastIterate.Applications.truncated_minimum`](../LastIterate/Applications/Truncated.lean), [`LastIterate.Applications.truncated_feasible`](../LastIterate/Applications/Truncated.lean), [`LastIterate.Applications.truncated_zero`](../LastIterate/Applications/Truncated.lean). Max of the exact supporting affine function and sample lower bound, true scalar cap formula including the feasible-constraint and zero-slope cases.

[`LastIterate.PopulationLossOn.sample_infimum_measurable`](../LastIterate/ManuscriptDetails.lean). For samplewise bounded-below losses the real infimum over the nonempty feasible set is measurable in the observation and is a common lower bound at every feasible hypothesis; no uniform-in-z floor is assumed.

[Proof note](notes/applications-secondary-review.txt). For feasible uncapped minimizers use min(eta,(loss-c)/norm(g)^2); g=0 leaves the point fixed. An infeasible unconstrained formula is not claimed to solve the constrained problem.

Proof inputs:

- [`app:sandwich`](#app-sandwich) — Truncation is admissible (ingredient, [L954–958](../paper/main.tex#L954)): Maximum of the supporting plane and a known sample lower bound stays between plane and loss.

<a id="bg-polyak-history"></a>
### `bg:polyak-history` · background

Identification of capped stepsize conventions and related convergence results for Polyak methods; the actual scalar cap formula is proved at app:truncated.

Statement: [L985–994](../paper/main.tex#L985). Argument or source context: [L985–994](../paper/main.tex#L985).

<a id="app-bundle"></a>
### `app:bundle` · unboxed

Include a bounded current supporting plane and take a measurable maximum of sample minorants.

Statement: [L997–1009](../paper/main.tex#L997). Argument or source context: [L997–1015](../paper/main.tex#L997).

[`LastIterate.Applications.bundle_model`](../LastIterate/Applications/Bundle.lean), [`LastIterate.Applications.bundle_range`](../LastIterate/Applications/Bundle.lean). Arbitrary finite collection retaining the current support, all evaluated on one sample. Proves the maximum, convexity and original model constraints; no separate sample or fixed number of planes.

[Proof note](notes/applications-secondary-review.txt). The distinguished current plane is included via the fold base even for an empty auxiliary list; any number of convex minorants of the same observation are allowed. The text expressly assumes measurability of the chosen rule at the application step.

Proof inputs:

- [`app:sandwich`](#app-sandwich) — Bundle admissibility (ingredient, [L1001–1009](../paper/main.tex#L1001)): The maximum contains the current support, stays below the loss and is convex.

<a id="bg-bundle-history"></a>
### `bg:bundle-history` · background

Comparison to previous bundle algorithms and averaged-iterate guarantees, not a premise of the statistical rates.

Statement: [L1011–1015](../paper/main.tex#L1011). Argument or source context: [L1011–1015](../paper/main.tex#L1011).

<a id="app-partial"></a>
### `app:partial` · unboxed

Convex composite model from linearizing only f; additive slope budget and proximal subgradient update.

Statement: [L1018–1083](../paper/main.tex#L1018). Argument or source context: [L1018–1086](../paper/main.tex#L1018).

[`LastIterate.Applications.partial_step`](../LastIterate/Applications/Partial.lean), [`LastIterate.Applications.partial_lipschitz`](../LastIterate/Applications/Partial.lean), [`LastIterate.Applications.partial_risk`](../LastIterate/Applications/Partial.lean). Original risk is integral f plus r, with summed sample Lipschitz budget. Actual minimization over H of r plus the shifted squared distance is equivalent by completing the square to the partial model update.

[Proof note](notes/applications-secondary-review.txt). Linearization applies only to f, not r. Completing the square centers the proximal problem for r at x-eta g; on-H slope costs add, and integration leaves the deterministic regularizer unchanged.

Proof inputs:

- [`model:update`](#model-update) — Composite admissibility (premise, [L1046–1058](../paper/main.tex#L1046)): Check upper and lower model requirements with the component slopes.

<a id="bg-partial-history"></a>
### `bg:partial-history` · background

Comparison with composite methods under the cited assumptions; the needed stochastic model and fixed-step lower bound are separately mapped.

Statement: [L1083–1086](../paper/main.tex#L1083). Argument or source context: [L1083–1086](../paper/main.tex#L1083).

<a id="app-hinge"></a>
### `app:hinge` · example

Hinge proximal step agrees with truncated update (PA-I when feasible); population hinge guarantees.

Statement: [L1102–1166](../paper/main.tex#L1102). Argument or source context: [L1102–1172](../paper/main.tex#L1102).
Also at [L1171–1172](../paper/main.tex#L1171): Matching fixed-dimensional minimax rates for a tuned terminal iterate require DG≤2 or d≥2; the upper guarantees themselves do not require that restriction.

[`LastIterate.Applications.hinge_prox`](../LastIterate/Applications/Hinge.lean), [`LastIterate.Applications.hinge_support`](../LastIterate/Applications/Hinge.lean), [`LastIterate.Applications.hingeSlope_measurable`](../LastIterate/Applications/Hinge.lean), [`LastIterate.Applications.hinge_population_rates`](../LastIterate/Applications/Hinge.lean), [`LastIterate.Applications.hinge_matching_lower`](../LastIterate/Applications/Hinge.lean). The strict margin test, actual bounded relative support and feasible capped PA-I update, including zero feature. Actual population hinge rates; lower bounds only when DG<=2 or d>=2.

[Proof note](notes/applications-secondary-review.txt). The PA-I formula is conditioned on feasibility of the unconstrained candidate; zero feature requires no division. True hinge-risk upper bounds hold for every prescribed positive dimension. The minimax lower has extra conditions DG at most two or dimension at least two.

Proof inputs:

- [`app:truncated`](#app-truncated) — Hinge update (ingredient, [L1147–1149](../paper/main.tex#L1147)): A nonnegative hinge is the maximum of its affine active branch and zero.
- [`cor:classical`](#cor-classical) — Population guarantee (ingredient, [L1163–1164](../paper/main.tex#L1163)): Identify the admissible constrained sample method and specialize last-iterate rates.
- [`sharp:hinge`](#sharp-hinge) — Matching statistical lower bound (ingredient, [L1171–1172](../paper/main.tex#L1171)): Invoke the hinge-specific affine embedding only in its stated parameter regimes.

<a id="bg-hinge-history"></a>
### `bg:hinge-history` · background

Cited earlier hinge convergence bound; the stated removal of its logarithmic factor follows from the certified main bound.

Statement: [L1133–1135](../paper/main.tex#L1133). Argument or source context: [L1133–1135](../paper/main.tex#L1133).

<a id="bg-hinge-prior-pa"></a>
### `bg:hinge-prior-pa` · background

Identification of PA-I and related works' performance criteria. The actual hinge update and last-iterate rates are separately proved.

Statement: [L1163–1164](../paper/main.tex#L1163). Argument or source context: [L1163–1164](../paper/main.tex#L1163).

<a id="app-squared"></a>
### `app:squared` · example

Explicit and implicit regression updates, including constrained metric projection, and transfer of the risk guarantee.

Statement: [L1175–1211](../paper/main.tex#L1175). Argument or source context: [L1175–1260](../paper/main.tex#L1175).

[`LastIterate.Applications.Squared.squared_application`](../LastIterate/Applications/SquaredBounds.lean), [`LastIterate.Applications.Squared.rule_rates`](../LastIterate/Applications/SquaredBounds.lean). For every hidden law on the original sample ball and interval, the two actual last iterates relative to the best feasible predictor attain the tuned expectation and confidence bounds of the classical corollary.

[Proof note](notes/bounded-squared-updates.txt). The domain can be any bounded nonempty closed convex subset, not necessarily the whole parameter ball. Both displayed algorithms use the actual data gradient or metric-rescaled implicit update. Their rates follow on the original canonical iid law via the public-input classical result.

Proof inputs:

- [`app:squared-rules`](#app-squared-rules) — Real classical choices (ingredient, [L1253–1260](../paper/main.tex#L1253)): Use the actual constructed update on this single public problem for all hidden laws.
- [`app:squared-domain`](#app-squared-domain) — Original population experiment (ingredient, [L1253–1260](../paper/main.tex#L1253)): The original integral and optimal risk belong to a genuine bounded regression instance.
- [`cor:classical`](#cor-classical) — Regression risk guarantee (ingredient, [L1253–1260](../paper/main.tex#L1253)): Apply classical methods corollary after identifying the two projected update rules.

<a id="app-squared-domain"></a>
### `app:squared-domain` · proof-ingredient

On the full feature ball times response interval the loss is measurable jointly, integrable at a feasible anchor and L(LS+B)-Lipschitz on H.

Statement: [L1175–1211](../paper/main.tex#L1175). Argument or source context: [L1175–1211](../paper/main.tex#L1175).

[`LastIterate.Applications.Squared.population`](../LastIterate/Applications/SquaredData.lean). On the full feature ball times response interval the loss is measurable jointly, integrable at a feasible anchor and L(LS+B)-Lipschitz on H.

[Proof note](notes/bounded-squared-updates.txt). All laws on the full bounded observations and all feasible w of norm at most S: the on-H gradient norm bound is L(LS+B), with an integrable anchor. No assumption that losses are bounded outside H.

<a id="app-squared-calculus"></a>
### `app:squared-calculus` · proof-ingredient

The actual squared loss has the stated gradient, explicit rescaled proximal direction, and constrained minimization in the positive rank-one metric, not Euclidean clipping.

Statement: [L1198–1248](../paper/main.tex#L1198). Argument or source context: [L1175–1254](../paper/main.tex#L1175).

[`LastIterate.Applications.Squared.frechet_gradient`](../LastIterate/Applications/Squared.lean), [`LastIterate.Applications.Squared.slope_bound`](../LastIterate/Applications/Squared.lean), [`LastIterate.Applications.Squared.implicit_residual`](../LastIterate/Applications/Squared.lean), [`LastIterate.Applications.Squared.stationarity`](../LastIterate/Applications/Squared.lean), [`LastIterate.Applications.Squared.metric_minimizer`](../LastIterate/Applications/Squared.lean), [`LastIterate.Applications.Squared.metric_pos`](../LastIterate/Applications/Squared.lean), [`LastIterate.Applications.Squared.feasible_implicit`](../LastIterate/Applications/Squared.lean). The actual squared loss has the stated gradient, explicit rescaled proximal direction, and constrained minimization in the positive rank-one metric, not Euclidean clipping.

[Proof note](notes/bounded-squared-updates.txt). The metric is I+eta aa*, the test vector is the unconstrained residual-normalized step, and feasibility alone makes it the minimizer; neither a Euclidean clipping claim nor an unrestricted G-Lipschitz bound is used.

<a id="app-squared-rules"></a>
### `app:squared-rules` · proof-ingredient

Construct both actual measurable, law-independent updates: the projected gradient itself and the rank-one-metric projected implicit point.

Statement: [L1217–1248](../paper/main.tex#L1217). Argument or source context: [L1175–1254](../paper/main.tex#L1175).

[`LastIterate.Applications.Squared.kernels`](../LastIterate/Applications/SquaredRules.lean), [`LastIterate.Applications.Squared.public_step`](../LastIterate/Applications/SquaredRules.lean). Construct both actual measurable, law-independent updates: the projected gradient itself and the rank-one-metric projected implicit point.

[Proof note](notes/bounded-squared-updates.txt). Both kernels are measurable for each fixed public input before choosing a law. The flag selects the actual projected gradient or the exact constrained sample prox, not merely a choice of a generic boundary support.

Proof inputs:

- [`app:squared-calculus`](#app-squared-calculus) — Rank-one projection and bounded gradient (ingredient, [L1226–1248](../paper/main.tex#L1226)): The exact sample prox minimizes the identified metric distance; the projected explicit gradient is an admissible bounded relative support.
- [`app:squared-domain`](#app-squared-domain) — Valid sample objective (ingredient, [L1217–1248](../paper/main.tex#L1217)): Use the jointly measurable convex Lipschitz loss to construct the exact measurable step.

<a id="app-squared-fixed"></a>
### `app:squared-fixed` · proof-ingredient

The actual squared-loss implementations inherit the general-class classical-method risk guarantees; the fixed-step upper bound and zero budget cases are proved as stronger specializations.

Statement: [L1255–1260](../paper/main.tex#L1255). Argument or source context: [L1175–1260](../paper/main.tex#L1175).

[`LastIterate.Applications.Squared.fixed_rule_rates`](../LastIterate/Applications/SquaredFixed.lean), [`LastIterate.Applications.Squared.degenerate_gap`](../LastIterate/Applications/SquaredFixed.lean). At arbitrary positive step the same procedures have the fixed-class upper bounds with the actual initial-distance parameter, and excess is identically zero for zero slope or singleton radius.

[Proof note](notes/bounded-squared-updates.txt). The fixed-d constant precedes n, eta, the law and algorithm branch; uses the certified initial minimizer distance D. The zero loss-slope and singleton-radius cases have identically zero gap.

Proof inputs:

- [`cor:classical`](#cor-classical) — Classical-method rates on the general learning class (ingredient, [L1255–1260](../paper/main.tex#L1255)): The actual two squared-loss updates satisfy the classical corollary; the formal fixed-step upper bound strengthens this specialization.

<a id="bg-squared-history"></a>
### `bg:squared-history` · background

Historical exact-method, polynomial-step, constant-step and averaging comparisons under external least-squares assumptions, not inputs to the squared-loss construction.

Statement: [L1261–1263](../paper/main.tex#L1261). Argument or source context: [L1261–1263](../paper/main.tex#L1261).

<a id="intro-integrated-cross"></a>
### `intro:integrated-cross` · unboxed

Localize the actual bounded-domain confidence estimate first and integrate its resulting unbounded-domain confidence guarantee to obtain the coarse fixed-dimensional expectation rate.

Statement: [L1317–1321](../paper/main.tex#L1317). Argument or source context: [L1311–1321](../paper/main.tex#L1311).

[`LastIterate.Illustrations.integrated_bounded_pac`](../LastIterate/Illustrations/IntegratedPAC.lean), [`LastIterate.Illustrations.confidence_log_integral`](../LastIterate/Illustrations/IntegratedPAC.lean). Actual independent-seed sample run with bounded diameter, positive physical units and no refined expectation input. The original PAC is integrated in its dependency chain; the accompanying logarithmic integral is exactly one.

[`LastIterate.Manuscript.integrated_unbounded_pac`](../LastIterate/Manuscript/BoundedAux.lean). Extends to the original unbounded problem before integrating the confidence tail.

[Proof note](notes/statistical-and-stopping-bridges.txt). Localize the tail first. The proof applies the actual unbounded PAC and integrates its rescaled tail, keeping only the coarse d-squared factor.

Proof inputs:

- [`units:pac`](#units-pac) — Original bounded-domain confidence estimate (specialization, [L1317–1319](../paper/main.tex#L1317)): The same physical-unit confidence estimate is integrated before localization.
- [`cross:integrate`](#cross-integrate) — Integrate the confidence estimate (ingredient, [L1318–1319](../paper/main.tex#L1318)): Use the actual layer-cake consequence of the crossing theorem.

<a id="local-ball"></a>
### `local:ball` · construction

The concrete ball has the same optimal population risk; it admits an adapted coupled run and its probability of exit is bounded dimension-independently.

Statement: [L1357–1371](../paper/main.tex#L1357). Argument or source context: [L1357–1371](../paper/main.tex#L1357).

[`LastIterate.Localization.local_ball`](../LastIterate/Localization/Ball.lean). Full coupled experiment on the ball, original optimum and explicit exp(-(9/512)a squared) exit bound. No bounded-domain PAC or expectation conclusion is assumed by this lemma.

[Proof note](notes/initial-localization.txt). The closed feasible ball of radius 2D+aηG√n contains the true nearest minimizer, so both infima coincide; the probability of leaving the ball is at most exp(−9a²/512).

Proof inputs:

- [`local:coupling`](#local-coupling) — Construct on the specified ball (construction, [L1363–1369](../paper/main.tex#L1363)): Intersect the original domain with the closed ball and reuse its observations and seed.
- [`trajectory:excursion`](#trajectory-excursion) — Tail at the initial-point radius (ingredient, [L1369–1371](../paper/main.tex#L1369)): Strict exit from the closed ball implies the previously proved weak excursion event.

<a id="local-coupling"></a>
### `local:coupling` · construction

Project only the first proposed exit, then exact sample prox; agree off exit and preserve all-comparator steps.

Statement: [L1361–1369](../paper/main.tex#L1361). Argument or source context: [L1361–1369](../paper/main.tex#L1361).

[`LastIterate.Localization.localize_run`](../LastIterate/Localization/Coupling.lean). Same actual observations, same seed, same history, projection exactly at first exit, exact sample-prox thereafter. Pointwise agreement everywhere on each no-exit prefix.

[Proof note](notes/initial-localization.txt). Use the same sample and histories. Projection is used only for the first attempted exit, with exact sample proximal updates thereafter. On all no-exit prefixes the original and localized paths agree.

Proof inputs:

- [`models`](#models) — After first exit (ingredient, [L1364–1369](../paper/main.tex#L1364)): Exact sample proximal steps satisfy the model lemma on the restricted ball after the exit projection.
- [`update:wellposed`](#update-wellposed) — Adapted continuation (ingredient, [L1364–1368](../paper/main.tex#L1364)): Use existence and measurable dependence for subsequent exact sample prox minimizers on the restricted domain.

<a id="local-pac-room"></a>
### `local:pac-room` · proof-ingredient

Take a fixed multiple of sqrt(log(e/delta)); the true ball exit is at most delta/2 and its squared diameter cost absorbs into the desired confidence penalty.

Statement: [L1370–1382](../paper/main.tex#L1370). Argument or source context: [L1353–1389](../paper/main.tex#L1353).

[`LastIterate.Localization.localization_confidence_room`](../LastIterate/Localization/PACRoom.lean). Use a=16 sqrt(log(e/delta)), bound the actual exponential exit and absorb the exact squared radius and confidence delta/2 into the original threshold.

[Proof note](notes/main-confidence.txt). Substituting a=16√log(e/δ) charges at most δ/2 to true exits; the explicit scalar estimate absorbs the enlarged diameter and the remaining δ/2 into the same original-unit rate.

<a id="main-l2"></a>
### `main:l2` · proof-ingredient

A first application of the unrestricted PAC guarantee gives a second moment for the cost of exit.

Statement: [L1385–1391](../paper/main.tex#L1385). Argument or source context: [L1385–1391](../paper/main.tex#L1385).

[`LastIterate.last_iterate_second_moment`](../LastIterate/Localization/SecondMoment.lean). The original terminal excess is square integrable; its true L2 root is bounded by a universal multiple of D squared over n eta plus d squared eta G squared.

[Proof note](notes/main-confidence.txt). The real square root of the true integral of the squared original risk gap is its L2 norm; integrability is proved, with the exact displayed D, n, step, dimension and Lipschitz dependence.

Proof inputs:

- [`main:layer-square`](#main-layer-square) — Integrate the original confidence inequality (ingredient, [L1385–1391](../paper/main.tex#L1385)): Use the true normalized linear tail to integrate its square.
- [`main:pac`](#main-pac) — Second moment (ingredient, [L1385–1391](../paper/main.tex#L1385)): Integrate unrestricted confidence bound in the log-tail parameter.

<a id="main-layer-square"></a>
### `main:layer-square` · proof-ingredient

Integrate the linear exponential tail of a nonnegative terminal excess to obtain a genuine second-moment bound.

Statement: [L1385–1391](../paper/main.tex#L1385). Argument or source context: [L1385–1391](../paper/main.tex#L1385).

[`LastIterate.Localization.square_tail`](../LastIterate/Localization/SquareTail.lean). Integrate the squared positive part through a universal integrable majorant for exp(-sqrt(t)), retaining the deterministic normalization.

[Proof note](notes/main-confidence.txt). Apply layer cake to the positive part of the normalized terminal excess, using the deterministic cap solely for integrability. The explicit numerical L² prefactor is independent of all problem parameters.

<a id="local-sharp-transfer"></a>
### `local:sharp-transfer` · proof-ingredient

Explicit implication from the universal bounded normalized refined-mean rate to the unrestricted initial-distance rate; proves rescaling, coupling, exit cost and dimension-dependent radius. Not an unconditional proof of main:expected.

Statement: [L1391–1410](../paper/main.tex#L1391). Argument or source context: [L1353–1412](../paper/main.tex#L1353).

[`LastIterate.last_iterate_expected_of_bounded`](../LastIterate/Localization/MeanTransfer.lean), [`LastIterate.last_iterate_expected_of_normalized`](../LastIterate/Localization/MeanTransfer.lean). Explicit transfers from the bounded-domain result to the unrestricted initial-distance rate, using the actual coupling, exit charge and dimension-dependent radius. The normalized specialization first applies the exact unit change.

[Proof note](notes/initial-localization.txt). This node is an implication, not an assumption of the final result. Use the bounded-domain estimate and the L² exit cost with a dimension-dependent radius; the unbounded-domain theorem supplies the bounded estimate itself.

Proof inputs:

- [`main:l2`](#main-l2) — Original square on exit (ingredient, [L1391–1410](../paper/main.tex#L1391)): Apply the genuine unrestricted second moment on the exit event using Cauchy-Schwarz.
- [`local:ball`](#local-ball) — Actual ball coupling (construction, [L1391–1409](../paper/main.tex#L1391)): The restricted run retains the same excess on all nonexit paths.

<a id="ext-beck-gap"></a>
### `ext:beck-gap` · external-input

Specialized quadratic-growth inequality (11) at the feasible minimizer (Beck 5.25(b)), with coefficient exactly 1/(2 eta).

Statement: [L1431–1438](../paper/main.tex#L1431). Argument or source context: [L1425–1438](../paper/main.tex#L1425).

[`LastIterate.proximal_penalized_gap`](../LastIterate/OneStep.lean). Exact equation (11), proved by direct segment comparison and algebraic rearrangement. No use of Beck as an axiom.

[Proof note](notes/model-and-oracle-bridges.txt). Literal (11), followed separately by (12); the specialized inequality follows from convexity and the exact minimizer alone.

<a id="step-three"></a>
### `step:three` · proof-ingredient

Rearrange the specialized Beck penalized-objective gap (11) to obtain the three-point inequality (12), with the negative squared update length retained.

Statement: [L1439–1447](../paper/main.tex#L1439). Argument or source context: [L1422–1447](../paper/main.tex#L1422).

[`LastIterate.proximal_three_point`](../LastIterate/OneStep.lean). Given a constrained minimizer, convexity and positive step; no existence assumption is silently certified.

[`LastIterate.Paper.model_three`](../LastIterate/PaperAssumptions.lean). Explicit specialization of the deterministic three-point statement to every actual random-model update from the manuscript's model contract.

[Proof note](notes/model-and-oracle-bridges.txt). Equation (11) is independently proved by segment comparison and rearranged to the exact (12) used by the rest of Lemma 1.

Proof inputs:

- [`model:update`](#model-update) — Three-point comparison (premise, [L1422–1447](../paper/main.tex#L1422)): The given constrained minimizer satisfies the penalized gap under the convex model hypotheses.
- [`ext:beck-gap`](#ext-beck-gap) — Rearrange the penalized gap (external, [L1439–1447](../paper/main.tex#L1439)): The specialized Beck estimate (11) is multiplied by 2 eta and rearranged to exactly (12).

<a id="aux-excursion"></a>
### `aux:excursion` · boxed

Excursion of the trajectory

Statement: [L1482–1489](../paper/main.tex#L1482). Argument or source context: [L1490–1522](../paper/main.tex#L1490).

[`LastIterate.Manuscript.aux_excursion`](../LastIterate/Manuscript/AuxiliaryStatements.lean). The mapped declaration gives the stated conjunction; the proof note describes its hypotheses, constituents and quantifier order.

[Proof note](notes/statistical-and-stopping-bridges.txt). The same nearest feasible minimizer, all n+1 actual iterates, all a>=2; the Lean bound even uses the closed exceedance event and the explicit constants 1 and 9/512.

Proof inputs:

- [`trajectory:excursion`](#trajectory-excursion) — Stopped trajectory tail (ingredient, [L1490–1522](../paper/main.tex#L1490)): The exact excursion estimate proved from the sample run.

<a id="trajectory-excursion"></a>
### `trajectory:excursion` · unboxed

Stopping at first exit and conditional Azuma yield a dimension-independent radial excursion bound.

Statement: [L1490–1498](../paper/main.tex#L1490). Argument or source context: [L1498–1520](../paper/main.tex#L1498).

[`LastIterate.FiniteSampleRun.trajectory_excursion`](../LastIterate/Excursion.lean), [`LastIterate.FiniteSampleRun.trajectory_excursion_from_start`](../LastIterate/Excursion.lean). First crossing for the actual trajectory; C=1, c=9/512, even for a non-strict crossing event.

[Proof note](notes/azuma-excursion.txt). The centered observed loss is stopped before the first radius crossing, and Azuma uses its actual predictable bound. An inclusive excursion bound for the minimizer and a bound from initialization imply the manuscript's strict events with numerical c=9/512.

Proof inputs:

- [`step:hyp`](#step-hyp) — Exit probability (premise, [L1502–1509](../paper/main.tex#L1502)): Test at a fixed minimizer, drop nonnegative excess and stop the centered differences.
- [`ext:azuma`](#ext-azuma) — Exit probability (external, [L1508–1517](../paper/main.tex#L1508)): Apply bounded-increment inequality at stopped increments to dominate a first exit.

<a id="ext-azuma"></a>
### `ext:azuma` · external-input

Azuma martingale inequality (including conditional/stopped forms where used).

Statement: [L1516–1516](../paper/main.tex#L1516). Argument or source context: [L1516–1516](../paper/main.tex#L1516).

[`LastIterate.condExp_azuma_first_exit`](../LastIterate/MartingaleTail.lean), [`LastIterate.condExp_azuma_terminal`](../LastIterate/MartingaleTail.lean). Conditional concentration and first-exit inequalities derived in this project. Coverage of applications in later branches is registered at the consumers, not asserted here.

[Proof note](notes/applications-secondary-review.txt). The stopped predictable mask and conditional terminal or first-exit comparisons are distinct. The stated first-exit uses the actual conditional drift, centered predictable increments and bounded range, not a deterministic-time result at a random index.

<a id="population-nearest"></a>
### `population:nearest` · unboxed

Choose a minimizing point attaining distance from the deterministic start, using closedness, nonemptiness and finite dimension.

Statement: [L1531–1533](../paper/main.tex#L1531). Argument or source context: [L1531–1533](../paper/main.tex#L1531).

[`LastIterate.PopulationLossOn.isClosed_riskMinimizers`](../LastIterate/PopulationRisk.lean), [`LastIterate.PopulationLossOn.exists_minimizer_dist_le`](../LastIterate/PopulationRisk.lean), [`LastIterate.PopulationLossOn.excessRisk_le_of_infDist_le`](../LastIterate/PopulationRisk.lean). Assumed minimizer existence, not inferred from H closed; proper-space result specializes to Euclidean space.

[Proof note](notes/population-risk.txt). Nonemptiness is exactly the assumed attainment. Relative continuity and closed H give a closed minimizer set; properness, available in finite dimension, realizes the original infimum-distance without an epsilon.

Proof inputs:

- [`population:regular`](#population-regular) — Nearest minimizer (ingredient, [L1531–1533](../paper/main.tex#L1531)): Continuity of population risk on closed H makes its minimizing level closed; finite-dimensional closed nonempty sets attain distance.

<a id="avg-integrable"></a>
### `avg:integrable` · proof-ingredient

Pathwise Lipschitz bound at fixed comparator and finite-horizon deterministic radius give observed-gap integrability.

Statement: [L1534–1545](../paper/main.tex#L1534). Argument or source context: [L1534–1545](../paper/main.tex#L1534).

[`LastIterate.integrable_sample_gap`](../LastIterate/Localization.lean). Lipschitz sample gap bounded in terms of actual motion. This is integrability, not a PAC excursion lemma.

[Proof note](notes/fresh-sample.txt). The observed difference, not either absolute loss along the random path, is integrable by the Lipschitz radius bound.

Proof inputs:

- [`trajectory:motion`](#trajectory-motion) — Integrability (ingredient, [L1540–1545](../paper/main.tex#L1540)): Sum the path lengths to a fixed minimizer to dominate the loss difference.

<a id="avg-observed"></a>
### `avg:observed` · proof-ingredient

Telescope all observed losses against one minimizer and discard the terminal negative square.

Statement: [L1563–1569](../paper/main.tex#L1563). Argument or source context: [L1547–1569](../paper/main.tex#L1547).

[`LastIterate.HasSteps.telescope`](../LastIterate/Trajectory.lean), [`LastIterate.HasSteps.average_observed`](../LastIterate/Trajectory.lean). Observed-loss pathwise sum and average only; neither expectation nor probability.

[Proof note](notes/averaged-iterate.txt). Telescoping exactly n comparisons from index 0 through n−1 leaves the nonpositive terminal square; division by 2nη gives both coefficients 1/2.

Proof inputs:

- [`step:hyp`](#step-hyp) — Observed loss average (premise, [L1547–1562](../paper/main.tex#L1547)): Test each time against the same minimizer and telescope the squared distances.

<a id="avg-fresh"></a>
### `avg:fresh` · proof-ingredient

Predictable loss differences are integrable; their conditional expectation equals current population excess.

Statement: [L1571–1584](../paper/main.tex#L1571). Argument or source context: [L1534–1584](../paper/main.tex#L1534).

[`LastIterate.FiniteSampleRun.observed_increment`](../LastIterate/AverageExpectation.lean). Actual finite experiment: derives integrability from motion, fresh independence from iid observations and an independent seed, then identifies the conditional expectation.

[Proof note](notes/fresh-sample.txt). The old iterate is measurable at the indicated history; conditional integration against the actual sample law yields the excess above the chosen fixed population minimizer.

Proof inputs:

- [`trajectory:motion`](#trajectory-motion) — Integrability (ingredient, [L1540–1545](../paper/main.tex#L1540)): Uniform path length bounds the sample loss difference for every finite t.
- [`avg:history`](#avg-history) — Replacement of fresh sample (ingredient, [L1571–1579](../paper/main.tex#L1571)): Conditional law equals the fixed sampling law at the past-measurable iterate.
- [`avg:integrable`](#avg-integrable) — Conditional expectation exists (ingredient, [L1542–1545](../paper/main.tex#L1542)): Finite first moment of observed gap licenses taking the conditional expectation.

<a id="avg-history"></a>
### `avg:history` · proof-ingredient

At each fixed time the next observation has the sample law and is independent of the joint seed and prefix history (finite horizon).

Statement: [L1571–1573](../paper/main.tex#L1571). Argument or source context: [L1571–1573](../paper/main.tex#L1571).

[`LastIterate.sampleHistory_indep`](../LastIterate/History.lean). Finite-prefix independence from iid observations and independence of the seed from the whole sample. Not a stopping-time extension.

[Proof note](notes/fresh-sample.txt). The independent seed sigma-field and mutual independence of the finite IID sample imply next-draw independence of the entire old prefix. Pairwise independence is not substituted.

<a id="avg-jensen"></a>
### `avg:jensen` · proof-ingredient

Convexity controls risk of the average of pre-update points by average risk.

Statement: [L1585–1596](../paper/main.tex#L1585). Argument or source context: [L1585–1596](../paper/main.tex#L1585).

[`LastIterate.iterateAverage_jensen`](../LastIterate/Averages.lean), [`LastIterate.PopulationLossOn.excessRisk_iterateAverage_le`](../LastIterate/Averages.lean). Finite barycenter of feasible pre-update iterates.

[Proof note](notes/averaged-iterate.txt). Finite Jensen on the feasible domain applies to W₀ through Wₙ₋₁; subtracting the same population optimum on both sides gives the assertion about excess.

Proof inputs:

- [`population:regular`](#population-regular) — Average risk (ingredient, [L1585–1595](../paper/main.tex#L1585)): Apply finite convexity to the population risk of the pre-update barycenter.

<a id="avg-azuma-terminal"></a>
### `avg:azuma-terminal` · proof-ingredient

Terminal exponential tail from iterated conditional moment-generating-function bounds.

Statement: [L1695–1708](../paper/main.tex#L1695). Argument or source context: [L1695–1729](../paper/main.tex#L1695).

[`LastIterate.azuma_terminal_of_mgf`](../LastIterate/Excursion.lean). Terminal exponential tail from iterated conditional moment-generating-function bounds.

[Proof note](notes/proof-route-details.txt). Used for the full averaged bound and its separate confidence-tuned single-step proof; neither final bound implies the other.

<a id="ext-hoeffding"></a>
### `ext:hoeffding` · external-input

Bounded-range conditional mgf and independent bounded-sum Hoeffding inequalities; identify exact library specializations separately.

Statement: [L1695–1700](../paper/main.tex#L1695). Argument or source context: [L1695–1706](../paper/main.tex#L1695).

[`LastIterate.FiniteSampleRun.stopped_noise_mgf`](../LastIterate/StoppedHoeffding.lean), [`LastIterate.PopulationLossOn.sample_noise_mgf`](../LastIterate/StoppedHoeffding.lean). Loss-difference Hoeffding, both conditional stopped form for average PAC and the fresh-sample form iterated by Fubini for scalar PAC. Other uses must be checked separately.

[Proof note](notes/applications-secondary-review.txt). The old-iterate one-sample variance proxy is the squared Lipschitz distance. Conditionalizing first at the old point under an independent observation retains the sharp range width; the subsequent predictable mask introduces no factor four.

<a id="aux-bounded"></a>
### `aux:bounded` · boxed

Last-iterate guarantees on bounded domains

Statement: [L1768–1794](../paper/main.tex#L1768). Argument or source context: [L1796–1864](../paper/main.tex#L1796).

[`LastIterate.Manuscript.aux_bounded`](../LastIterate/Manuscript/BoundedAux.lean). The mapped declaration gives the stated conjunction; the proof note describes its hypotheses, constituents and quantifier order.

[Proof note](notes/statistical-and-stopping-bridges.txt). Both the exact displayed mean and confidence bounds with a single universal constant. Sample law, adaptation, simultaneous steps and diameter B are unchanged.

Proof inputs:

- [`units:expected`](#units-expected) — Bounded mean (ingredient, [L1796–1864](../paper/main.tex#L1796)): Normalize and use the refined mean result.
- [`units:pac`](#units-pac) — Bounded confidence (ingredient, [L1796–1864](../paper/main.tex#L1796)): Normalize and use the crossing tail.

<a id="units-expected"></a>
### `units:expected` · unboxed

Restore bounded-domain expectation in original units with sharper dimension coefficient.

Statement: [L1773–1779](../paper/main.tex#L1773). Argument or source context: [L1796–1864](../paper/main.tex#L1796).

[`LastIterate.bounded_expected`](../LastIterate/Main.lean). Original B,G and eta on the actual bounded feasible domain. The bound is B squared over n eta plus eta G squared times d squared over log(e d).

[Proof note](notes/coordinate-change.txt). Apply the inverse change of units to the actual bounded-domain expected excess; the original diameter B reappears and the factor d²/log(ed) is unchanged.

Proof inputs:

- [`bounded:normalize`](#bounded-normalize) — Bounded-domain mean (construction, [L1773–1773](../paper/main.tex#L1773)): Translate V_n and A back to original units.
- [`refine:expectation`](#refine-expectation) — Bounded-domain mean (ingredient, [L1844–1862](../paper/main.tex#L1844)): Restored estimate retains d squared over log(ed).

<a id="units-pac"></a>
### `units:pac` · unboxed

Restore bounded-domain confidence in original units.

Statement: [L1783–1792](../paper/main.tex#L1783). Argument or source context: [L1796–1864](../paper/main.tex#L1796).

[`LastIterate.bounded_domain_cross_pac`](../LastIterate/Normalization/Bounded.lean). Exact original-units (B-P), plus the quadratic mean from crossing only; this does not certify the logarithmically improved (B-E).

[Proof note](notes/cross-units.txt). The original (B-P) is the confidence clause of bounded_domain_cross_pac, with exactly B squared over n eta and eta G squared times the two dimension penalties. The additional coarse mean does not replace B-E.

Proof inputs:

- [`bounded:normalize`](#bounded-normalize) — Bounded-domain PAC (construction, [L1844–1862](../paper/main.tex#L1844)): Translate V_n and A back to original units.
- [`cross:pac`](#cross-pac) — Bounded-domain PAC (ingredient, [L1844–1862](../paper/main.tex#L1844)): Restore confidence-sensitive dimension term from bounded-domain tail theorem.

<a id="bounded-normalize"></a>
### `bounded:normalize` · construction

Center and rescale H, loss and step; V_n=excess/(eta G squared), A=B/(eta G sqrt n).

Statement: [L1796–1849](../paper/main.tex#L1796). Argument or source context: [L1796–1849](../paper/main.tex#L1796).

[`LastIterate.Normalization.bounded_normalization`](../LastIterate/Normalization/Bounds.lean). One joint result on the real affine transformation of the original finite experiment, population loss, step, domain bounds and terminal values.

[Proof note](notes/cross-units.txt). On a closed bounded convex set in a proper real normed space, take r=B/2. The transformed learner and centered sample losses obey the actual source estimates, including the terminal risk and tracking identities.

Proof inputs:

- [`units:coords`](#units-coords) — Normalized sample law and domain (ingredient, [L1797–1814](../paper/main.tex#L1797)): The explicit pullback preserves all source regularity and bounds.
- [`units:run`](#units-run) — The transformed learner (ingredient, [L1816–1828](../paper/main.tex#L1816)): Use the same randomization and samples to derive the rescaled squared-distance inequality.
- [`units:true-excess`](#units-true-excess) — Terminal units (ingredient, [L1829–1844](../paper/main.tex#L1829)): Compute both the integral and its true infimum before dividing by the transformed step.
- [`step:hyp`](#step-hyp) — Normalized trajectory (premise, [L1816–1828](../paper/main.tex#L1816)): Divide squared distances by r_B squared and rescale the loss difference and step.

<a id="units-coords"></a>
### `units:coords` · proof-ingredient

The explicitly centered sample losses are jointly measurable, convex and one-Lipschitz on the actual rescaled closed convex set of diameter at most two.

Statement: [L1797–1814](../paper/main.tex#L1797). Argument or source context: [L1796–1849](../paper/main.tex#L1796).

[`LastIterate.Normalization.normalized_population`](../LastIterate/Normalization/Coordinates.lean), [`LastIterate.Normalization.normalized_convex`](../LastIterate/Normalization/Coordinates.lean), [`LastIterate.Normalization.normalized_closed`](../LastIterate/Normalization/Coordinates.lean), [`LastIterate.Normalization.normalized_diameter`](../LastIterate/Normalization/Coordinates.lean). The explicitly centered sample losses are jointly measurable, convex and one-Lipschitz on the actual rescaled closed convex set of diameter at most two.

[Proof note](notes/coordinate-change.txt). With e=W₀ and r=B/2 the pullback set and centered sample loss on it have diameter ≤2 and Lipschitz constant one. The harmless case G=0 is handled separately from division.

<a id="units-run"></a>
### `units:run` · proof-ingredient

The original finite learner under the affine coordinate change obeys the normalized step inequality, with exactly its original seed and data.

Statement: [L1814–1827](../paper/main.tex#L1814). Argument or source context: [L1796–1849](../paper/main.tex#L1796).

[`LastIterate.Normalization.scaled_run`](../LastIterate/Normalization/Run.lean). The original finite learner under the affine coordinate change obeys the normalized step inequality, with exactly its original seed and data.

[Proof note](notes/coordinate-change.txt). The same sample and seed give a run with η′=ηG/r; the general lemma accepts every positive r before substituting B/2. The comparison ranges over the whole pullback set.

<a id="units-true-excess"></a>
### `units:true-excess` · proof-ingredient

The true population integral and its attained optimum transform together, giving V and A with their original scaling factors.

Statement: [L1829–1844](../paper/main.tex#L1829). Argument or source context: [L1796–1849](../paper/main.tex#L1796).

[`LastIterate.Normalization.scaled_optimum`](../LastIterate/Normalization/Risk.lean), [`LastIterate.Normalization.scaled_excess`](../LastIterate/Normalization/Risk.lean), [`LastIterate.Normalization.terminal_units`](../LastIterate/Normalization/Risk.lean), [`LastIterate.Normalization.tracking_units`](../LastIterate/Normalization/Risk.lean). The true population integral and its attained optimum transform together, giving V and A with their original scaling factors.

[Proof note](notes/coordinate-change.txt). Changing variables also transforms the infimum over H, not merely F(x). This gives Vₙ=Δ(Wₙ)/(ηG²) and A=B/(ηG√n).

<a id="prob-stopping"></a>
### `prob:stopping` · unboxed

Fresh iid future at a bounded stopping time, independent of past including learner randomness.

Statement: [L1878–1881](../paper/main.tex#L1878). Argument or source context: [L1878–1881](../paper/main.tex#L1878).

[`LastIterate.FiniteSampleRun.fresh_tuple_at_stop`](../LastIterate/Tracking/FutureTuple.lean). The joint probability of every measurable event on the whole future tuple, conditional on the stopped field, is its actual independent product law, for arbitrary sample spaces. A history-chosen nonnegative offset is also allowed.

[Proof note](notes/additional-arguments.txt). The finite fresh product law conditionally on the full stopped history, with optional history-chosen offset. Set the offset to zero for the immediate future examples.

Proof inputs:

- [`prob:seed-family`](#prob-seed-family) — Exact constituent (ingredient, [L1881–1881](../paper/main.tex#L1881)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`prob:conditional-fresh`](#prob-conditional-fresh) — Exact constituent (ingredient, [L1881–1881](../paper/main.tex#L1881)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="prob-conditional-fresh"></a>
### `prob:conditional-fresh` · proof-ingredient

Conditional replacement of a jointly measurable integrable function of a predictable query and a fresh independent example by its sample-law integral.

Statement: [L1881–1882](../paper/main.tex#L1881). Argument or source context: [L2017–2023](../paper/main.tex#L2017).

[`LastIterate.condExp_fresh_sample`](../LastIterate/FreshSample.lean). Conditional replacement of a jointly measurable integrable function of a predictable query and a fresh independent example by its sample-law integral.

[Proof note](notes/proof-route-details.txt). Apply the replacement to the centered loss difference in the tracking argument.

<a id="prox-boundary"></a>
### `prox:boundary` · unboxed

Convex Lipschitz extension supplies bounded supports on the relative boundary; minimum support norm is lower semicontinuous.

Statement: [L1942–1946](../paper/main.tex#L1942). Argument or source context: [L1942–1946](../paper/main.tex#L1942).

[`LastIterate.Panel.boundary_support`](../LastIterate/Forecast/Boundary.lean). The actual infimal extension is convex and one-Lipschitz and agrees everywhere on H. A global support of this specific extension restricts to a bounded relative support, giving the boundary-safe minimum norm and its lower semicontinuity.

[Proof note](notes/additional-arguments.txt). The infimal unit-Lipschitz convex extension, restriction of its ambient supports including at the boundary, and lower semicontinuity of the minimum relative support norm.

Proof inputs:

- [`prox:extension-convex`](#prox-extension-convex) — Exact constituent (ingredient, [L1942–1944](../paper/main.tex#L1942)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`prox:extension-agrees`](#prox-extension-agrees) — Exact constituent (ingredient, [L1942–1944](../paper/main.tex#L1942)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`prox:extension-lipschitz`](#prox-extension-lipschitz) — Exact constituent (ingredient, [L1942–1944](../paper/main.tex#L1942)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`prox:extension-support`](#prox-extension-support) — Exact constituent (ingredient, [L1943–1946](../paper/main.tex#L1943)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="prox-extension-agrees"></a>
### `prox:extension-agrees` · proof-ingredient

The infimal Lipschitz extension agrees on the actual convex feasible domain.

Statement: [L1942–1943](../paper/main.tex#L1942). Argument or source context: [L1942–1944](../paper/main.tex#L1942).

[`LastIterate.Panel.extend_agrees`](../LastIterate/Panel/Extension.lean). The infimal Lipschitz extension agrees on the actual convex feasible domain.

[Proof note](notes/proof-route-details.txt). Specialize the real-valued unit Lipschitz extension to each normalized sample or population objective.

<a id="prox-extension-convex"></a>
### `prox:extension-convex` · proof-ingredient

Convexity of the infimal Lipschitz extension of the convex domain objective.

Statement: [L1942–1944](../paper/main.tex#L1942). Argument or source context: [L1942–1944](../paper/main.tex#L1942).

[`LastIterate.Panel.extend_convex`](../LastIterate/Panel/Extension.lean). Convexity of the infimal Lipschitz extension of the convex domain objective.

[Proof note](notes/proof-route-details.txt). Joint convexity and partial minimization apply to each normalized sample.

<a id="prox-extension-lipschitz"></a>
### `prox:extension-lipschitz` · proof-ingredient

Global one-Lipschitzness of the infimal extension.

Statement: [L1942–1943](../paper/main.tex#L1942). Argument or source context: [L1942–1944](../paper/main.tex#L1942).

[`LastIterate.Panel.extend_lipschitz`](../LastIterate/Panel/Extension.lean). Global one-Lipschitzness of the infimal extension.

[Proof note](notes/proof-route-details.txt). The triangle inequality gives the same Lipschitz coefficient off the feasible domain.

<a id="prox-extension-support"></a>
### `prox:extension-support` · proof-ingredient

Existence of a relative support with norm bounded by the Lipschitz constant, including at the boundary.

Statement: [L1943–1946](../paper/main.tex#L1943). Argument or source context: [L1943–1946](../paper/main.tex#L1943).

[`LastIterate.ProxObjective.exists_support_of_lipschitz`](../LastIterate/Forecast/Support.lean). Existence of a relative support with norm bounded by the Lipschitz constant, including at the boundary.

[Proof note](notes/proof-route-details.txt). The ambient convex Lipschitz extension supplies a bounded relative support.

<a id="prox-residual"></a>
### `prox:residual` · unboxed

Resolvent and residual nonexpansiveness, displacement vs minimum support, monotonicity in the time parameter.

Statement: [L1946–1951](../paper/main.tex#L1946). Argument or source context: [L1946–1951](../paper/main.tex#L1946).

[`LastIterate.ProxObjective.proxDisplacement_lipschitz`](../LastIterate/Tracking/Displacement.lean), [`LastIterate.ProxObjective.proxDisplacement_mono`](../LastIterate/Tracking/Displacement.lean), [`LastIterate.ProxObjective.proxDisplacement_le_slope`](../LastIterate/Tracking/Displacement.lean). Includes all positive time parameters, the minimum relative support slope at a feasible point, firm contraction of both maps and the original two-minimizer comparison.

[Proof note](notes/additional-arguments.txt). Displacement monotonicity and comparison to the minimal relative support for positive time.

Proof inputs:

- [`ext:resolvent`](#ext-resolvent) — Residual nonexpansiveness (external, [L1947–1951](../paper/main.tex#L1947)): Resolvent inequality controls both map and residual with Lipschitz constant one.
- [`prox:firm-core`](#prox-firm-core) — Exact constituent (ingredient, [L1947–1948](../paper/main.tex#L1947)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`prox:support-contraction`](#prox-support-contraction) — Exact constituent (ingredient, [L1949–1950](../paper/main.tex#L1949)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="ext-resolvent"></a>
### `ext:resolvent` · external-input

rockprox Proposition 1(c) for the constrained subdifferential resolvent.

Statement: [L1947–1948](../paper/main.tex#L1947). Argument or source context: [L1947–1948](../paper/main.tex#L1947).

[`LastIterate.ProxObjective.prox_firm`](../LastIterate/ProxExistence.lean), [`LastIterate.ProxObjective.prox_and_residual_lipschitz`](../LastIterate/ProxExistence.lean). Firm resolvent inequality and nonexpansiveness of both the constrained map and its residual at all ambient inputs. Derived from the two optimality inequalities on H.

[Proof note](notes/applications-secondary-review.txt). The inequality uses two arbitrary ambient inputs and the actual constrained proximal map; the contraction for the residual I-prox and its scalar displacement follows with unit Lipschitz constant.

<a id="prox-firm-core"></a>
### `prox:firm-core` · proof-ingredient

Two exact proximal minimizers obey the firm resolvent inequality.

Statement: [L1947–1948](../paper/main.tex#L1947). Argument or source context: [L1947–1948](../paper/main.tex#L1947).

[`LastIterate.IsExactProx.firm`](../LastIterate/ProxExistence.lean). Two exact proximal minimizers obey the firm resolvent inequality.

[Proof note](notes/proof-route-details.txt). The proximal optimality relations give the two-point inequality, hence both nonexpansive maps.

<a id="prox-support-contraction"></a>
### `prox:support-contraction` · proof-ingredient

Two relative supports and corresponding proximal points give the monotonicity/contraction calculation on the closed convex domain.

Statement: [L1949–1950](../paper/main.tex#L1949). Argument or source context: [L1986–1988](../paper/main.tex#L1986).

[`LastIterate.prox_support_contraction`](../LastIterate/ProximalOrbit.lean). Two relative supports and corresponding proximal points give the monotonicity/contraction calculation on the closed convex domain.

[Proof note](notes/proof-route-details.txt). Specialize to the population proximal map and the relative support at the long-step proximal point.

<a id="aux-population-descent"></a>
### `aux:population-descent` · boxed

Population proximal descent

Statement: [L1953–1964](../paper/main.tex#L1953). Argument or source context: [L1966–1973](../paper/main.tex#L1966).

[`LastIterate.Manuscript.aux_population_descent`](../LastIterate/Manuscript/ExplicitOrbit.lean). One objective, eta and canonical orbit; the three-point inequality and descent are joint, and the initial forecast is the same objective's bounded specialization.

[Proof note](notes/explicit-compound.txt). One objective, eta and canonical orbit; the three-point inequality and descent are joint, and the initial forecast is the same objective's bounded specialization.

Proof inputs:

- [`orbit:three`](#orbit-three) — Three point inequality (ingredient, [L1966–1973](../paper/main.tex#L1966)): Proximal optimality followed by the decrement and initial forecast.
- [`orbit:descent`](#orbit-descent) — Exact constituent (ingredient, [L1969–1969](../paper/main.tex#L1969)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="orbit-three"></a>
### `orbit:three` · proof-ingredient

Population proximal optimality tested against arbitrary v, retaining the negative step square.

Statement: [L1954–1992](../paper/main.tex#L1954). Argument or source context: [L1955–1992](../paper/main.tex#L1955).

[`LastIterate.proximal_three_point`](../LastIterate/OneStep.lean). Original comparison against every feasible v for the actual minimizer; retains the squared step.

[Proof note](notes/proximal-orbit.txt). The relative proximal variational inequality holds against every feasible comparator; expanding the squared norm retains the full negative displacement term. There is no assumption that a minimizer lies in the interior.

<a id="orbit-descent"></a>
### `orbit:descent` · proof-ingredient

The exact population proximal step decreases objective value by at least squared displacement divided by eta.

Statement: [L1960–1960](../paper/main.tex#L1960). Argument or source context: [L1969–1969](../paper/main.tex#L1969).

[`LastIterate.ExactProximalRun.decrement`](../LastIterate/DeterministicProx.lean). The exact population proximal step decreases objective value by at least squared displacement divided by eta.

[Proof note](notes/proof-route-details.txt). Apply to each deterministic orbit segment, with its actual proximal minimizers.

<a id="orbit-est"></a>
### `orbit:est` · boxed

Displacement and slope along the population proximal trajectory

Statement: [L1977–1984](../paper/main.tex#L1977). Argument or source context: [L1986–1999](../paper/main.tex#L1986).

[`LastIterate.ProxObjective.orbit_est`](../LastIterate/ProxExistence.lean). Constructed short and long constrained proximal maps. Compares the two actual orbits, splits at floor(k/2) with k=1 separate, and divides the terminal displacement by eta. Canonical theorem uses the paper's proof, not the optional stronger energy estimate.

[Proof note](notes/proximal-orbit.txt). Take F to be the integral population risk; PopulationLossOn.proxObjective establishes the canonical-map interface from paper data. All three numerators have coefficient 3, at the same endpoint and long stepsize k eta. A bound for every i at most k is the stated bound on the finite maximum. The proof uses the actual relative supports.

Proof inputs:

- [`orbit:three`](#orbit-three) — Slope and last displacement (ingredient, [L1992–1998](../paper/main.tex#L1992)): Sum descent against the long-step prox point and compare intervening decreases.
- [`prox:firm-core`](#prox-firm-core) — Motion (ingredient, [L1986–1989](../paper/main.tex#L1986)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`prox:support-contraction`](#prox-support-contraction) — Motion (ingredient, [L1986–1989](../paper/main.tex#L1986)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:three`](#orbit-three) — Proximal telescoping (ingredient, [L1986–1999](../paper/main.tex#L1986)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:descent`](#orbit-descent) — Proximal telescoping (ingredient, [L1986–1999](../paper/main.tex#L1986)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="orbit-tracking"></a>
### `orbit:tracking` · boxed

Distance from the population trajectory

Statement: [L2003–2011](../paper/main.tex#L2003). Argument or source context: [L2013–2028](../paper/main.tex#L2013).

[`LastIterate.FiniteSampleRun.orbit_tracking`](../LastIterate/Tracking/Moments.lean). Both conditional clauses in normalized units. Actual finite maximum, constructed population orbit, bounded stopping date and positive lag measurable there. Explicit constants c=9/512 and 32 for the moment estimate; all real p >= 2.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`orbit:tracking-fixed`](#orbit-tracking-fixed) — Pasting the deterministic starting cells (ingredient, [L2024–2027](../paper/main.tex#L2024)): The fixed-window bound is pasted over possible starts and lags; integration then gives the stopped conditional moment.
- [`step:hyp`](#step-hyp) — Distance recursion (premise, [L2017–2022](../paper/main.tex#L2017)): Use predictable next population proximal point as the one-step comparator.
- [`orbit:three`](#orbit-three) — Distance recursion (ingredient, [L2017–2021](../paper/main.tex#L2017)): Cancel population distance terms using the population three-point inequality with v=w.
- [`ext:azuma`](#ext-azuma) — Tracking norms (external, [L2024–2027](../paper/main.tex#L2024)): Exponential stopped tail and integration control conditional moments.
- [`prob:seed-family`](#prob-seed-family) — Centered tracking noise (ingredient, [L2020–2024](../paper/main.tex#L2020)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`prob:conditional-fresh`](#prob-conditional-fresh) — Centered tracking noise (ingredient, [L2020–2024](../paper/main.tex#L2020)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:tracking-moment-tail`](#orbit-tracking-moment-tail) — Exact constituent (ingredient, [L2024–2027](../paper/main.tex#L2024)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`prob:cell-indicator`](#prob-cell-indicator) — Stop on countably many history cells (ingredient, [L2014–2016](../paper/main.tex#L2014)): The indicator version pastes the fixed-date tracking tails.

<a id="orbit-tracking-fixed"></a>
### `orbit:tracking-fixed` · proof-ingredient

On a deterministic starting cell, stop at first exit and control the genuine population-orbit deviation over the fixed lag using the history conditional at that date.

Statement: [L2004–2008](../paper/main.tex#L2004). Argument or source context: [L2017–2027](../paper/main.tex#L2017).

[`LastIterate.FiniteSampleRun.tracking_fixed_window`](../LastIterate/Tracking/Window.lean). Only the fixed-date conditional tail at normalized unit G. This is the stopped-martingale argument on one deterministic cell; the boxed result separately implements pasting and conditional moments.

[Proof note](notes/intro-displays.txt). For fixed s and k, the conditional maximum from the actual W_s is estimated by exp(-(9/512)b^2) for b>=4. The full boxed theorem pastes these deterministic cell bounds across a stopping date and an adapted lag; they are not the same endpoint.

Proof inputs:

- [`ext:azuma`](#ext-azuma) — First exit before a fixed terminal date (external, [L2024–2027](../paper/main.tex#L2024)): The bounded centered increments are tested on the maximum event conditional on the old history.

<a id="orbit-tracking-moment-tail"></a>
### `orbit:tracking-moment-tail` · proof-ingredient

Conditional sub-Gaussian tail integration yields the tracking Lp estimate.

Statement: [L2006–2010](../paper/main.tex#L2006). Argument or source context: [L2024–2027](../paper/main.tex#L2024).

[`LastIterate.condExp_moment_of_tracking_tail`](../LastIterate/Tracking/MomentBound.lean). Conditional sub-Gaussian tail integration yields the tracking Lp estimate.

[Proof note](notes/proof-route-details.txt). The normalized nonnegative bounded tracking variable has tail exp(-9 a^2/512), a>=4, and pth moment at most (32 sqrt p)^p.

<a id="prob-cell-indicator"></a>
### `prob:cell-indicator` · proof-ingredient

The same conditional cell identity for the indicator of the selected tracking event.

Statement: [L2014–2016](../paper/main.tex#L2014). Argument or source context: [L2014–2016](../paper/main.tex#L2014).

[`LastIterate.condExp_selected_window_indicator`](../LastIterate/Tracking/Stopped.lean). The same conditional cell identity for the indicator of the selected tracking event.

[Proof note](notes/proof-route-details.txt). The bounded indicator is integrable; the cellwise event is selected only by the starting history.

<a id="prob-cell-pasting"></a>
### `prob:cell-pasting` · proof-ingredient

Stopped conditional expectation agrees on each measurable deterministic date/lag cell with its selected fixed-window conditional expectation.

Statement: [L2014–2016](../paper/main.tex#L2014). Argument or source context: [L2014–2016](../paper/main.tex#L2014).

[`LastIterate.condExp_selected_window`](../LastIterate/Tracking/DissStopped.lean). Stopped conditional expectation agrees on each measurable deterministic date/lag cell with its selected fixed-window conditional expectation.

[Proof note](notes/proof-route-details.txt). The integrability and date/lag hypotheses are checked, so the countable pasting loses no factor.

<a id="orbit-diss"></a>
### `orbit:diss` · boxed

Proximal displacement and iterate motion on the final $m$ steps

Statement: [L2032–2041](../paper/main.tex#L2032). Argument or source context: [L2043–2054](../paper/main.tex#L2043).

[`LastIterate.FiniteSampleRun.orbit_diss`](../LastIterate/Tracking/Diss.lean). All three conditional moment inequalities for sigma a stopping time and positive K measurable there. Keeps the original initial residual multiplied by (K/(n-sigma))^beta, beta=log(2)/log(36), universal C=7600. No fixed-start or deterministic-lag replacement.

[Proof note](notes/orbit-diss.txt). For the normalized data take the paper's stopping time, its information-measurable positive m, and N=n-s. All three actual final-window quantities have the stated conditional Lp norm, retaining the same discounted initial residual and the same beta. The numerical 7600 instantiates a universal constant, not a change to an explicit coefficient.

Proof inputs:

- [`orbit:est`](#orbit-est) — Contractive lookback (ingredient, [L2044–2051](../paper/main.tex#L2044)): Bound the endpoint slope of the 36k-step population orbit and its motion at the last scale.
- [`prox:residual`](#prox-residual) — Contractive lookback (ingredient, [L2045–2047](../paper/main.tex#L2045)): Transfer residuals between sample and proximal locations by residual Lipschitzness.
- [`orbit:diss-fixed`](#orbit-diss-fixed) — Exact constituent (ingredient, [L2043–2054](../paper/main.tex#L2043)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`orbit:tracking-fixed`](#orbit-tracking-fixed) — Contractive lookback (ingredient, [L2045–2053](../paper/main.tex#L2045)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:tracking-moment-tail`](#orbit-tracking-moment-tail) — Contractive lookback (ingredient, [L2045–2053](../paper/main.tex#L2045)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`prob:cell-pasting`](#prob-cell-pasting) — Reassemble conditional window moments (ingredient, [L2043–2054](../paper/main.tex#L2043)): Use the selected-window conditional expectation identity.

<a id="orbit-diss-fixed"></a>
### `orbit:diss-fixed` · proof-ingredient

Fixed-date conditional Lp bound for the maximum of the three residual and motion quantities; beta and the original initial residual are retained.

Statement: [L2032–2041](../paper/main.tex#L2032). Argument or source context: [L2043–2054](../paper/main.tex#L2043).

[`LastIterate.FiniteSampleRun.diss_fixed_window`](../LastIterate/Tracking/DissWindow.lean). Fixed-date conditional Lp bound for the maximum of the three residual and motion quantities; beta and the original initial residual are retained.

[Proof note](notes/proof-route-details.txt). The printed stopped estimate is assembled from this deterministic-start and deterministic-lag case.

<a id="aux-checkpoint"></a>
### `aux:checkpoint` · boxed

A checkpoint on the population trajectory

Statement: [L2063–2071](../paper/main.tex#L2063). Argument or source context: [L2073–2084](../paper/main.tex#L2073).

[`LastIterate.Manuscript.aux_checkpoint`](../LastIterate/Manuscript/AuxiliaryStatements.lean). The mapped declaration gives the stated conjunction; the proof note describes its hypotheses, constituents and quantifier order.

[Proof note](notes/statistical-and-stopping-bridges.txt). The same deterministic starting date and remaining horizon, actual population orbit, maximum variation through h and residual at h, with the same dependence on N/k.

Proof inputs:

- [`orbit:checkpoint`](#orbit-checkpoint) — Forecast checkpoint (ingredient, [L2073–2084](../paper/main.tex#L2073)): The complete population checkpoint estimate.

<a id="orbit-checkpoint"></a>
### `orbit:checkpoint` · unboxed

Control forecast increments and remaining residual by tracking distance and intermediate slope.

Statement: [L2063–2070](../paper/main.tex#L2063). Argument or source context: [L2074–2079](../paper/main.tex#L2074).

[`LastIterate.forecast_checkpoint`](../LastIterate/Forecast/Checkpoint.lean). Literal normalized forecasts at common terminal date and the remaining-scale residual. Both displays hold, including h=0, with constant 3 where the text uses a numerical C.

[Proof note](notes/orbit-variation.txt). For every path, h<N and k=N-h both true forecasts are compared: variation is at most 3(L sqrt(N)e+(N/k)e^2), and the later scaled residual is at most sqrt(k)L+sqrt(N/k)e. No conditioning or fixed diameter is inserted.

Proof inputs:

- [`orbit:est`](#orbit-est) — Slope at remaining forecast (ingredient, [L2074–2079](../paper/main.tex#L2074)): Bound endpoint slope and test the two support inequalities against one another.
- [`prox:residual`](#prox-residual) — Residual and distance (ingredient, [L2074–2079](../paper/main.tex#L2074)): Nonexpansive iterates transport tracking discrepancy to forecast distance.

<a id="orbit-variation"></a>
### `orbit:variation` · boxed

Change in predicted risk up to time index $n-j$

Statement: [L2086–2092](../paper/main.tex#L2086). Argument or source context: [L2094–2115](../paper/main.tex#L2094).

[`LastIterate.FiniteSampleRun.orbit_variation`](../LastIterate/Forecast/Variation.lean). Actual maximum of normalized forecast variation for arbitrary stopping start and lag measurable there; both conditional Lp bounds for every p>=2, with the initial residual and the true midpoint minimum slope respectively.

[Proof note](notes/orbit-variation.txt). For the G=1 section, take the actual stopped start and its positive past-measurable lag j<=n-sigma. Both conditional Lp bounds hold for the identical finite maximum through n-j, with costs 1+log(N/j)+p+sqrt(p) times the relevant residual or midpoint slope in the final term only. A common universal constant 10^12 suffices.

Proof inputs:

- [`orbit:est`](#orbit-est) — Forecast variation (ingredient, [L2101–2106](../paper/main.tex#L2101)): Control slopes and endpoint residual on geometrically decreasing lag intervals.
- [`orbit:checkpoint`](#orbit-checkpoint) — Midpoint-slope version (ingredient, [L2113–2114](../paper/main.tex#L2113)): Replace initial residual by midpoint slope in the first interval.
- [`orbit:variation-slope-fixed`](#orbit-variation-slope-fixed) — Exact constituent (ingredient, [L2112–2115](../paper/main.tex#L2112)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`orbit:tracking-fixed`](#orbit-tracking-fixed) — Sub-Gaussian intervals (ingredient, [L2098–2102](../paper/main.tex#L2098)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:variation-residual-fixed`](#orbit-variation-residual-fixed) — Exact constituent (ingredient, [L2094–2111](../paper/main.tex#L2094)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`orbit:checkpoint`](#orbit-checkpoint) — Checkpoint estimates (ingredient, [L2094–2115](../paper/main.tex#L2094)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="orbit-variation-residual-fixed"></a>
### `orbit:variation-residual-fixed` · proof-ingredient

Conditional maximal forecast variation for a fixed positive lag with the start residual source term.

Statement: [L2086–2092](../paper/main.tex#L2086). Argument or source context: [L2094–2111](../paper/main.tex#L2094).

[`LastIterate.FiniteSampleRun.variation_residual_window`](../LastIterate/Forecast/VariationWindow.lean). Conditional maximal forecast variation for a fixed positive lag with the start residual source term.

[Proof note](notes/proof-route-details.txt). The deterministic window theorem also permits any virtual terminal within the horizon.

<a id="orbit-variation-slope-fixed"></a>
### `orbit:variation-slope-fixed` · proof-ingredient

Conditional maximal forecast variation with the midpoint-slope source term, at fixed start and positive lag.

Statement: [L2086–2092](../paper/main.tex#L2086). Argument or source context: [L2112–2115](../paper/main.tex#L2112).

[`LastIterate.FiniteSampleRun.variation_slope_window`](../LastIterate/Forecast/Variation.lean). Conditional maximal forecast variation with the midpoint-slope source term, at fixed start and positive lag.

[Proof note](notes/proof-route-details.txt). The same parameter forecastCost expands to 1+log(N/j)+p+sqrt(p) sigma_s.

<a id="aux-suffix"></a>
### `aux:suffix` · boxed

Suffix motion and terminal forecast variation

Statement: [L2119–2134](../paper/main.tex#L2119). Argument or source context: [L2136–2139](../paper/main.tex#L2136).

[`LastIterate.Manuscript.aux_suffix`](../LastIterate/Manuscript/ExplicitOrbit.lean). One run and population forecast, explicit stopped conditional Lp quantities and deterministic terminal bound with a single dominating numerical constant.

[Proof note](notes/explicit-compound.txt). One run and population forecast, explicit stopped conditional Lp quantities and deterministic terminal bound with a single dominating numerical constant.

Proof inputs:

- [`orbit:midcut`](#orbit-midcut) — Midpoint motion (ingredient, [L2136–2139](../paper/main.tex#L2136)): Conditional suffix moment at the selected lag.
- [`orbit:cut`](#orbit-cut) — Terminal variation (ingredient, [L2136–2139](../paper/main.tex#L2136)): Unconditional terminal positive difference.
- [`orbit:midcut-fixed`](#orbit-midcut-fixed) — Exact constituent (ingredient, [L2136–2138](../paper/main.tex#L2136)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="orbit-midcut"></a>
### `orbit:midcut` · unboxed

Midpoint variant of final-lag motion controlled by sigma rather than initial residual.

Statement: [L2119–2128](../paper/main.tex#L2119). Argument or source context: [L2136–2139](../paper/main.tex#L2136).

[`LastIterate.FiniteSampleRun.orbit_midcut`](../LastIterate/Forecast/Midcut.lean). All three conditional moments of final-window quantities at sigma-measurable j<=floor((n-sigma)/2). The eta sqrt j divisor stays inside each stopped moment and the residual is the original midpoint slope.

[Proof note](notes/orbit-cutoff.txt). The stopping time is bounded, the positive j is measurable in its stopped history, and j is at most half the remaining N. Both displacements and the inclusive maximal motion are normalized inside their conditional moments at eta sqrt(j).

Proof inputs:

- [`orbit:checkpoint`](#orbit-checkpoint) — Midpoint final motion (ingredient, [L2136–2138](../paper/main.tex#L2136)): Control residual at the new initial time by sigma and tracking.
- [`orbit:midcut-fixed`](#orbit-midcut-fixed) — Exact constituent (ingredient, [L2136–2138](../paper/main.tex#L2136)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`orbit:diss-fixed`](#orbit-diss-fixed) — Midpoint final motion (ingredient, [L2136–2138](../paper/main.tex#L2136)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="orbit-midcut-fixed"></a>
### `orbit:midcut-fixed` · proof-ingredient

Selected midpoint suffix at fixed start and lag: conditional pth moment of the scaled maximum, with the original midpoint slope.

Statement: [L2119–2128](../paper/main.tex#L2119). Argument or source context: [L2136–2138](../paper/main.tex#L2136).

[`LastIterate.FiniteSampleRun.midcut_window`](../LastIterate/Forecast/MidcutWindow.lean). Selected midpoint suffix at fixed start and lag: conditional pth moment of the scaled maximum, with the original midpoint slope.

[Proof note](notes/proof-route-details.txt). Multiply by eta sqrt j and take the pth root to obtain the stated fixed-date specialization.

<a id="orbit-cut"></a>
### `orbit:cut` · unboxed

Unconditional terminal increment tail moments including final jump.

Statement: [L2127–2134](../paper/main.tex#L2127). Argument or source context: [L2136–2139](../paper/main.tex#L2136).

[`LastIterate.FiniteSampleRun.orbit_cut`](../LastIterate/Forecast/Cut.lean). True unconditional moment of the positive terminal increment at deterministic lag. Same (k/n)^beta A with A=2/(eta sqrt n) under the actual pairwise diameter bound.

[Proof note](notes/orbit-cutoff.txt). For deterministic k between 1 and n and feasible diameter at most two, the positive terminal forecast jump has an unconditional real Lp bound. The initial residual bound follows from the feasible diameter; the seed field need not be trivial.

Proof inputs:

- [`orbit:variation-residual-fixed`](#orbit-variation-residual-fixed) — Terminal lag increment (ingredient, [L2138–2139](../paper/main.tex#L2138)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:diss-fixed`](#orbit-diss-fixed) — Terminal lag increment (ingredient, [L2138–2139](../paper/main.tex#L2138)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="orbit-steep"></a>
### `orbit:steep` · boxed

Probability of a large midpoint slope at a prescribed risk level

Statement: [L2149–2156](../paper/main.tex#L2149). Argument or source context: [L2158–2346](../paper/main.tex#L2158).

[`LastIterate.FiniteSampleRun.orbit_steep`](../LastIterate/Levels/Steep.lean). Both the all-date and rounded-short-lag events at any specified level [h,h+2] have probability at most 4 exp(-z²/10^13) at their respective thresholds. No predicate about successful tracking is assumed.

[Proof note](notes/orbit-steep.txt). Take the normalized G=1 finite-dimensional run, diameter at most two. The theorem uses the actual dimension, risk, midpoint slope and rounded cutoff. Both thresholds use numerical factor 10^12, with probability constant 4 and exponent constant 10^-13. It also allows an empty time interval and arbitrary real level.

Proof inputs:

- [`steep:integrate`](#steep-integrate) — Numerical bound per amplitude bin (assembly, [L2333–2343](../paper/main.tex#L2333)): The finite lag-group sum has no residual log horizon penalty.
- [`steep:sum`](#steep-sum) — Sum over bins (assembly, [L2340–2345](../paper/main.tex#L2340)): Geometric majorants on both indices give a Gaussian bound uniform in the horizon.
- [`steep:cover`](#steep-cover) — Both visit events (assembly, [L2205–2209](../paper/main.tex#L2205)): Global and late visits lie in the countable union of actual charged events.
- [`orbit:est`](#orbit-est) — Window witnesses (ingredient, [L2192–2199](../paper/main.tex#L2192)): Convert the large midpoint slope to a deterministic separation witness.
- [`orbit:tracking-fixed`](#orbit-tracking-fixed) — Window witnesses (ingredient, [L2171–2177](../paper/main.tex#L2171)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="steep-scales"></a>
### `steep:scales` · proof-ingredient

Select the dyadic visit group and geometrically spaced outer lags.

Statement: [L2164–2168](../paper/main.tex#L2164). Argument or source context: [L2164–2171](../paper/main.tex#L2164).

[`LastIterate.exists_visit_group`](../LastIterate/Levels/Scales.lean), [`LastIterate.exists_steep_last`](../LastIterate/Levels/Scales.lean). Select a dyadic visit group with the extra terminal group n; find the largest admissible 256-fold scale.

[Proof note](notes/orbit-steep.txt). Use j=min(n,2^ceil_log2 N), including the extra endpoint n, and the largest m with 256^m j at most n. Strict j<2N is preserved.

<a id="steep-envelope"></a>
### `steep:envelope` · proof-ingredient

A reweighted maximum of actual errors and deterministic last-scale residual controls motion and displacement.

Statement: [L2178–2190](../paper/main.tex#L2178). Argument or source context: [L2169–2192](../paper/main.tex#L2169).

[`LastIterate.scale_comparison_exact`](../LastIterate/Levels/ExactComparisons.lean). The unrounded contraction is 3 sqrt(256)/255 = 48/255, before the more convenient 1/4 used for the backward geometric sum.

[`LastIterate.scale_comparison`](../LastIterate/Levels/Envelope.lean), [`LastIterate.scale_outer_residual`](../LastIterate/Levels/Envelope.lean), [`LastIterate.scale_initial_residual`](../LastIterate/Levels/Envelope.lean), [`LastIterate.scale_forecast_travel`](../LastIterate/Levels/Envelope.lean). The actual reweighted maximum bounds the residual and forecast travel, including the deterministic final term.

[Proof note](notes/orbit-steep.txt). At the exact coefficient 48/255 the forecast-motion factor is unaltered. Rounding it to 1/4 in the backward induction gives r0 at most 2U and hence the displayed 3U; at the last scale use 16A and the actual finite maximum.

<a id="steep-witness"></a>
### `steep:witness` · proof-ingredient

A steep population orbit supplies two separated feasible points and a relative subgradient with a quadratic risk drop.

Statement: [L2193–2198](../paper/main.tex#L2193). Argument or source context: [L2188–2202](../paper/main.tex#L2188).

[`LastIterate.ProxObjective.steep_orbit_witness`](../LastIterate/Levels/Witness.lean). For the actual population orbit construct the earlier point and supporting step, controlling its norm, separation, risk and drop.

[Proof note](notes/orbit-steep.txt). The tests use the relative supporting vector from the step at floor(N/4), not an arbitrary bounded subgradient at the midpoint. Its lower norm and the actual risk drop z squared / 8 are both part of SteepWitness.

Proof inputs:

- [`orbit:est`](#orbit-est) — Witness construction (ingredient, [L2192–2198](../paper/main.tex#L2192)): Actual orbit movement and endpoint-step estimates bound the norm and separation of the witnesses.

<a id="steep-cover"></a>
### `steep:cover` · proof-ingredient

Global and rounded short-lag thresholds rule out the deterministic maximum so a charged random entry attains it.

Statement: [L2202–2208](../paper/main.tex#L2202). Argument or source context: [L2201–2229](../paper/main.tex#L2201).

[`LastIterate.FiniteSampleRun.steep_visit_cover`](../LastIterate/Levels/VisitCover.lean), [`LastIterate.scaleDetEntry_global`](../LastIterate/Levels/VisitCover.lean), [`LastIterate.scaleDetEntry_local`](../LastIterate/Levels/VisitCover.lean). Under the corresponding deterministic exclusion an actual visit selects a dyadic amplitude bin and a maximizing random entry; the literal cutoff bounds the deterministic entry by 64.

[Proof note](notes/orbit-steep.txt). Take eligible N always true or N below the defined rounded cutoff. The two deterministic-entry theorems rule out its being a maximizer; the random bin and maximizing index only index a union, not a conditioning event.

Proof inputs:

- [`steep:scales`](#steep-scales) — Group selection (ingredient, [L2203–2209](../paper/main.tex#L2203)): The dyadic visit and last outer scale determine whether a random entry must attain the envelope.
- [`steep:visit`](#steep-visit) — Charge selection (ingredient, [L2223–2229](../paper/main.tex#L2223)): The observed visit implies the predictable witness event for the chosen bin and index.

<a id="steep-adapted"></a>
### `steep:adapted` · proof-ingredient

The existence of possible nearby witnesses is measurable before the deviation.

Statement: [L2219–2224](../paper/main.tex#L2219). Argument or source context: [L2214–2224](../paper/main.tex#L2214).

[`LastIterate.ProxObjective.witnessPossibility_closed`](../LastIterate/Levels/ClosedCharge.lean), [`LastIterate.FiniteSampleRun.witness_event_adapted`](../LastIterate/Levels/ClosedCharge.lean). Closed support graph and compact projection yield history measurability at n-K_a, before the charged deviation.

[Proof note](notes/orbit-steep.txt). Closed relative-support graph plus compactness of the two feasible points and the bounded vector implies closed projection. The inverse image is taken in F_(n-K_a), before error and terminal outcome.

<a id="steep-visit"></a>
### `steep:visit` · proof-ingredient

A true visit supplies witnesses for the forecast of each eligible scale.

Statement: [L2223–2226](../paper/main.tex#L2223). Argument or source context: [L2188–2227](../paper/main.tex#L2188).

[`LastIterate.steep_visit_witness`](../LastIterate/Levels/VisitWitness.lean), [`LastIterate.steep_visit_possible_at_scale`](../LastIterate/Levels/VisitWitness.lean). A true steep visit supplies both witnesses near the forecast at each eligible scale.

[Proof note](notes/orbit-steep.txt). Apply the orbit construction at the actual first point W_(n-N), then transport to each eligible forecast v_a. It suffices for bin membership that U is at most 2u; no lower bin bound is needed for this inclusion.

Proof inputs:

- [`steep:envelope`](#steep-envelope) — Movement from the earlier point (ingredient, [L2189–2197](../paper/main.tex#L2189)): Forecast travel and starting residual control place the actual orbit witnesses near the scale forecast.
- [`steep:witness`](#steep-witness) — Witness at a visit (ingredient, [L2192–2199](../paper/main.tex#L2192)): Apply the population-orbit witness to the starting iterate of the visit.

<a id="steep-charge"></a>
### `steep:charge` · proof-ingredient

Conditional tracking before the requisite deviation yields an exponential charge multiplied by the predictable-event probability.

Statement: [L2226–2232](../paper/main.tex#L2226). Argument or source context: [L2219–2233](../paper/main.tex#L2219).

[`LastIterate.FiniteSampleRun.rescaled_tracking_charge`](../LastIterate/Levels/Charge.lean), [`LastIterate.FiniteSampleRun.steep_charge`](../LastIterate/Levels/Charge.lean). The conditional sub-Gaussian tracking bound on the charged event retains its predictable witness probability as a factor.

[Proof note](notes/orbit-steep.txt). The tracking charge holds for any measurable start mask I. Use the witness-possibility event and the interval starting at n-K_a, including the leading floor(j/2) case. Natural a-1 is exactly max(r,0).

Proof inputs:

- [`steep:adapted`](#steep-adapted) — Condition first (ingredient, [L2223–2231](../paper/main.tex#L2223)): Apply the conditional tail on an event measurable in the pre-deviation history.
- [`orbit:tracking-fixed`](#orbit-tracking-fixed) — Conditional tracking (ingredient, [L2226–2231](../paper/main.tex#L2226)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="steep-integrate"></a>
### `steep:integrate` · proof-ingredient

Given the history at the beginning of the window, the close-terminal event has probability at least three quarters; this retains a fixed fraction of each history-measurable visit and converts probabilities to the expected count.

Statement: [L2246–2259](../paper/main.tex#L2246). Argument or source context: [L2237–2343](../paper/main.tex#L2237).

[`LastIterate.charge_close_count`](../LastIterate/Levels/CountingEvents.lean), [`LastIterate.FiniteSampleRun.charge_close_comparison`](../LastIterate/Levels/CountingEvents.lean), [`LastIterate.FiniteSampleRun.sum_steep_charge`](../LastIterate/Levels/CountingEvents.lean). A second conditional tracking bound makes the common terminal endpoint close. Integrate the pathwise cardinality and sum the original charges.

[`LastIterate.FiniteSampleRun.closeEndpoint_conditional`](../LastIterate/Levels/CountingEvents.lean). Given the stated history, the indicator of actual terminal closeness has conditional expectation at least 3/4 almost surely. Integrating on the visit event gives the event-weighted inequality.

[Proof note](notes/orbit-steep.txt). A second fixed-window conditional tracking estimate, not independence of the events, yields (3/4)P(I_j) at most P(I_j intersect D_j). Integrate the pathwise indicator count before bounding the whole sum of charges.

Proof inputs:

- [`steep:count`](#steep-count) — Pointwise count (ingredient, [L2327–2338](../paper/main.tex#L2327)): Apply the cardinality bound outcome by outcome before integrating.
- [`steep:charge`](#steep-charge) — Weighted charge (ingredient, [L2333–2343](../paper/main.tex#L2333)): Multiply the counting estimate by the genuine probability exponent.

<a id="steep-direction"></a>
### `steep:direction` · proof-ingredient

Shared sublevel projection and two support tests bound the lag ratio for nearby directions.

Statement: [L2261–2325](../paper/main.tex#L2261). Argument or source context: [L2237–2325](../paper/main.tex#L2237).

[`LastIterate.ProxObjective.exists_sublevel_projection`](../LastIterate/Levels/Direction.lean), [`LastIterate.SteepWitness.direction_witness`](../LastIterate/Levels/Direction.lean), [`LastIterate.DirectionWitness.scale_ratio`](../LastIterate/Levels/Direction.lean). Select the common nearest sublevel point then test one support at the other witness; nearby directions control the ratio of lags.

[Proof note](notes/orbit-steep.txt). A nonempty actual sublevel has a nearest point; only its minimizing property is used. The two tests of relative supports compare j and J at this same point and control the signed inner product, not its absolute value.

<a id="steep-net"></a>
### `steep:net` · proof-ingredient

A maximal separated set of witness directions gives a cover by small-diameter cells; count the disjoint small balls by comparing Euclidean volumes.

Statement: [L2287–2294](../paper/main.tex#L2287). Argument or source context: [L2287–2294](../paper/main.tex#L2287).

[`LastIterate.entire_direction_cover`](../LastIterate/Levels/ExactComparisons.lean). One net of radius r and size at most (1+2/r)^d for the entire unit sphere, or any subset of the unit ball, with centers in that set.

[`LastIterate.separated_direction_card`](../LastIterate/Levels/Packing.lean), [`LastIterate.finite_direction_cover`](../LastIterate/Levels/Packing.lean). A finite spherical cover is constructed using volume estimates for disjoint Euclidean balls; no unproved external sphere covering premise.

[Proof note](notes/orbit-steep.txt). The cardinality bound applies to any subset of the unit ball and thus to the entire unit sphere. Radius half the required diameter suffices. The counting proof can instead take just its finite set of realized directions, without making a random net measurable.

<a id="steep-count"></a>
### `steep:count` · proof-ingredient

A common angular cell forces a bounded ratio between its largest and smallest lags. Thus it contains only O(1+a+p) dyadic groups (plus the possible terminal group); the cell count is at most exponential in d(1+a+p).

Statement: [L2327–2337](../paper/main.tex#L2327). Argument or source context: [L2287–2338](../paper/main.tex#L2287).

[`LastIterate.visit_group_card_of_ratio`](../LastIterate/Levels/ScaleCount.lean), [`LastIterate.directional_lag_count`](../LastIterate/Levels/ScaleCount.lean). Combine the geometric cover, two-witness scale ratio and actual dyadic lag structure. The upper bound on cardinality is independent of n.

[`LastIterate.DirectionWitness.dyadic_ratio_sharp`](../LastIterate/Levels/ScaleCount.lean). For the two lag witnesses in one angular cell, J ≤ 2^(80+6p+10a) j. The numerical constant 2^80 is independent of the data, horizon, and exponent indices.

[Proof note](notes/orbit-steep.txt). The ratio test bounds each cell by its allowed number of dyadic scales plus the extra endpoint n; finite unions need not partition the boundary. The resulting 2^(100(d+1)(1+a+p)) specializes to the stated universal exponential for d positive.

Proof inputs:

- [`steep:direction`](#steep-direction) — Same-cell comparison (ingredient, [L2296–2331](../paper/main.tex#L2296)): The support inequalities control scale separation in each direction cell.
- [`steep:net`](#steep-net) — Number of cells (ingredient, [L2287–2294](../paper/main.tex#L2287)): The finite spherical cover bounds the number of occupied direction cells.

<a id="steep-sum"></a>
### `steep:sum` · proof-ingredient

After paying for dimension, a Gaussian in the squared amplitude remains summable across both indices.

Statement: [L2340–2345](../paper/main.tex#L2340). Argument or source context: [L2333–2345](../paper/main.tex#L2333).

[`LastIterate.steep_charge_absorb`](../LastIterate/Levels/ChargeSum.lean), [`LastIterate.probReal_iUnion_geometric`](../LastIterate/Levels/ChargeSum.lean). The Gaussian exponent dominates the directional count, with a summable geometric majorant for both indices.

[Proof note](notes/orbit-steep.txt). The dimension-dependent finite count is absorbed at z at least 10^12(1+sqrt d) leaving exp(-z squared/10^13) times (1/2)^(a+b). Two genuine countable unions pay a factor four independent of n.

<a id="orbit-outer"></a>
### `orbit:outer` · boxed

Probability of reaching a high risk level before the cutoff

Statement: [L2348–2353](../paper/main.tex#L2348). Argument or source context: [L2355–2360](../paper/main.tex#L2355).

[`LastIterate.FiniteSampleRun.orbit_outer`](../LastIterate/Levels/Outer.lean). For the actual normalized run bounds the probability of any visit before n-N0 to level 2L. The rounded cutoff and A=2/(eta sqrt n) are unchanged; constants 10^15 and 10^-12 suffice for the unspecified numerical constants.

[Proof note](notes/orbit-outer.txt). An existential visit on a nonempty finite window is the event that its maximum is at least 2L. In the normalized diameter-two section Lean proves failure at most exp(-L/10^12) when L>=10^15(1+A^2). A common C can be 10^15. No probability hypothesis on the path or independence between its dates.

Proof inputs:

- [`orbit:three`](#orbit-three) — Early crossings (ingredient, [L2355–2357](../paper/main.tex#L2355)): Test initial population descent against a minimizer to bound V_0.
- [`orbit:variation-residual-fixed`](#orbit-variation-residual-fixed) — Early crossings (ingredient, [L2356–2359](../paper/main.tex#L2356)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="sign-theorem"></a>
### `sign:theorem` · boxed

A one-sided bound for nested partial sums in every direction

Statement: [L2375–2394](../paper/main.tex#L2375). Argument or source context: [L2398–2479](../paper/main.tex#L2398).

[`LastIterate.Signs.sign_theorem_complete`](../LastIterate/Signs/Complete.lean). One choice of c,C,alpha and integer Q works for fixed dates, the conditional failure indicator given independent random dates and genuine reversed suffix sums. All directions with b(v)<infinity are controlled simultaneously under arbitrary integrable centered iid laws.

[Proof note](notes/sign-theorem.txt). Take the indexed row vectors, full iid sequence and deterministic or independent random dates on the given probability space. All three variants use the same constants. Prefixes and suffixes count genuine sample sums, with the extended-real essential supremum including the zero-support case.

Proof inputs:

- [`sign:products`](#sign-products) — Exceptional blocks (ingredient, [L2423–2434](../paper/main.tex#L2423)): Uniform product bound limits the exceptional indices; it is reused for small-mean directions.
- [`sign:rows`](#sign-rows) — Uniform direction count (ingredient, [L2441–2450](../paper/main.tex#L2441)): Obtain enough positive block projections on the deterministic large-mean direction class.
- [`sign:scalar-growth-law`](#sign-scalar-growth-law) — Separated blocks (ingredient, [L2416–2425](../paper/main.tex#L2416)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`sign:scalar-win-law`](#sign-scalar-win-law) — Non-small projection means (ingredient, [L2439–2443](../paper/main.tex#L2439)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`sign:scalar-growth-law`](#sign-scalar-growth-law) — Scalar projection estimates (ingredient, [L2398–2479](../paper/main.tex#L2398)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`sign:scalar-win-law`](#sign-scalar-win-law) — Scalar projection estimates (ingredient, [L2398–2479](../paper/main.tex#L2398)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`sign:absolute-monotone`](#sign-absolute-monotone) — Scalar projection estimates (ingredient, [L2398–2479](../paper/main.tex#L2398)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="bg-feige"></a>
### `bg:feige` · background

Fixed-direction, fixed-date scalar inequality only; not an ingredient in supplied simultaneous sign proof.

Statement: [L2483–2488](../paper/main.tex#L2483). Argument or source context: [L2483–2488](../paper/main.tex#L2483).

<a id="bg-brownian"></a>
### `bg:brownian` · background

Brownian special case and deletion argument; not used to prove the integrable-increment result.

Statement: [L2490–2499](../paper/main.tex#L2490). Argument or source context: [L2490–2499](../paper/main.tex#L2490).

<a id="sign-growth"></a>
### `sign:growth` · unboxed

Growth of mean absolute projections from independent blocks, symmetrization and Khintchine.

Statement: [L2506–2513](../paper/main.tex#L2506). Argument or source context: [L2521–2537](../paper/main.tex#L2521).

[`LastIterate.Signs.sign_growth_projection_fin`](../LastIterate/Signs/Growth.lean). Applies to any finite iid input, uses only centered first moments, projects along arbitrary v, and supplies K=8. Uses an elementary proof of a sufficient Khintchine constant, not the optional best constant quoted in the TeX.

[Proof note](notes/sign-growth.txt). For any finite iid family of integrable centered vectors and fixed direction, the actual initial m terms, 1<=m<=n, have absolute projection moment at most 8 sqrt(m/n) times the n-sum moment; bounded laws of the paper are included.

Proof inputs:

- [`ext:khintchine`](#ext-khintchine) — Sign randomization (external, [L2526–2537](../paper/main.tex#L2526)): Only a strictly positive fixed numerical lower constant is needed for block growth.
- [`sign:scalar-growth-law`](#sign-scalar-growth-law) — Exact constituent (ingredient, [L2521–2537](../paper/main.tex#L2521)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="aux-sign-scalar"></a>
### `aux:sign-scalar` · boxed

Growth and one-sided fluctuations

Statement: [L2507–2517](../paper/main.tex#L2507). Argument or source context: [L2519–2553](../paper/main.tex#L2519).

[`LastIterate.Manuscript.aux_sign_scalar`](../LastIterate/Manuscript/ExplicitSigns.lean). The very same iid sequence and direction define all partial sums and absolute means; monotonicity, square-root growth and the positive-projection event are joint.

[Proof note](notes/explicit-compound.txt). The very same iid sequence and direction define all partial sums and absolute means; monotonicity, square-root growth and the positive-projection event are joint.

Proof inputs:

- [`sign:growth`](#sign-growth) — Scalar growth (ingredient, [L2519–2553](../paper/main.tex#L2519)): The nested projected absolute means obey the square-root comparison.
- [`sign:win`](#sign-win) — Scalar one-sided event (ingredient, [L2519–2553](../paper/main.tex#L2519)): The normalized law has a numerical positive probability.
- [`sign:scalar-growth-law`](#sign-scalar-growth-law) — Exact constituent (ingredient, [L2521–2537](../paper/main.tex#L2521)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`sign:scalar-win-law`](#sign-scalar-win-law) — Exact constituent (ingredient, [L2538–2552](../paper/main.tex#L2538)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`sign:absolute-monotone`](#sign-absolute-monotone) — Exact constituent (ingredient, [L2519–2521](../paper/main.tex#L2519)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="sign-absolute-monotone"></a>
### `sign:absolute-monotone` · proof-ingredient

Nondecreasing expected absolute centered scalar partial sums.

Statement: [L2507–2511](../paper/main.tex#L2507). Argument or source context: [L2519–2521](../paper/main.tex#L2519).

[`LastIterate.Signs.blockAbs_monotone`](../LastIterate/Signs/Growth.lean). Nondecreasing expected absolute centered scalar partial sums.

[Proof note](notes/proof-route-details.txt). Conditional Jensen applied to the projected law proves the monotonicity assertion.

<a id="sign-scalar-growth-law"></a>
### `sign:scalar-growth-law` · proof-ingredient

Growth bound for the centered integrable scalar pushforward law with numerical constant K=8.

Statement: [L2511–2513](../paper/main.tex#L2511). Argument or source context: [L2521–2537](../paper/main.tex#L2521).

[`LastIterate.Signs.sign_growth`](../LastIterate/Signs/Growth.lean). Growth bound for the centered integrable scalar pushforward law with numerical constant K=8.

[Proof note](notes/proof-route-details.txt). Apply to each scalar projection of the vector draw; the finite projection wrapper performs this pushforward.

<a id="sign-scalar-win-law"></a>
### `sign:scalar-win-law` · proof-ingredient

One-sided positive-probability scalar sum bound at ess-sup one and absolute mean at least one.

Statement: [L2514–2516](../paper/main.tex#L2514). Argument or source context: [L2538–2552](../paper/main.tex#L2538).

[`LastIterate.Signs.sign_win_scalar`](../LastIterate/Signs/Win.lean). One-sided positive-probability scalar sum bound at ess-sup one and absolute mean at least one.

[Proof note](notes/proof-route-details.txt). Apply to the centered scalar pushforward; gamma=1/4 and probability lower bound 1/384 are retained.

<a id="sign-win"></a>
### `sign:win` · unboxed

One-sided fluctuation with numerical probability for a fixed normalized direction.

Statement: [L2514–2516](../paper/main.tex#L2514). Argument or source context: [L2538–2552](../paper/main.tex#L2538).

[`LastIterate.Signs.sign_win_projection_fin`](../LastIterate/Signs/Win.lean). Probability at least 1/384 for the quarter-mean directional win, with the true essential-supremum normalization and no finite-variance input. Product-law first crossing, overshoot and restart give the second moment needed for Paley–Zygmund.

[Proof note](notes/sign-win.txt). Under essential projection supremum one and absolute-sum expectation at least one, the probability of a positive projection at least one quarter of that absolute expectation is at least 1/384 for the fixed direction.

Proof inputs:

- [`sign:scalar-win-law`](#sign-scalar-win-law) — Exact constituent (ingredient, [L2538–2552](../paper/main.tex#L2538)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="ext-khintchine"></a>
### `ext:khintchine` · external-input

The proof needs a positive numerical lower Khintchine constant. The text additionally cites the stronger optional value 1/sqrt(2) (Szarek); distinguish it from the existence assertion actually used.

Statement: [L2526–2529](../paper/main.tex#L2526). Argument or source context: [L2526–2537](../paper/main.tex#L2526).

[`LastIterate.Signs.l1_khintchine_optimal`](../LastIterate/Signs/OptimalKhintchine.lean), [`LastIterate.Signs.l1_khintchine_two_of_optimal`](../LastIterate/Signs/OptimalKhintchine.lean). The optional numerical constant 1/sqrt(2) as well as the weaker 1/2 actually used in the block argument. Derived on the actual independent uniform sign cube from its even Poincare inequality, not assumed as a citation.

[Proof note](notes/additional-arguments.txt). Both the value c=1/sqrt(2) and the numerical lower constant actually used are proved. This is the fair-sign lower inequality, not a claim about integrability of a block fourth moment.

<a id="sign-products"></a>
### `sign:products` · boxed

Products of normalized projections

Statement: [L2563–2573](../paper/main.tex#L2563). Argument or source context: [L2575–2609](../paper/main.tex#L2575).

[`LastIterate.Signs.sign_products`](../LastIterate/Signs/Products.lean). A single exceptional set works for all directions with positive denominators. Independent integrable nonidentical vectors allowed; exact C0=1+3 log 2, failure at most exp(-r) for q<=r. Uses the symmetric tensor majorant, subset product expansion and Markov.

[Proof note](notes/sign-products.txt). Independent integrable q-dimensional random vectors may have distinct laws; a single measurable exceptional set is uniform in v for all positive denominators. The exact deterministic bound (1+3 log 2)r and exp(-r) probability hold. A measurable envelope bounds the same symmetric tensor suprema before applying Markov.

Proof inputs:

- [`sign:tensor`](#sign-tensor) — Uniform product bound (ingredient, [L2591–2606](../paper/main.tex#L2591)): Apply determinant-basis estimate to symmetric tensors before the subset sum and Markov step.

<a id="sign-tensor"></a>
### `sign:tensor` · proof-ingredient

Maximal determinant basis on the quotient seminorm space, then tensor dimension for subset products.

Statement: [L2575–2589](../paper/main.tex#L2575). Argument or source context: [L2575–2600](../paper/main.tex#L2575).

[`LastIterate.Signs.symmetric_product_envelope`](../LastIterate/Signs/SymmetricProducts.lean). Symmetric degree-s monomials indexed by multisets, with dimension bound choose(q+s-1,s). Integrability and factorization follow from independence, not from assumed higher moments. Uses a measurable majorant controlling all directions.

[Proof note](notes/sign-products.txt). After quotienting out the null L1 directions, the symmetric degree-r product space contributes the binomial dimension. A single full-measure set handles all directions, with only the specified block independence.

<a id="sign-rows"></a>
### `sign:rows` · boxed

Positive projections of independent vectors

Statement: [L2626–2635](../paper/main.tex#L2626). Argument or source context: [L2637–2693](../paper/main.tex#L2637).

[`LastIterate.Signs.sign_rows`](../LastIterate/Signs/Rows.lean). The positive lower count pm/4 holds simultaneously outside one measurable exceptional event. The constants precede the dimension, the laws and the direction set. Only row independence and integrable first moments are used, not identical distribution or measurability of V.

[Proof note](notes/sign-rows.txt). Instantiate the finite independent integrable rows, the deterministic set V and each row's positive projection scale. The exceptional probability and pm/4 count use the manuscript's quantifiers; proof of the needed homogeneous face count uses a direct deletion and restriction recurrence including ties.

Proof inputs:

- [`sign:swaps`](#sign-swaps) — Many rows pass simultaneously (ingredient, [L2662–2681](../paper/main.tex#L2662)): Replace the continuum of directions by sign patterns in the doubled sample and use exchange invariance.
- [`ext:row-hoeffding`](#ext-row-hoeffding) — Ghost rows (external, [L2658–2663](../paper/main.tex#L2658)): At a selected failing direction the independent second array passes at least 3pm/4 tests with probability at least one half.

<a id="sign-swaps"></a>
### `sign:swaps` · proof-ingredient

Pairwise independent exchanges preserve unlike row laws; count sign patterns including ties, apply Hoeffding.

Statement: [L2652–2663](../paper/main.tex#L2652). Argument or source context: [L2654–2681](../paper/main.tex#L2654).

[`LastIterate.Signs.paired_exchange_preserves`](../LastIterate/Signs/RowSwap.lean), [`LastIterate.Signs.paired_discrepancy_tail`](../LastIterate/Signs/RowSwap.lean). Coordinatewise pairs retain their possibly nonidentical laws. The finite-pattern union controls the ghost discrepancy.

[Proof note](notes/sign-rows.txt). For independent paired copies with each row retaining its own law, coordinate-pair swaps preserve the joint law. Over countably many directions the discrepancy tail is bounded by faceCapacity(4Mm,q) exp(-t^2/(2m)), including arrangement boundary signs.

Proof inputs:

- [`ext:row-hoeffding`](#ext-row-hoeffding) — Random exchanges (external, [L2677–2680](../paper/main.tex#L2677)): Condition on the two arrays, fix a sign pattern including ties, then bound the tail of its sum under the independent fair exchange signs.
- [`ext:cover`](#ext-cover) — Sign-pattern count (external, [L2667–2677](../paper/main.tex#L2667)): Bound regions in every face span; include ties and nonidentically distributed rows.

<a id="ext-row-hoeffding"></a>
### `ext:row-hoeffding` · external-input

Independent bounded-sum Hoeffding for the ghost counts and for the fair sign discrepancy; distinct from the conditional centered-loss MGF in the averaged trajectory proof.

Statement: [L2659–2662](../paper/main.tex#L2659). Argument or source context: [L2658–2680](../paper/main.tex#L2658).

[`LastIterate.Signs.signed_exchange_tail`](../LastIterate/Signs/RowConcentration.lean), [`LastIterate.Signs.independent_pass_lower_tail`](../LastIterate/Signs/RowConcentration.lean). The actual Hoeffding bounds for independent exchange signs and independent ghost passes. No zero-mean loss-oracle specialization.

[Proof note](notes/applications-secondary-review.txt). Two distinct independent-product inequalities are proved: the fair Rademacher weighted discrepancy and the lower tail of a count of possibly nonidentical pass indicators. Neither uses conditioning on row acceptance.

<a id="ext-cover"></a>
### `ext:cover` · external-input

Classical hyperplane region recurrence; counting lower-dimensional spans accounts for ties.

Statement: [L2669–2676](../paper/main.tex#L2669). Argument or source context: [L2669–2676](../paper/main.tex#L2669).

[`LastIterate.Signs.facePatterns_card_le`](../LastIterate/Signs/Arrangements.lean), [`LastIterate.Signs.faceCapacity_le_ratio_pow`](../LastIterate/Signs/Arrangements.lean). Proves the deletion and restriction count including lower-dimensional ties. This is the needed bound on all faces, not a claim that the complete literature theorem was restated verbatim.

[Proof note](notes/applications-secondary-review.txt). The face count includes zero signs by counting the restrictions on lower-dimensional spans. The explicit e-squared times n/q bound on capacity suffices for the manuscript's coarser exponent when q is positive and n is at least q.

<a id="sign-sharpness"></a>
### `sign:sharpness` · example

With at most q dates, orthogonal direction and scalar CLT rule out simultaneous signs with probability tending to one.

Statement: [L2700–2707](../paper/main.tex#L2700). Argument or source context: [L2708–2726](../paper/main.tex#L2708).

[`LastIterate.Signs.sign_dates_sharpness`](../LastIterate/Signs/Sharpness.lean), [`LastIterate.Signs.nullMeasurableSet_unitBallDateFailure`](../LastIterate/Signs/Sharpness.lean). For every 1<=r<=q and integer Q>=1, the strict all-date failure event uses the original iid uniform-ball increments and the same extended-real essential support. Its probability tends to one and it is completed-measurable.

[Proof note](notes/sign-sharpness.txt). Use the numerical integer Q of sign:theorem, which is at least eight; no other constants are used. Centering, positive variance, exact support normalization and independent measurable orthogonal selection are proved. The event is strictly below minus the actual support at every original prefix.

Proof inputs:

- [`sign:sharp-direction`](#sign-sharp-direction) — Common projected prefixes (construction, [L2708–2715](../paper/main.tex#L2708)): Select the unit direction measurably from later increments, independently of the first prefix, so all projected prefixes agree.
- [`sign:sharp-rotation`](#sign-sharp-rotation) — Random to fixed projection (ingredient, [L2716–2717](../paper/main.tex#L2716)): All fixed unit score laws coincide by rotational invariance; independence transfers this to the random unit direction.
- [`ext:sharp-clt`](#ext-sharp-clt) — Escape on one coordinate (external, [L2718–2720](../paper/main.tex#L2718)): Apply the scalar iid central limit theorem at positive variance; its non-atomic limit yields escape above the absolute threshold one.

<a id="sign-sharp-direction"></a>
### `sign:sharp-direction` · construction

Select the first nonzero projected coordinate in the later increments' orthogonal complement measurably, including rank-deficient input.

Statement: [L2708–2712](../paper/main.tex#L2708). Argument or source context: [L2708–2715](../paper/main.tex#L2708).

[`LastIterate.Signs.exists_measurable_orthogonal_unit`](../LastIterate/Signs/SharpDirection.lean). Every array of d<q vectors has an everywhere measurable choice of unit vector orthogonal to every row: choose the first nonzero Gram-Schmidt residual of a standard coordinate vector.

[Proof note](notes/sign-sharpness.txt). When fewer than q vectors have been seen, a Borel unit direction annihilating all of them is obtained by the first nonzero residual. This includes rank-deficient and all-zero prefixes.

<a id="sign-sharp-rotation"></a>
### `sign:sharp-rotation` · proof-ingredient

Conditioning on an independent random unit direction preserves the law of the projection of the first isotropic prefix.

Statement: [L2716–2717](../paper/main.tex#L2716). Argument or source context: [L2713–2717](../paper/main.tex#L2713).

[`LastIterate.Signs.uniformUnitBall_prefix_projection_identDistrib`](../LastIterate/Signs/SharpProjection.lean), [`LastIterate.Signs.independent_unit_prefix_projection_tail`](../LastIterate/Signs/SharpProjection.lean). Reflections preserve the normalized ball law and hence every finite iid prefix law; integrating over an independent random unit direction gives precisely the common fixed-direction tail.

[Proof note](notes/sign-sharpness.txt). Isotropy identifies the projected prefix laws in deterministic equal-norm directions. Independence then permits a random unit direction constructed from a disjoint block, without treating a prefix-dependent direction as fixed.

<a id="ext-sharp-clt"></a>
### `ext:sharp-clt` · external-input

The scalar iid central limit theorem with positive variance implies escape of an unnormalized centered walk from a fixed interval.

Statement: [L2718–2720](../paper/main.tex#L2718). Argument or source context: [L2718–2720](../paper/main.tex#L2718).

[`LastIterate.Signs.iid_sum_abs_gt_one_tendsto`](../LastIterate/Signs/SharpCLT.lean). Project specialization of mathlib's proved scalar iid CLT: subtracted inverse square root, continuous mapping and portmanteau turn positive variance into escape from [-1,1].

[Proof note](notes/applications-secondary-review.txt). The invoked scalar iid CLT has an L2 mean-zero increment of strictly positive variance. Applying escape on shrinking normalized intervals gives probability tending to one for the absolute unscaled sum exceeding one.

<a id="panel-tangent"></a>
### `panel:tangent` · boxed

A sample subgradient whose mean controls the population risk

Statement: [L2745–2759](../paper/main.tex#L2745). Argument or source context: [L2763–2818](../paper/main.tex#L2763).

[`LastIterate.Panel.panel_tangent`](../LastIterate/Panel/FiniteAnchors.lean). For every positive epsilon a finite deterministic anchor set, a Borel choice from the old point only and Borel fields on the original observation space. The same mean plane satisfies both inequalities for every feasible w, with exactly 3 epsilon and the original minimum relative slope.

[Proof note](notes/panel-tangent.txt). Take E equal to real Euclidean d-space. The integrable feasible anchor gives nonemptiness. The selected vector supports the original sample loss even pointwise for every z; its actual mean dominates the minimum-relative-slope minorant with exactly 3 epsilon. The same finite set, selector and fields work for every initial v0 and every comparator w.

Proof inputs:

- [`panel:extension`](#panel-extension) — Global sample supporting planes (construction, [L2771–2779](../paper/main.tex#L2771)): The global convex Lipschitz extension agrees on H and is continuous in the varying sample loss for measurable selection. This is not itself subdifferentiation under the integral.
- [`panel:interchange`](#panel-interchange) — A population slope realized as a mean (ingredient, [L2791–2797](../paper/main.tex#L2791)): Combine the equality for the extension with the normal cone correction at the feasible boundary.
- [`ext:selection`](#ext-selection) — Mean support selection (external, [L2782–2790](../paper/main.tex#L2782)): Select maximizer of the test-direction linear form before comparing support functions.
- [`ext:sumrule`](#ext-sumrule) — Constrained support (external, [L2791–2798](../paper/main.tex#L2791)): Separate a normal-cone vector before bounding the support of the mean; the mean need not be minimum norm.
- [`panel:anchor-plane`](#panel-anchor-plane) — Use the realized sample mean (ingredient, [L2811–2815](../paper/main.tex#L2811)): Use its upper supporting bound and its lower bound from the minimum relative norm.
- [`panel:anchor-net`](#panel-anchor-net) — Two-coordinate approximation (construction, [L2800–2814](../paper/main.tex#L2800)): Use both tolerances and the domain diameter to preserve the three epsilon remainder.
- [`prox:extension-convex`](#prox-extension-convex) — Boundary-safe slopes (ingredient, [L2769–2774](../paper/main.tex#L2769)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`prox:extension-agrees`](#prox-extension-agrees) — Boundary-safe slopes (ingredient, [L2769–2774](../paper/main.tex#L2769)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`prox:extension-lipschitz`](#prox-extension-lipschitz) — Boundary-safe slopes (ingredient, [L2769–2774](../paper/main.tex#L2769)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`prox:extension-support`](#prox-extension-support) — Boundary-safe slopes (ingredient, [L2769–2774](../paper/main.tex#L2769)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="panel-sample-law"></a>
### `panel:sample-law` · construction

Compact uniform closure of the normalized sample functions; the measurable map into it pushes the original observation law forward.

Statement: [L2764–2770](../paper/main.tex#L2764). Argument or source context: [L2764–2770](../paper/main.tex#L2764).

[`LastIterate.Panel.sampleMap_compact_closure`](../LastIterate/Panel/SampleLaw.lean), [`LastIterate.Panel.sampleParameter_hasLaw`](../LastIterate/Panel/SampleLaw.lean), [`LastIterate.Panel.sampleSpace_extension_convex`](../LastIterate/Panel/SampleLaw.lean), [`LastIterate.Panel.parameterExtension_continuous`](../LastIterate/Panel/SampleLaw.lean). Actual pushforward of the paper's law to the compact uniform closure, even when the original observation space is only measurable. All limit functions preserve the required properties.

[Proof note](notes/panel-tangent.txt). Center on the actual compact feasible domain, push the random continuous function into its compact closure, and transfer its law. Convexity and joint continuity also hold for limiting functions that are not realized samples.

<a id="panel-extension"></a>
### `panel:extension` · construction

Extend each normalized sample loss to the whole ambient space, retaining its convexity and Lipschitz bound; the extension depends jointly continuously on the point and the sample function in the uniform norm.

Statement: [L2771–2774](../paper/main.tex#L2771). Argument or source context: [L2771–2774](../paper/main.tex#L2771).

[`LastIterate.Panel.normalized_sample_extension`](../LastIterate/Panel/Extension.lean), [`LastIterate.Panel.extend_joint_continuous`](../LastIterate/Panel/Extension.lean). The infimal extension is constructed for each normalized sample loss, with no sample minimizer. Agreement, convexity and unit Lipschitzness are proved. For compact H, global stability is bounded by the sum of the change in x and the uniform distance between sample functions.

[Proof note](notes/sample-extension.txt). The infimum extension of each anchored unit-Lipschitz sample agrees on H, stays convex and copes with changes of both point and sample function in the uniform metric. It is this extension, not an abstract choice of subgradient, that is integrated.

<a id="ext-selection"></a>
### `ext:selection` · external-input

Measurable maximum theorem at compact sections on pushed-forward function space; second application at finite simplex.

Statement: [L2776–2786](../paper/main.tex#L2776). Argument or source context: [L2776–2786](../paper/main.tex#L2776).

[`LastIterate.Panel.measurable_max_of_closed_hits`](../LastIterate/Panel/Selection.lean), [`LastIterate.Panel.closed_hits_of_compact_graph`](../LastIterate/Panel/Selection.lean), [`LastIterate.Panel.selector_of_closed_hits`](../LastIterate/Panel/Selection.lean). The compact-fiber selector supplies the selection step for both uses: measurable maximizing support at anchors and separately a proved closed argmin graph for changing simplex objectives at the forecast.

[Proof note](notes/applications-secondary-review.txt). A closed-hits measurable nonempty compact maximizing fibre has a measurable selector; projection of a closed compact-fibre graph supplies the hit condition on the pushed-forward parameter space. No standard-Borel structure on the raw observation is added.

<a id="panel-fibers"></a>
### `panel:fibers` · proof-ingredient

The global sample subgradients at a fixed anchor form nonempty compact sections with closed graph and norm at most one.

Statement: [L2776–2781](../paper/main.tex#L2776). Argument or source context: [L2771–2781](../paper/main.tex#L2771).

[`LastIterate.Panel.supportFiber_closed_graph`](../LastIterate/Panel/AnchorSupports.lean), [`LastIterate.Panel.supportFiber_nonempty`](../LastIterate/Panel/AnchorSupports.lean), [`LastIterate.Panel.global_support_norm_le`](../LastIterate/Panel/AnchorSupports.lean). At each fixed ambient anchor, all global supporting vectors lie in the unit ball; the graph is closed over the space of normalized sample losses. Closed sections of this compact ball are compact.

[Proof note](notes/panel-tangent.txt). At each fixed anchor the global supporting-vector graph is closed, its fibers nonempty and contained in the closed unit ball. Compactness follows here in finite dimension; relative boundary normals are not claimed to be bounded.

Proof inputs:

- [`panel:sample-law`](#panel-sample-law) — Sections on the actual compact sample space (construction, [L2771–2781](../paper/main.tex#L2771)): The normalization and its uniform closure preserve the common Lipschitz bound and convexity.
- [`panel:extension`](#panel-extension) — Closed graph of supporting planes (construction, [L2771–2781](../paper/main.tex#L2771)): Joint continuity makes each comparison a closed condition; global convexity gives nonempty sections.

<a id="panel-l2"></a>
### `panel:l2` · proof-ingredient

A bounded closed convex constraint on selections defines a weakly compact subset of the genuine Hilbert space of square-integrable selections.

Statement: [L2777–2781](../paper/main.tex#L2777). Argument or source context: [L2777–2781](../paper/main.tex#L2777).

[`LastIterate.Panel.weak_compact_selections`](../LastIterate/Panel/WeakCompact.lean), [`LastIterate.Panel.selectionSet_convex`](../LastIterate/Panel/WeakCompact.lean). The generic result covers any closed convex uniformly bounded fibers on a probability space. L² is not assumed finite dimensional. Nonemptiness for the particular subgradients requires a selector.

[Proof note](notes/panel-tangent.txt). Convex norm-closed selections are L2 equivalence classes satisfying the fiber constraint almost everywhere. The unit bound under the probability measure makes the selection set bounded and hence weakly compact in the Hilbert space.

<a id="panel-interchange"></a>
### `panel:interchange` · unboxed

The subdifferential of the extended mean risk equals the integrals of measurable selections of the individual sample subdifferentials.

Statement: [L2782–2784](../paper/main.tex#L2782). Argument or source context: [L2782–2790](../paper/main.tex#L2782).

[`LastIterate.Panel.subdifferential_interchange`](../LastIterate/Panel/Interchange.lean). Equality of sets for the actual mean extension and the actual L² classes. No closure on the right. Borel representatives on the original sample space are obtained at the next step.

[Proof note](notes/panel-tangent.txt). At the paper's deterministic feasible a the actual subdifferential equals the set of integrals for the compact function-space law. The result even allows ambient a. Closedness, directionwise maximization and dominated convergence are all proved.

Proof inputs:

- [`panel:mean-compact`](#panel-mean-compact) — Test two compact sets (ingredient, [L2782–2785](../paper/main.tex#L2782)): Closedness of the set of actual means permits separation without passing to unattained limits.
- [`panel:argmax`](#panel-argmax) — Integrate the directional winner (ingredient, [L2785–2789](../paper/main.tex#L2785)): Each direction has a measurable maximizing selector for the common sample law.
- [`panel:direction-test`](#panel-direction-test) — Directional derivative comparison (ingredient, [L2787–2790](../paper/main.tex#L2787)): Apply dominated convergence, with the norm of the fixed direction as a common bound.

<a id="panel-mean-agrees"></a>
### `panel:mean-agrees` · proof-ingredient

On H the integral of the extended sample losses plus the reference risk equals the original risk.

Statement: [L2782–2784](../paper/main.tex#L2782). Argument or source context: [L2764–2784](../paper/main.tex#L2764).

[`LastIterate.Panel.meanExtension_agrees`](../LastIterate/Panel/MeanExtension.lean). Uses the original pushforward law and integrability at each feasible x, not merely abstract equality in distribution.

[Proof note](notes/panel-tangent.txt). Integrate the centered extension and restore the genuine integrable anchor offset. On every feasible point the resulting ambient mean extension agrees with populationRisk, not just up to an unspecified constant.

Proof inputs:

- [`panel:sample-law`](#panel-sample-law) — Recover original risk (construction, [L2764–2784](../paper/main.tex#L2764)): Substitute the actual observation law into the mean integral, then cancel the normalization at the reference.

<a id="panel-mean-compact"></a>
### `panel:mean-compact` · proof-ingredient

The set of integrals of the constrained L² classes is compact in the finite-dimensional ambient space, not just relatively compact.

Statement: [L2782–2785](../paper/main.tex#L2782). Argument or source context: [L2777–2785](../paper/main.tex#L2777).

[`LastIterate.Panel.compact_means`](../LastIterate/Panel/WeakCompact.lean). The set of integrals itself is compact, via weak continuity of the bounded linear map and finite dimensionality of the target.

[Proof note](notes/panel-tangent.txt). Integration on L2 is bounded linear and weakly continuous; its image on the weakly compact selection set is compact in finite-dimensional target norm. No pointwise compactness of an arbitrary sequence of selectors is assumed.

Proof inputs:

- [`panel:l2`](#panel-l2) — No closure taken after integration (ingredient, [L2777–2785](../paper/main.tex#L2777)): Integration is weakly continuous into the finite-dimensional ambient space.

<a id="panel-argmax"></a>
### `panel:argmax` · proof-ingredient

At the anchor, for each fixed test direction a Borel choice attains the maximum over all sample supporting slopes.

Statement: [L2785–2788](../paper/main.tex#L2785). Argument or source context: [L2776–2788](../paper/main.tex#L2776).

[`LastIterate.Panel.exists_measurable_directional_support`](../LastIterate/Panel/AnchorSupports.lean). For each direction the Borel choice maximizes over the entire ambient subdifferential, not a discrete subset. The choice is defined everywhere on the actual compactum.

[Proof note](notes/panel-tangent.txt). Fix anchor and test direction first. A Borel selector on the compact sample-parameter space attains the true support maximum in that direction at every parameter; simultaneous selection over all directions is not required.

Proof inputs:

- [`panel:fibers`](#panel-fibers) — Directional optimizer (ingredient, [L2776–2788](../paper/main.tex#L2776)): Select over the whole unit-ball constraint, containing every global support.
- [`ext:selection`](#ext-selection) — Borel maximizer (external, [L2785–2788](../paper/main.tex#L2785)): Apply a measurable maximum theorem to the compact sections for the fixed direction.

<a id="panel-direction-test"></a>
### `panel:direction-test` · proof-ingredient

Directional support equals the limit of the positive difference quotients of the convex Lipschitz extension.

Statement: [L2787–2790](../paper/main.tex#L2787). Argument or source context: [L2785–2790](../paper/main.tex#L2785).

[`LastIterate.Panel.testQuot_tendsto`](../LastIterate/Panel/Directional.lean), [`LastIterate.Panel.testQuot_bound`](../LastIterate/Panel/Directional.lean). The positive test sequence reciprocal(i+1) suffices to identify the supporting derivative. Convexity and bounded supports suffice; no differentiability premise.

[Proof note](notes/panel-tangent.txt). Positive difference quotients for the actual extension converge to the directional support maximum with absolute bound by the norm of the direction; this supplies domination for passage to the mean.

<a id="ext-sumrule"></a>
### `ext:sumrule` · external-input

Convex-analysis Theorem 23.8 for finite ambient extension plus indicator.

Statement: [L2791–2793](../paper/main.tex#L2791). Argument or source context: [L2791–2793](../paper/main.tex#L2791).

[`LastIterate.Panel.support_normal_decomposition`](../LastIterate/Panel/NormalCone.lean). Proves the nontrivial indicator-sum decomposition for a continuous finite convex ambient function, any convex H and any relative support. Does not claim a formalization of the full general sum rule for two extended-valued functions.

[Proof note](notes/applications-secondary-review.txt). At a feasible point of a convex H, a relative support of an everywhere finite continuous convex extension splits into an ambient support plus a true normal. This is the direction of the indicator sum rule required by the panel argument.

<a id="panel-anchor-plane"></a>
### `panel:anchor-plane` · proof-ingredient

At each fixed anchor the mean of a genuine sample selection supports the risk and obeys the lower bound involving the minimum RELATIVE slope.

Statement: [L2794–2798](../paper/main.tex#L2794). Argument or source context: [L2791–2798](../paper/main.tex#L2791).

[`LastIterate.Panel.anchor_mean_plane`](../LastIterate/Panel/AnchorMean.lean). The same mean of actual Borel bounded sample subgradients both supports F on H and dominates the affine lower plane with the minimum relative slope at the anchor.

[Proof note](notes/panel-tangent.txt). At a fixed anchor the selected sample vectors are measurable, bounded by one and support their samples; the constrained normal decomposition of their mean gives the tilted affine floor. Individual sample vectors need not be minimum-norm relative supports.

Proof inputs:

- [`panel:interchange`](#panel-interchange) — Realize the ambient part of the minimum slope (ingredient, [L2791–2798](../paper/main.tex#L2791)): The decomposition supplies an ambient subgradient; interchange supplies a realization with this very mean.
- [`ext:sumrule`](#ext-sumrule) — Resolve the boundary normal (external, [L2791–2798](../paper/main.tex#L2791)): Decompose the minimum relative support as a global supporting mean plus an outward normal.
- [`panel:mean-agrees`](#panel-mean-agrees) — Restrict to H (ingredient, [L2791–2798](../paper/main.tex#L2791)): Transfer the risk values at the anchor and every feasible comparator from the extension back to the original risk.

<a id="panel-anchor-net"></a>
### `panel:anchor-net` · construction

Finite graph net with original points as centers and a Borel first admissible center; no closed-graph assumption on the minimal slope function.

Statement: [L2800–2810](../paper/main.tex#L2800). Argument or source context: [L2800–2810](../paper/main.tex#L2800).

[`LastIterate.Panel.slope_graph_choice`](../LastIterate/Panel/FiniteAnchors.lean), [`LastIterate.Panel.finite_graph_choice`](../LastIterate/Panel/FiniteAnchors.lean). Any compact metric X and Borel slope into [0,1]; choose points of the actual graph and a Borel finite-valued map with both prescribed tolerances. slope_graph_choice applies this construction to the exact minimum relative slope.

[Proof note](notes/panel-tangent.txt). Use total boundedness of the graph of point and relative slope in the compact product to choose finitely many centers on the graph; the first eligible center defines a Borel map with the required separate location and slope tolerances.

Proof inputs:

- [`panel:slope-borel`](#panel-slope-borel) — Choose a center before receiving samples (ingredient, [L2807–2810](../paper/main.tex#L2807)): Coordinate distances and slope tests are measurable, so the first admissible index is measurable.

<a id="panel-slope-borel"></a>
### `panel:slope-borel` · proof-ingredient

The constrained minimum slope is Borel on H by closedness of its sublevels.

Statement: [L2808–2810](../paper/main.tex#L2808). Argument or source context: [L2808–2810](../paper/main.tex#L2808).

[`LastIterate.ProxObjective.slope_measurable`](../LastIterate/Forecast/Slope.lean), [`LastIterate.ProxObjective.slope_lowerSemicontinuous`](../LastIterate/Forecast/Slope.lean). No interior assumption on the domain; projects a closed relative-support graph restricted to a compact ball.

[Proof note](notes/panel-tangent.txt). Relative support slope on the feasible subtype has closed sublevels and is Borel for an arbitrary qualifying ProxObjective; specialize to the population objective of the actual sample losses.

<a id="panel-fixed-contract"></a>
### `panel:fixed-contract` · premise

The quantified fixed-panel property used as an internal input to the crossing estimate; not an additional assumption of the main theorem.

Statement: [L2823–2855](../paper/main.tex#L2823). Argument or source context: [L2857–2968](../paper/main.tex#L2857).

[`LastIterate.Panel.FixedPanelUniform`](../LastIterate/Panel/Local.lean). The quantified fixed-panel property used as an internal input to the crossing estimate; not an additional assumption of the main theorem.

[Proof note](notes/proof-route-details.txt). It is established by panel_local_fixed and instantiated with those same constants by the configured proof.

<a id="panel-local"></a>
### `panel:local` · boxed

Comparisons with earlier points on a common sample suffix

Statement: [L2823–2855](../paper/main.tex#L2823). Argument or source context: [L2857–2968](../paper/main.tex#L2857).

[`LastIterate.Panel.panel_local`](../LastIterate/Panel/LocalMain.lean). Universal c,C,gamma,Q for every given positive motion constant. Original learner, finite stopping start, history-known lengths, actual conditional product-uniform row, and comparison points chosen at random n-J without the row. One event for the strict low-risk count and all simplex weights, or only the count for the empty list. Both terminal-history and pointwise-outside versions.

[Proof note](notes/panel-local.txt). Specialize the stopped theorem to a fixed s if desired. ConditionalPanelRow says exactly that conditional on the full ordinary learner the selected row has the given product of uniform integer laws, with its parameters already known at s. The motion power inequality is the displayed conditional Lp premise by nonnegativity and integrability. The affine score is calculated from centered differences to cancel raw loss offsets. The original strict candidate count, the same retained lag for both tests and the unit coefficient on eta times the chord norm are preserved.

Proof inputs:

- [`panel:actual-draw`](#panel-actual-draw) — Conditional sampling on the actual experiment (construction, [L2921–2925](../paper/main.tex#L2921)): Fix a past-known prescription cell while preserving the law of the original observed row, then localize conditional probabilities on the stopped history.
- [`panel:tangent-floor`](#panel-tangent-floor) — Pointwise lower bound (ingredient, [L2913–2915](../paper/main.tex#L2913)): The common affine lower floor also bounds every original risk from below.
- [`panel:fix-lags`](#panel-fix-lags) — Cost per drawn lag (construction, [L2893–2894](../paper/main.tex#L2893)): Measurability at ordinary terminal history and independence of the row preserve the deterministic-lag error budget.
- [`panel:window-mean`](#panel-window-mean) — Risk budget for thinning (ingredient, [L2913–2917](../paper/main.tex#L2913)): Proximal forecasts convert the average of the actual population risks into the required variation-dependent upper bound.
- [`panel:thin-lags`](#panel-thin-lags) — Intersect candidate and sign successes (ingredient, [L2948–2950](../paper/main.tex#L2948)): A strict upper count of threshold violations cannot cover all sign-successful lags.
- [`panel:fresh-chord`](#panel-fresh-chord) — Replace the score cap (ingredient, [L2944–2949](../paper/main.tex#L2944)): Under the floor and variation event use the exact chord norm for the additive one-sided success threshold.
- [`panel:weighted-suffix`](#panel-weighted-suffix) — Oriented comparison (ingredient, [L2956–2965](../paper/main.tex#L2956)): The exact squared-distance identity preserves coefficient one on eta times the chord norm.
- [`ext:mcdiarmid`](#ext-mcdiarmid) — Concentrate the support-vector sum (external, [L2887–2893](../paper/main.tex#L2887)): Apply the bounded-differences estimate conditionally on the prefix and selected lag, preserving the dimension-free square-root scale.
- [`panel:tangent`](#panel-tangent) — Anchor for common suffix (ingredient, [L2859–2864](../paper/main.tex#L2859)): Obtain pre-sample finite anchor, mean affine minorant and measurable bounded sample slope.
- [`orbit:est`](#orbit-est) — Forecast anchors (ingredient, [L2863–2866](../paper/main.tex#L2863)): Control residual motion and slope at the population forecast.
- [`step:hyp`](#step-hyp) — Convex-combination comparison (premise, [L2951–2964](../paper/main.tex#L2951)): Sum pathwise comparisons against every old point on a suffix; then weight by potentially post hoc coefficients.
- [`sign:theorem`](#sign-theorem) — Simultaneous candidate lags (ingredient, [L2928–2943](../paper/main.tex#L2928)): Apply the suffix sign theorem to the centered fresh score vector before terminal direction or acceptance is known.
- [`ext:azuma`](#ext-azuma) — Risk on common suffix (external, [L2901–2909](../paper/main.tex#L2901)): Concentrate stopped predictable differences before conditioning on later candidate success.
- [`panel:masked-slope`](#panel-masked-slope) — Terminal-paired centered errors (ingredient, [L2951–2957](../paper/main.tex#L2951)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`panel:stopped-slope`](#panel-stopped-slope) — Terminal-paired centered errors (ingredient, [L2951–2957](../paper/main.tex#L2951)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`panel:centered-vector-tail`](#panel-centered-vector-tail) — Terminal-paired centered errors (ingredient, [L2951–2957](../paper/main.tex#L2951)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`panel:sampled-suffix`](#panel-sampled-suffix) — All directions before accepting any candidate (ingredient, [L2933–2943](../paper/main.tex#L2933)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`sign:theorem`](#sign-theorem) — All directions before accepting any candidate (ingredient, [L2933–2943](../paper/main.tex#L2933)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`panel:local-fixed`](#panel-local-fixed) — Exact constituent (ingredient, [L2857–2968](../paper/main.tex#L2857)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="panel-local-fixed"></a>
### `panel:local-fixed` · proof-ingredient

Local-panel estimate for prescribed fixed lengths, with one universal choice of constants and common sign theorem.

Statement: [L2823–2855](../paper/main.tex#L2823). Argument or source context: [L2857–2968](../paper/main.tex#L2857).

[`LastIterate.Panel.panel_local_fixed`](../LastIterate/Panel/Local.lean). Local-panel estimate for prescribed fixed lengths, with one universal choice of constants and common sign theorem.

[Proof note](notes/proof-route-details.txt). The full stopped and selected-length version is assembled from this fixed-prescription result.

Proof inputs:

- [`panel:fixed-contract`](#panel-fixed-contract) — Exact constituent (premise, [L2857–2968](../paper/main.tex#L2857)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="panel-actual-draw"></a>
### `panel:actual-draw` · construction

Only the row actually sampled after a history-known prescription is given; the comparison list uses the ordinary learner history and is not allowed to depend on auxiliary lags.

Statement: [L2825–2831](../paper/main.tex#L2825). Argument or source context: [L2825–2834](../paper/main.tex#L2825).

[`LastIterate.Panel.local_on_conditional_draw`](../LastIterate/Panel/LocalConditionalDraw.lean). On a predictable prescription cell the conditional uniform law suffices, even if the actual row has a different distribution elsewhere. The exception is transferred back to the original probability space.

[Proof note](notes/panel-local.txt). For the active predictable cell, the law of the realized lag vector conditional on the entire ordinary learner history is the prescribed product; the fixed-window conclusions are transferred to that actual vector, not a newly conditioned independent copy.

<a id="panel-conditional-motion"></a>
### `panel:conditional-motion` · proof-ingredient

The displayed conditional moment of the sum of motion and the initial residual implies the conditional Markov exception at e times its natural scale.

Statement: [L2865–2867](../paper/main.tex#L2865). Argument or source context: [L2863–2872](../paper/main.tex#L2863).

[`LastIterate.Panel.panel_motion_exception`](../LastIterate/Panel/LocalWindows.lean). The raw moment is integrable by an actual trajectory cap. Conditional Markov is applied to windowMotion plus only the initial residual. No auxiliary row is added here.

[Proof note](notes/panel-local-ingredients.txt). Conditional Markov is applied at order u to the measurable inclusive motion-plus-residual random variable, with threshold exp(1) C0 eta sqrt(j u) and one exp(-u) exceptional probability on the original start field.

<a id="panel-tangent-floor"></a>
### `panel:tangent-floor` · proof-ingredient

Given the tangent lower plane at the terminal population forecast and the motion cutoff, it has a common lower floor over all the window iterates.

Statement: [L2868–2872](../paper/main.tex#L2868). Argument or source context: [L2860–2872](../paper/main.tex#L2860).

[`LastIterate.Panel.selected_tangent_floor`](../LastIterate/Panel/LocalCertified.lean). Constructs a single finite anchor family, a measurable selector and the actual supporting sample slopes. The deterministic consequence of motion is a common floor below the plane below every risk for all window iterates.

[Proof note](notes/panel-local-ingredients.txt). The finite Borel anchor and sample supports are constructed at the full j-fold population forecast. Under the movement bound, the simultaneous affine floor on the window loses (12K^2+3) eta u; it is not the true loss at a random terminally selected anchor.

Proof inputs:

- [`orbit:est`](#orbit-est) — Slope times distance (ingredient, [L2863–2864](../paper/main.tex#L2863)): The forecast is at most three residuals from the start and its slope is bounded by three residuals divided by the window parameter.
- [`panel:tangent`](#panel-tangent) — Affine lower plane (ingredient, [L2860–2864](../paper/main.tex#L2860)): Use the actual relative-slope lower-plane estimate at the forecast, with three eta additive error.

<a id="panel-lag-noise"></a>
### `panel:lag-noise` · proof-ingredient

At a fixed lag, control both the terminal displacement and the absolute centered sample slope error paired with the terminal iterate.

Statement: [L2875–2880](../paper/main.tex#L2875). Argument or source context: [L2875–2894](../paper/main.tex#L2875).

[`LastIterate.Panel.fixed_slope_absolute`](../LastIterate/Panel/LocalCertified.lean). Derives the genuine motion exception by conditional Markov and controls absolute terminal-paired error and displacement on a terminal-history set of conditional mass at most 6 exp(-u), per deterministic lag.

[Proof note](notes/panel-local-ingredients.txt). Choose the full starting mask and take K=e times the given motion constant. Both signs and the true terminal point are included. One paid exception per sampled lag is formalized separately.

Proof inputs:

- [`panel:conditional-motion`](#panel-conditional-motion) — Removing the predictable cutoffs (ingredient, [L2882–2885](../paper/main.tex#L2882)): Use the same-window cutoff to control the terminal displacement and make the stopped scalar sum agree with the original sum.
- [`panel:orthogonal`](#panel-orthogonal) — Center of the norm concentration (ingredient, [L2887–2891](../paper/main.tex#L2887)): The expected norm is bounded in terms of the square root of the number of fresh observations.
- [`ext:mcdiarmid`](#ext-mcdiarmid) — Terminal query is not predictable (external, [L2888–2892](../paper/main.tex#L2888)): Concentrate the norm first and then take its inner product with the random displacement.
- [`ext:azuma`](#ext-azuma) — Predictable part (external, [L2881–2885](../paper/main.tex#L2881)): Apply the scalar stopped-sum bound on both signs of the sample slope.
- [`panel:masked-slope`](#panel-masked-slope) — Exact constituent (ingredient, [L2883–2894](../paper/main.tex#L2883)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`panel:stopped-slope`](#panel-stopped-slope) — Exact constituent (ingredient, [L2883–2886](../paper/main.tex#L2883)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`panel:centered-vector-tail`](#panel-centered-vector-tail) — Exact constituent (ingredient, [L2886–2892](../paper/main.tex#L2886)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="panel-masked-slope"></a>
### `panel:masked-slope` · proof-ingredient

Both signs of the actual terminal-paired centered slope error and the displacement, outside a conditioned exceptional event on the selected cell.

Statement: [L2876–2882](../paper/main.tex#L2876). Argument or source context: [L2883–2894](../paper/main.tex#L2883).

[`LastIterate.Panel.masked_slope_absolute`](../LastIterate/Panel/LocalSlope.lean). Both signs of the actual terminal-paired centered slope error and the displacement, outside a conditioned exceptional event on the selected cell.

[Proof note](notes/proof-route-details.txt). The motion exception is supplied as a proved conditional probability bound; this is the common local estimate used after fixing the lags.

<a id="panel-stopped-slope"></a>
### `panel:stopped-slope` · proof-ingredient

Stopped predictable slope sum relative to the start of a lag, conditional Azuma bound before the window.

Statement: [L2883–2886](../paper/main.tex#L2883). Argument or source context: [L2883–2886](../paper/main.tex#L2883).

[`LastIterate.Panel.stopped_slope_tail`](../LastIterate/Panel/LocalMartingales.lean). Stopped predictable slope sum relative to the start of a lag, conditional Azuma bound before the window.

[Proof note](notes/proof-route-details.txt). The martingale increments contain no terminal point; the terminal chord is paired only afterwards.

<a id="panel-centered-vector-tail"></a>
### `panel:centered-vector-tail` · proof-ingredient

Conditional norm tail for the centered independent slope vectors, uniform over the past-measurable query.

Statement: [L2886–2892](../paper/main.tex#L2886). Argument or source context: [L2886–2892](../paper/main.tex#L2886).

[`LastIterate.Panel.condExp_vector_sum_tail`](../LastIterate/Panel/LocalExposure.lean). Conditional norm tail for the centered independent slope vectors, uniform over the past-measurable query.

[Proof note](notes/proof-route-details.txt). Bounded differences and the squared-norm estimate give the required O(sqrt(j u)) bound.

<a id="panel-orthogonal"></a>
### `panel:orthogonal` · proof-ingredient

Independence and zero mean give the exact second moment of the vector sum and an expected norm at most twice the square root of the number of samples.

Statement: [L2887–2891](../paper/main.tex#L2887). Argument or source context: [L2887–2891](../paper/main.tex#L2887).

[`LastIterate.Panel.Exposure.expected_norm`](../LastIterate/Panel/VectorTail.lean), [`LastIterate.Panel.Exposure.centered_second`](../LastIterate/Panel/VectorTail.lean). Exact second moment in a complete real inner product space, independent of dimension; the uncentered norm mean is at most 2 sqrt(j) at the zero starting vector.

[Proof note](notes/panel-local-ingredients.txt). For a product block of j fresh observations, integration of the cross term is zero; with a deterministic offset v the exact second moment is its squared norm plus j times the one-sample second moment. In particular the centered sum has expected norm at most 2 sqrt(j).

<a id="ext-mcdiarmid"></a>
### `ext:mcdiarmid` · external-input

The needed bounded-differences estimate for the norm of a sum under the independent product law, with maximum coordinate oscillation four.

Statement: [L2889–2892](../paper/main.tex#L2889). Argument or source context: [L2887–2892](../paper/main.tex#L2887).

[`LastIterate.Panel.Exposure.vector_sum_tail`](../LastIterate/Panel/VectorTail.lean). Direct proof of the product-measure specialization in the paper: test against 16 sqrt(ju), positive j, u at least 2, norm bounds 2 and true zero Bochner expectation; bad-event probability at most exp(-u).

[Proof note](notes/applications-secondary-review.txt). For the independent j-fold law with centered components of norm at most two, the norm-of-sum changes by at most four after one replacement. The proved 16 sqrt(j u) threshold has failure at most exp(-u) for u at least two.

Proof inputs:

- [`panel:orthogonal`](#panel-orthogonal) — Center the concentration bound at the true expected norm (ingredient, [L2887–2892](../paper/main.tex#L2887)): Compute the second moment exactly and use its square root to bound the center before choosing the tail threshold.

<a id="panel-fix-lags"></a>
### `panel:fix-lags` · construction

Select the exceptional event at the actual independent lag and charge one original conditional failure budget per draw, not one per possible lag value.

Statement: [L2893–2894](../paper/main.tex#L2893). Argument or source context: [L2875–2894](../paper/main.tex#L2875).

[`LastIterate.Panel.choose_lag_exceptions`](../LastIterate/Panel/LocalSelection.lean), [`LastIterate.Panel.uniform_lags_ae`](../LastIterate/Panel/LocalSelection.lean). Arbitrary finite permissible values and failures measurable at full ordinary history. Independence yields no loss for the number of possible values; the product uniform row supplies almost-sure membership.

[Proof note](notes/panel-local-ingredients.txt). Specialize the finite admissible sets to the half-intervals. The source's jointly independent row is more than is needed for selecting one fixed-lag failure per coordinate.

<a id="panel-window-mean"></a>
### `panel:window-mean` · proof-ingredient

Compare the actual suffix population-risk mean to the proximal forecast by replacing sample differences in the summed one-step comparisons.

Statement: [L2909–2912](../paper/main.tex#L2909). Argument or source context: [L2897–2912](../paper/main.tex#L2897).

[`LastIterate.Panel.fixed_comparison_window`](../LastIterate/Panel/LocalComparison.lean), [`LastIterate.Panel.masked_comparison_window`](../LastIterate/Panel/LocalComparison.lean). Two true exceptions of total conditional mass at most 2 exp(-u). Both predictable distances are stopped; only centered sample differences are bounded. Uses actual population risk and the actual iterated proximal forecast.

[Proof note](notes/panel-local-ingredients.txt). Take j equal to twice the prescribed base length, take the mask univ, then divide the proved finite-sum comparison by the positive j. The fixed comparison uses only the genuine conditional moment from the statement.

Proof inputs:

- [`panel:conditional-motion`](#panel-conditional-motion) — Removing both distance cutoffs (ingredient, [L2897–2907](../paper/main.tex#L2897)): Compare to the actual forecast and cap only differences of losses, not their absolute offsets.
- [`step:hyp`](#step-hyp) — Sum over the fixed suffix (premise, [L2901–2909](../paper/main.tex#L2901)): Use the original all-comparator inequality and discard the nonpositive terminal squared distance.

<a id="panel-thin-lags"></a>
### `panel:thin-lags` · proof-ingredient

A pathwise floor and suffix mean imply that strictly fewer than gamma times r sampled candidates violate the risk threshold except on a single conditional thinning event.

Statement: [L2916–2925](../paper/main.tex#L2916). Argument or source context: [L2913–2925](../paper/main.tex#L2913).

[`LastIterate.Panel.sampled_low_risk`](../LastIterate/Panel/LocalDensity.lean), [`LastIterate.Panel.reverse_suffix_sum`](../LastIterate/Panel/LocalDensity.lean). For the actual independent row of uniform Ico lags, half-suffix average and floor imply a strict violation count outside a conditional exp(-3 gamma r/4) event. No acceptance conditioning.

[Proof note](notes/panel-local-ingredients.txt). Use risks of W at the original terminal-minus-lag dates, conditional on the ordinary start field. Strictly fewer than gamma times r samples exceed the threshold; this proof only assumes the floor and mean on the paths on which that implication is asserted.

<a id="panel-sampled-suffix"></a>
### `panel:sampled-suffix` · proof-ingredient

Application of the proved simultaneous sign property to the observed suffix after conditioning on earlier points and independent lag draws.

Statement: [L2928–2943](../paper/main.tex#L2928). Argument or source context: [L2928–2943](../paper/main.tex#L2928).

[`LastIterate.Panel.sampled_suffix_signs`](../LastIterate/Panel/LocalSuffix.lean). Application of the proved simultaneous sign property to the observed suffix after conditioning on earlier points and independent lag draws.

[Proof note](notes/proof-route-details.txt). The local panel takes the fixed sign constants as a proved input to this actual finite-suffix lemma.

<a id="panel-suffix-score"></a>
### `panel:suffix-score` · proof-ingredient

A past-measurable centered bounded vector family on a fresh finite suffix has one all-direction sign event after adjoining the independent lag row.

Statement: [L2933–2937](../paper/main.tex#L2933). Argument or source context: [L2928–2943](../paper/main.tex#L2928).

[`LastIterate.Panel.sampled_suffix_signs_complete`](../LastIterate/Panel/LocalCertified.lean). Constructs shared universal sign constants and simultaneously proves their complete sign conclusions and their current application on the observed finite suffix after adjoining the row. No supplied sign estimate or infinite sample extension.

[Proof note](notes/panel-local.txt). The selector is known by n-J; the independent geometric lag vector and later actual samples give the one-sided sign estimate simultaneously over directions, with the same c,C,gamma,Q. The success count is not conditioned on which lags are subsequently retained.

Proof inputs:

- [`sign:theorem`](#sign-theorem) — Every coefficient on the same sample (ingredient, [L2932–2936](../paper/main.tex#L2932)): Apply the reversed finite-supply form to the conditional product law after the ordinary prefix and row are fixed.
- [`panel:sampled-suffix`](#panel-sampled-suffix) — Exact constituent (ingredient, [L2928–2943](../paper/main.tex#L2928)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="panel-fresh-chord"></a>
### `panel:fresh-chord` · proof-ingredient

The centered score in the terminal and simplex direction is bounded above by the true barycentric chord norm whenever the weighted risk is below the affine plane.

Statement: [L2938–2947](../paper/main.tex#L2938). Argument or source context: [L2928–2947](../paper/main.tex#L2928).

[`LastIterate.Panel.panelScore_cap_chord`](../LastIterate/Panel/LocalScores.lean), [`LastIterate.Panel.panelScore_identity`](../LastIterate/Panel/LocalScores.lean), [`LastIterate.Panel.panelScore_centered`](../LastIterate/Panel/LocalScores.lean). Exact h-zero identity and cap using differences against the anchor, i.e. the quotient by common loss offsets. The centered risk gap, not a raw absolute sample loss, is bounded.

[Proof note](notes/panel-local-ingredients.txt). For simplex weights the bounded difference coordinates reconstruct exactly the manuscript's terminal direction score. Relative sample support and finite Jensen give the same one-sided cap without bounding absolute loss values.

<a id="panel-weighted-suffix"></a>
### `panel:weighted-suffix` · proof-ingredient

A sign-successful lag with a common affine floor and controlled paired slope error obeys the oriented chord comparison by weighted one-step telescoping.

Statement: [L2951–2964](../paper/main.tex#L2951). Argument or source context: [L2951–2965](../paper/main.tex#L2951).

[`LastIterate.Panel.successful_lag_chord`](../LastIterate/Panel/LocalPath.lean), [`LastIterate.Panel.weighted_chord_identity`](../LastIterate/Panel/LocalPath.lean). At an actual sign-successful lag, the oriented chord inequality retains its exact additive coefficient and explicit distance and one-step corrections. No independence of terminal weights.

[Proof note](notes/panel-local.txt). Expanding the difference of the squared distances yields plus the squared displacement and minus twice the terminal chord inner product; the finite weighted comparison therefore applies to every convex combination after the path is seen.

Proof inputs:

- [`step:hyp`](#step-hyp) — Average the individual comparisons (premise, [L2959–2964](../paper/main.tex#L2959)): The same all-comparator event allows the weights to be selected after observing the suffix.

<a id="ext-minimax"></a>
### `ext:minimax` · external-input

Sion bilinear compact convex minimax; verify compactness including finitely generated cones.

Statement: [L2974–2977](../paper/main.tex#L2974). Argument or source context: [L2974–2977](../paper/main.tex#L2974).

[`LastIterate.Panel.choose_common_chord`](../LastIterate/Panel/ConeGeometry.lean). The bilinear specialization of Sion for nonempty compact convex sets. A different candidate in each direction gives a single candidate in every direction. The geometric adapter from finite positive hulls is separate.

[Proof note](notes/applications-secondary-review.txt). Sion is used only for a continuous bilinear pairing on the two actual nonempty compact convex sets, changing ∀v∃w to ∃w∀v at the same threshold. It is not an assertion of compactness for an unbounded cone.

<a id="panel-minimax"></a>
### `panel:minimax` · boxed

Choosing a direction from a convex hull

Statement: [L2979–2986](../paper/main.tex#L2979). Argument or source context: [L2987–2999](../paper/main.tex#L2987).

[`LastIterate.Panel.panel_minimax`](../LastIterate/Panel/Minimax.lean). Every nonnegative tolerance is allowed; in particular the positive eta of the paper. One chord in conv S gives the bound for the actual projection onto the positive hull of U. Empty U is included.

[Proof note](notes/panel-cones.txt). Instantiate E by Euclidean d-space and the tolerance by the paper's positive eta (the proof includes zero). The two sets, convex hull, test quantifiers and projected norm are literal. If read as a fresh unrestricted real rather than the standing positive eta the standalone implication is false for negative eta; the counterexample is formally checked.

Proof inputs:

- [`ext:minimax`](#ext-minimax) — All directions at once (external, [L2992–2997](../paper/main.tex#L2992)): Exchange the maximum over the truncated cone and the minimum over the compact convex hull.
- [`cone:projection`](#cone-projection) — Terminal projection (ingredient, [L2994–2998](../paper/main.tex#L2994)): Identify the remaining maximum with the norm of the cone projection.
- [`cone:closed`](#cone-closed) — Compact set of testing directions (ingredient, [L2992–2994](../paper/main.tex#L2992)): The unit slice of the actual positive hull is closed and bounded; no closure is appended to the statement.
- [`cone:rescale`](#cone-rescale) — Directions in the cone (ingredient, [L2988–2993](../paper/main.tex#L2988)): Normalize nonzero conical sums and handle zero without division.

<a id="cone-rescale"></a>
### `cone:rescale` · proof-ingredient

A nonzero element of the positive hull is a positive multiple of a member of the convex hull.

Statement: [L2988–2992](../paper/main.tex#L2988). Argument or source context: [L2988–2992](../paper/main.tex#L2988).

[`LastIterate.Panel.scale_to_convex_hull`](../LastIterate/Panel/Minimax.lean). Normalizes a nonzero conic combination by its positive total mass and obtains an actual point of conv U.

[Proof note](notes/panel-cones.txt). A nonzero point of the positive hull has nonnegative coefficients with positive sum, so a positive rescaling is a member of the convex hull. The zero case is never divided by that sum.

<a id="cone-closed"></a>
### `cone:closed` · proof-ingredient

In finite-dimensional Euclidean space the actual positive hull of finitely many vectors is closed.

Statement: [L2993–2994](../paper/main.tex#L2993). Argument or source context: [L2988–2995](../paper/main.tex#L2988).

[`LastIterate.Panel.positive_hull_closed`](../LastIterate/Panel/FiniteCone.lean). Constructs finite half-space constraints by eliminating one nonnegative ray coefficient and proves closedness for the actual generated cone.

[Proof note](notes/panel-cones.txt). The positive hull of a finite family in finite dimension is closed, including linearly dependent generators; this is not inferred from a general claim that linear images of closed cones are closed.

<a id="cone-projection"></a>
### `cone:projection` · proof-ingredient

Support of the cone intersected with the unit ball equals norm of its cone projection.

Statement: [L2996–2997](../paper/main.tex#L2996). Argument or source context: [L2996–2997](../paper/main.tex#L2996).

[`LastIterate.Panel.cone_projection_maximum`](../LastIterate/Panel/ConeGeometry.lean). Greatest value of the inner product on C intersect the unit ball equals the actual norm of the metric projection, including projection zero and its maximizing witness.

[Proof note](notes/panel-cones.txt). Over the actual cone intersected with the closed unit ball the inner product has greatest value equal to the norm of the orthogonal projection; when that projection vanishes the zero candidate attains it.

<a id="panel-budget"></a>
### `panel:budget` · boxed

Counting directions with small cone projection

Statement: [L3006–3011](../paper/main.tex#L3006). Argument or source context: [L3012–3038](../paper/main.tex#L3012).

[`LastIterate.Panel.panel_budget_finite`](../LastIterate/Panel/ConeBudget.lean). Actual Fin m list in Euclidean space on d coordinates. At each i the tested cone is the positive hull of only the strict predecessors. The exact numerical hypothesis and m<=4d are preserved, without an extra basis parameter.

[Proof note](notes/panel-cones.txt). The interface takes m unit vectors in the original d-dimensional Euclidean space, with no chosen basis as an input. Uses only the strict predecessors for each test with 1/(4 sqrt d), and proves m<=4d by exactly the signed-coordinate potential.

Proof inputs:

- [`cone:projection`](#cone-projection) — Cone potential (ingredient, [L3023–3033](../paper/main.tex#L3023)): Bound the overlap with each projected coordinate and charge the enlargement.
- [`cone:ray-charge`](#cone-ray-charge) — Coordinate sum (ingredient, [L3031–3038](../paper/main.tex#L3031)): Apply Parseval and Cauchy-Schwarz, then telescope the full 2d-dimensional potential.

<a id="cone-ray-charge"></a>
### `cone:ray-charge` · proof-ingredient

A signed basis pair gains at least a_j² minus twice the projection tolerance times a_j when the new ray is added.

Statement: [L3021–3035](../paper/main.tex#L3021). Argument or source context: [L3021–3035](../paper/main.tex#L3021).

[`LastIterate.Panel.signed_point_gain`](../LastIterate/Panel/ConePotential.lean), [`LastIterate.Panel.pairDistance_gain`](../LastIterate/Panel/ConePotential.lean). Tests the enlarged cone at p+a*u and uses monotonicity of the opposite distance. Both signs are part of the actual potential.

[Proof note](notes/panel-cones.txt). For C contained in D and a newly admitted unit ray u, a signed basis test s with nonnegative inner product a gains at least a^2-2ba in squared distance. The paired opposite-sign term cannot lose distance gain.

Proof inputs:

- [`cone:projection`](#cone-projection) — Charge from the favorable sign (ingredient, [L3023–3033](../paper/main.tex#L3023)): The old projection lies in its cone unit ball, bounding its inner product with the new unit ray.

<a id="panel-packing"></a>
### `panel:packing` · alternative

Volume packing gives at most 3^d directions under the weaker half-projection condition, without the sharp dimension-dependent cone potential.

Statement: [L3040–3051](../paper/main.tex#L3040). Argument or source context: [L3041–3051](../paper/main.tex#L3041).

[`LastIterate.Panel.panel_packing`](../LastIterate/Panel/Packing.lean). The complete geometric clause m at most 3 to the dimension under projection at most one half. See panel:packing-rate for its distinct probabilistic application.

[Proof note](notes/packing-alternative.txt). For every ordered finite sequence of unit vectors satisfying the stated half-projection cap on the earlier cone, pairwise separation gives m<=3^d by comparing balls of radii one half and three halves. No 4d argument is used.

Proof inputs:

- [`cone:projection`](#cone-projection) — Alternative count (ingredient, [L3041–3051](../paper/main.tex#L3041)): Pairwise separation permits disjoint balls and the 3^d volume bound.

<a id="panel-packing-rate"></a>
### `panel:packing-rate` · alternative

With p=3^d instead of d in the crossing calibration, test 6p levels, rule out their success by the weaker geometric bound, recover the stated confidence and integrated fixed-dimensional rates.

Statement: [L3053–3061](../paper/main.tex#L3053). Argument or source context: [L3053–3061](../paper/main.tex#L3053).

[`LastIterate.PackingAlternative.fixed_dimension_rates`](../LastIterate/Cross/PackingRate.lean). The full all-confidence and expectation conclusion on the original run, calibrated at p=3^d with 6p genuine comparisons. Its proof uses the half-projection ball packing and does not invoke the sharp cone budget or boxed crossing rate.

[Proof note](notes/packing-alternative.txt). Keep the same d-dimensional learner, put p=3^d only in the control parameters, and test exactly 6p levels. With one universal constant, all confidences and the integrated mean satisfy the crossing bounds with p in place of d, giving the stated fixed-d orders.

Proof inputs:

- [`panel:packing`](#panel-packing) — Exclude 6p successes (ingredient, [L3053–3061](../paper/main.tex#L3053)): All 6p unit terminal chords would have older-cone projection at most one half; packing caps their number by p.
- [`cross:numerical-config`](#cross-numerical-config) — Choose larger dimension-dependent parameters (ingredient, [L3053–3061](../paper/main.tex#L3053)): The numerical configuration at p=3^d keeps the actual ambient d unchanged, with sufficient row count and angular room.
- [`cross:stage-partition`](#cross-stage-partition) — Use the same actual probabilistic comparison (ingredient, [L3053–3061](../paper/main.tex#L3053)): The disjoint selected-date cells charge each of 6p panels once after extension by fresh comparison banks.
- [`cross:cut-tail`](#cross-cut-tail) — Reuse the cutoff estimate (ingredient, [L3053–3061](../paper/main.tex#L3053)): A high terminal value outside the cutoff exception forces all 6p first hits before the cutoff, including the short-horizon case.
- [`cross:bad-start`](#cross-bad-start) — Remove failed starting conditions (ingredient, [L3053–3061](../paper/main.tex#L3053)): The outer/steep estimates apply in ambient dimension d since d is at most p.
- [`cross:integrate`](#cross-integrate) — Integrate the resulting confidence tail (ingredient, [L3058–3061](../paper/main.tex#L3058)): The same exponential-tail integration uses p rather than d, proving the claimed order for each fixed dimension.

<a id="cross-commit"></a>
### `cross:commit` · boxed

Choosing a point using the current forecast

Statement: [L3066–3087](../paper/main.tex#L3066). Argument or source context: [L3088–3105](../paper/main.tex#L3088).

[`LastIterate.Panel.Commit.cross_commit_predictable`](../LastIterate/Panel/CommitLists.lean). Expand Certifies: one predictable representative for two actual possibly variable-length lists, with the original bound 16 B squared over h pointwise for every terminal point on the event.

[Proof note](notes/commitment.txt). Instantiate the past sigma-field by the information at n-J, entering the actual forecast and both earlier lists. The same representative works for every terminal x and thresholds wherever the slope, motion and risk inequalities hold; same infimum and exact 16 B squared over h. No fixed list-length, future measurability or bounded raw sample-loss premise.

Proof inputs:

- [`ext:selection`](#ext-selection) — Predictable representative (external, [L3090–3094](../paper/main.tex#L3090)): Minimize over simplex of weights measurably before the terminal point is known.
- [`commit:forecast`](#commit-forecast) — Single forecast representative (construction, [L3090–3094](../paper/main.tex#L3090)): The same choice works for all possible subsequent centers and events.
- [`commit:separation`](#commit-separation) — Risk margin bounds angular movement (ingredient, [L3095–3103](../paper/main.tex#L3095)): The minimum relative support gives the denominator lower bound at every comparison point.
- [`commit:angular`](#commit-angular) — Perturb twice (ingredient, [L3100–3103](../paper/main.tex#L3100)): Compare to the minimizer at the forecast and back to each terminal competitor.
- [`cross:commit-contract`](#cross-commit-contract) — Exact constituent (premise, [L3088–3105](../paper/main.tex#L3088)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="cross-commit-contract"></a>
### `cross:commit-contract` · premise

The measurable list-choice certificate: the selected point and all the required commitment geometry.

Statement: [L3066–3087](../paper/main.tex#L3066). Argument or source context: [L3088–3105](../paper/main.tex#L3088).

[`LastIterate.Panel.Commit.Certifies`](../LastIterate/Panel/CommitLists.lean). The measurable list-choice certificate: the selected point and all the required commitment geometry.

[Proof note](notes/proof-route-details.txt). A property of the chosen map, proved by cross_commit_predictable and consumed by both geometric assemblies.

<a id="commit-forecast"></a>
### `commit:forecast` · construction

Minimize the forecast score using past-measurable simplex weights, with the first candidate as fallback.

Statement: [L3090–3094](../paper/main.tex#L3090). Argument or source context: [L3090–3094](../paper/main.tex#L3090).

[`LastIterate.Panel.Commit.weights_choice`](../LastIterate/Panel/CommitChoice.lean), [`LastIterate.Panel.Commit.continuous_score`](../LastIterate/Panel/CommitChoice.lean), [`LastIterate.Panel.Commit.score_is_maximum`](../LastIterate/Panel/CommitChoice.lean). A Borel selector of forecast minimizing weights, first-candidate fallback, and an attained score on separated compact lists.

[Proof note](notes/commitment.txt). A Borel selector on the nonempty simplex optimizes at the forecast, not the terminal center. The bad branch chooses the designated first vertex if either hull contains the forecast or the older list is empty.

Proof inputs:

- [`ext:selection`](#ext-selection) — Measurable minimizer of changing score (external, [L3090–3094](../paper/main.tex#L3090)): The compact-fiber closed-hit selector is used on the argmin graph over good histories.

<a id="commit-separation"></a>
### `commit:separation` · proof-ingredient

The risk gap and the constrained minimum-slope support force positive distances and at most four B squared over h variation in each normalized chord.

Statement: [L3095–3102](../paper/main.tex#L3095). Argument or source context: [L3095–3102](../paper/main.tex#L3095).

[`LastIterate.Panel.Commit.separated_chord`](../LastIterate/Panel/Commitment.lean). Literal distance lower bound, positive denominators at both centers and the bound 4 B squared over h; invoked after propagating the gap to convex combinations.

[Proof note](notes/commitment.txt). Apply the per-point separation at s=sqrt J after convexity extends the low-risk bound to both hulls. It gives eta h sqrt(J)/(2B), the two nonzero denominators and a direction change at most 4B squared/h.

<a id="commit-angular"></a>
### `commit:angular` · proof-ingredient

Taking positive part and supremum preserves the uniform angular perturbation of two chord directions.

Statement: [L3100–3103](../paper/main.tex#L3100). Argument or source context: [L3100–3103](../paper/main.tex#L3100).

[`LastIterate.Panel.Commit.score_move`](../LastIterate/Panel/CommitAngle.lean), [`LastIterate.Panel.Commit.angle_move`](../LastIterate/Panel/CommitAngle.lean). The score moves by at most twice the uniform bound on the movement of the chord directions.

[Proof note](notes/commitment.txt). For each pair of directions positive part changes by at most 2e, and taking a maximum preserves the same cost. Apply once each way with e=4B squared/h and compare at both centers for total cost 16B squared/h.

<a id="cross-pac"></a>
### `cross:pac` · boxed

Tail of the last-iterate excess risk

Statement: [L3119–3126](../paper/main.tex#L3119). Argument or source context: [L3128–3245](../paper/main.tex#L3128).

[`LastIterate.cross_pac`](../LastIterate/Cross/PAC.lean). Expand NormalizedRiskRate. One universal positive C before all learner data and confidence levels, actual terminal normalized excess, the full A squared plus d squared plus d sqrt(d) log(ed/delta) tail, and quadratic-in-d mean with the same C.

[Proof note](notes/cross-pac.txt). Expand NormalizedRiskRate in ChoiceToRisk. For each normalized learner the final risk uses the population integral and its true feasible infimum, divided by eta; actual all-confidence tail and expected excess have one common universal C. The proof constructs the product experiment and all deterministic parameters rather than assuming a comparison success bound.

Proof inputs:

- [`cross:numerical-config`](#cross-numerical-config) — Remove the numerical configuration premise (ingredient, [L3229–3237](../paper/main.tex#L3229)): The chosen L lies under the advertised confidence threshold and pays every remaining comparison cost.
- [`cross:configured-rate`](#cross-configured-rate) — Substitute universal constants (ingredient, [L3229–3243](../paper/main.tex#L3229)): Use the finite configuration chosen independently of the sample path.
- [`cross:dates`](#cross-dates) — Choose rounded dates (construction, [L3181–3182](../paper/main.tex#L3181)): Only start when there is enough time for the specified candidate lag intervals.
- [`cross:bank`](#cross-bank) — Independent lag rows (construction, [L3181–3181](../paper/main.tex#L3181)): The auxiliary draws can be constructed independently of the learner and prior choices.
- [`cross:active`](#cross-active) — All levels tested (ingredient, [L3223–3227](../paper/main.tex#L3223)): A first skipped crossing on the good path contradicts the preceding variation bound.
- [`cross:fail-sum`](#cross-fail-sum) — Failure aggregation (assembly, [L3223–3228](../paper/main.tex#L3223)): Conditional error on actual start cells may be summed at cost m epsilon.
- [`cross:cut-tail`](#cross-cut-tail) — Final block (ingredient, [L3230–3236](../paper/main.tex#L3230)): Control the terminal k-step failure separately.
- [`cross:integrate`](#cross-integrate) — Expectation clause (ingredient, [L3238–3243](../paper/main.tex#L3238)): Integrate the confidence statement; this implication does not supply the confidence bound.
- [`orbit:cut`](#orbit-cut) — Terminal overshoot (ingredient, [L3229–3236](../paper/main.tex#L3229)): Apply terminal residual moment bound and Markov at confidence-dependent order.
- [`orbit:cut`](#orbit-cut) — Final segment (ingredient, [L3230–3236](../paper/main.tex#L3230)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`cross:bad-visits`](#cross-bad-visits) — Exceptional start budget (ingredient, [L3221–3228](../paper/main.tex#L3221)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`cross:bad-start`](#cross-bad-start) — Exceptional start budget (ingredient, [L3221–3228](../paper/main.tex#L3221)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`cross:stage-success`](#cross-stage-success) — Comparison exception budget (ingredient, [L3221–3228](../paper/main.tex#L3221)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`cross:numerical-config`](#cross-numerical-config) — Comparison exception budget (ingredient, [L3221–3228](../paper/main.tex#L3221)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`cross:successful-path`](#cross-successful-path) — Geometric contradiction (ingredient, [L3221–3228](../paper/main.tex#L3221)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="cross-numerical-config"></a>
### `cross:numerical-config` · proof-ingredient

One universal multiplier selects a genuine numerical configuration for every dimension, horizon and confidence, at the required level bound.

Statement: [L3133–3164](../paper/main.tex#L3133). Argument or source context: [L3128–3395](../paper/main.tex#L3128).

[`LastIterate.Cross.numerical_config`](../LastIterate/Cross/Numerical.lean). The actual numerical calibration, retaining the separate delta/4 and per-comparison budgets and the exact local angular coefficient.

[Proof note](notes/explicit-compound.txt). The same numerical configuration and actual protocol prove the exact joint comparison properties. The separate probability and local angular budgets are kept explicitly.

Proof inputs:

- [`cross:numerical-prob`](#cross-numerical-prob) — Simultaneous failure budgets (ingredient, [L3223–3231](../paper/main.tex#L3223)): The chosen row count and order make the total exceptional probability at most delta.
- [`cross:numerical-dates`](#cross-numerical-dates) — All logarithmic costs (ingredient, [L3230–3236](../paper/main.tex#L3230)): Calibrate the actual last block and opening-to-closing variation uniformly.
- [`cross:room`](#cross-room) — Universal level gap (ingredient, [L3159–3164](../paper/main.tex#L3159)): Use one multiplier to make angle, separation and variation inequalities simultaneously true.

<a id="cross-numerical-dates"></a>
### `cross:numerical-dates` · proof-ingredient

Logarithmic horizon costs of the actual span, cutoff and maximal variation are controlled for all admissible dates.

Statement: [L3133–3164](../paper/main.tex#L3133). Argument or source context: [L3128–3395](../paper/main.tex#L3128).

[`LastIterate.Cross.travel_bounds`](../LastIterate/Cross/NumericalTravel.lean). Logarithmic horizon costs of the actual span, cutoff and maximal variation are controlled for all admissible dates.

[Proof note](notes/cross-clause-review.txt). The deterministic logarithmic travel bound holds for every integer R obeying the ceiling upper bound and every eligible calendar date; apply to the actual ceiling R and min cut.

<a id="cross-numerical-prob"></a>
### `cross:numerical-prob` · proof-ingredient

The chosen order and actual rounded row count jointly pay the entire original error budget at every confidence.

Statement: [L3133–3164](../paper/main.tex#L3133). Argument or source context: [L3128–3395](../paper/main.tex#L3128).

[`LastIterate.Cross.confidenceLog_budget`](../LastIterate/Cross/SplitBudget.lean), [`LastIterate.Cross.numerical_split`](../LastIterate/Cross/SplitBudget.lean). The separate manuscript budgets as well as their aggregate: at its true logarithmic confidence the bad-start term is at most delta/4 and the full per-level budget at most delta/(10m), m=6d.

[`LastIterate.Cross.numerical_prob`](../LastIterate/Cross/NumericalProbability.lean), [`LastIterate.Cross.confidence_log_facts`](../LastIterate/Cross/NumericalProbability.lean). The chosen order and actual rounded row count jointly pay the entire original error budget at every confidence.

[Proof note](notes/explicit-compound.txt). The same numerical configuration and actual protocol prove the exact joint comparison properties. The separate probability and local angular budgets are kept explicitly.

<a id="cross-protocol"></a>
### `cross:protocol` · construction

Open at stopping time, choose random lags independently, commit representative before subsequent comparisons.

Statement: [L3166–3179](../paper/main.tex#L3166). Argument or source context: [L3166–3395](../paper/main.tex#L3166).

[`LastIterate.Cross.protocol_control`](../LastIterate/Cross/ProtocolControl.lean). Construct the full active comparison protocol with universal constants and selectors; all active comparisons obey the simultaneous estimates outside one small event. This does not assert cross:pac.

[`LastIterate.Cross.stage_partition`](../LastIterate/Cross/StagePartition.lean). With the fixed actual selector and panel property, paste every active comparison cell into the common protocol success event.

[Proof note](notes/explicit-compound.txt). The same numerical configuration and actual protocol prove the exact joint comparison properties. The separate probability and local angular budgets are kept explicitly.

Proof inputs:

- [`cross:stage-partition`](#cross-stage-partition) — Analysis of the protocol (ingredient, [L3170–3179](../paper/main.tex#L3170)): The resulting measurable exceptional set covers all genuine active cells.
- [`cross:commit`](#cross-commit) — Fix earlier list (ingredient, [L3171–3176](../paper/main.tex#L3171)): Choose a representative at n-J, before looking at subsequent samples.
- [`cross:first-exists`](#cross-first-exists) — Exact constituent (ingredient, [L3167–3167](../paper/main.tex#L3167)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`cross:first-spec`](#cross-first-spec) — Exact constituent (ingredient, [L3167–3167](../paper/main.tex#L3167)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="cross-first-exists"></a>
### `cross:first-exists` · proof-ingredient

Existence of a prescribed forecast crossing within the finite cutoff is equivalent to a non-sentinel first crossing.

Statement: [L3167–3167](../paper/main.tex#L3167). Argument or source context: [L3167–3167](../paper/main.tex#L3167).

[`LastIterate.Cross.crossing_exists`](../LastIterate/Cross/FirstCrossing.lean). Existence of a prescribed forecast crossing within the finite cutoff is equivalent to a non-sentinel first crossing.

[Proof note](notes/proof-route-details.txt). Apply to each level on the actual finite trajectory; no future choice is made.

<a id="cross-first-spec"></a>
### `cross:first-spec` · proof-ingredient

The first forecast-crossing index is the first feasible hitting date when one exists.

Statement: [L3167–3167](../paper/main.tex#L3167). Argument or source context: [L3167–3167](../paper/main.tex#L3167).

[`LastIterate.Cross.firstCross_spec`](../LastIterate/Cross/FirstCrossing.lean). The first forecast-crossing index is the first feasible hitting date when one exists.

[Proof note](notes/proof-route-details.txt). The chosen date and ordering are the actual level-crossing construction, not arbitrary dates.

<a id="cross-bank"></a>
### `cross:bank` · proof-ingredient

Fresh finite uniform rows independent of older rows jointly with the entire finite learner.

Statement: [L3173–3175](../paper/main.tex#L3173). Argument or source context: [L3166–3182](../paper/main.tex#L3166).

[`LastIterate.Cross.pastRun`](../LastIterate/Cross/PriorRun.lean), [`LastIterate.Cross.currentRow_indep_experiment`](../LastIterate/Cross/PriorRun.lean). Older rows and the raw learner seed give an honest finite run and are jointly independent of the current row with all observations.

[Proof note](notes/cross-clause-review.txt). The enlarged stage seed reveals preceding stages only. The particular current row is independent jointly of this seed and all actual learner observations before selecting any outcome.

Proof inputs:

- [`cross:bank-seed`](#cross-bank-seed) — Fresh finite uniform rows independent of older rows jointly with the entire finite learner. (ingredient, [L3181–3181](../paper/main.tex#L3181)): The separately pinned component implements this part of the stated historical construction.
- [`cross:bank-product`](#cross-bank-product) — Fresh finite uniform rows independent of older rows jointly with the entire finite learner. (ingredient, [L3181–3181](../paper/main.tex#L3181)): The separately pinned component implements this part of the stated historical construction.
- [`cross:bank-law`](#cross-bank-law) — Fresh finite uniform rows independent of older rows jointly with the entire finite learner. (ingredient, [L3181–3181](../paper/main.tex#L3181)): The separately pinned component implements this part of the stated historical construction.

<a id="cross-bank-law"></a>
### `cross:bank-law` · proof-ingredient

A finite product of uniform rows indexed by stage and every positive possible base lag; current row is fresh even against all learner data and earlier rows.

Statement: [L3173–3175](../paper/main.tex#L3173). Argument or source context: [L3166–3182](../paper/main.tex#L3166).

[`LastIterate.Cross.rowLaw_probability`](../LastIterate/Cross/LagBank.lean), [`LastIterate.Cross.bankLaw_probability`](../LastIterate/Cross/LagBank.lean), [`LastIterate.Cross.bankRow_law`](../LastIterate/Cross/LagBank.lean), [`LastIterate.Cross.bankRow_fresh`](../LastIterate/Cross/LagBank.lean). A finite product of uniform rows indexed by stage and every positive possible base lag; current row is fresh even against all learner data and earlier rows.

[Proof note](notes/cross-clause-review.txt). Apply the arbitrary-row-law product result with one geometric uniform product on real integer lags for each (level,t); current row is independent even of full base-space information and the earlier bank jointly.

<a id="cross-bank-product"></a>
### `cross:bank-product` · proof-ingredient

Construct the same learner and observations on an actual independent product space.

Statement: [L3173–3175](../paper/main.tex#L3173). Argument or source context: [L3166–3182](../paper/main.tex#L3166).

[`LastIterate.FiniteSampleRun.pullback`](../LastIterate/Cross/ProductRun.lean), [`LastIterate.FiniteSampleRun.product_bank`](../LastIterate/Cross/ProductRun.lean). Construct the same learner and observations on an actual independent product space.

[Proof note](notes/cross-clause-review.txt). A measure-preserving pullback preserves the full finite run. Apply to the first product projection, then include the bank field; no assumption on regular conditional laws.

<a id="cross-bank-seed"></a>
### `cross:bank-seed` · proof-ingredient

A jointly independent auxiliary sigma-field enlarges the seed while preserving every original run clause.

Statement: [L3173–3175](../paper/main.tex#L3173). Argument or source context: [L3166–3182](../paper/main.tex#L3166).

[`LastIterate.FiniteSampleRun.with_independent_bank`](../LastIterate/Cross/BankHistory.lean). A jointly independent auxiliary sigma-field enlarges the seed while preserving every original run clause.

[Proof note](notes/cross-clause-review.txt). Any bank field jointly independent of seed and finite observations can enlarge the seed. Pairwise independence of the observations from the bank alone is not used.

<a id="cross-bank-support"></a>
### `cross:bank-support` · proof-ingredient

All rows simultaneously lie in their geometric bins almost surely, and old rows are readable in every later stage history.

Statement: [L3173–3175](../paper/main.tex#L3173). Argument or source context: [L3166–3182](../paper/main.tex#L3166).

[`LastIterate.Cross.bank_support`](../LastIterate/Cross/StageBank.lean), [`LastIterate.Cross.pastRun_reads`](../LastIterate/Cross/StageBank.lean). All rows simultaneously lie in their geometric bins almost surely, and old rows are readable in every later stage history.

[Proof note](notes/cross-clause-review.txt). A single probability-one event includes every row, base and bin in the integer half-open range; prior-stage rows are measurable at every date under the enlarged seed.

<a id="cross-cell-dates"></a>
### `cross:cell-dates` · proof-ingredient

True rounded dates put every panel test between the admissible start and its closing date, with a positive valid bank index.

Statement: [L3173–3182](../paper/main.tex#L3173). Argument or source context: [L3131–3182](../paper/main.tex#L3131).

[`LastIterate.Cross.stage_dates`](../LastIterate/Cross/StageDates.lean). True rounded dates put every panel test between the admissible start and its closing date, with a positive valid bank index.

[Proof note](notes/cross-clause-review.txt). At each actual date with k<n the base t is positive, every 2tQ^b is at most J, 2J at most n-s, and opening, anchor, close occur in order with the stated logarithmic span.

Proof inputs:

- [`cross:dates`](#cross-dates) — Actual rounded dates (ingredient, [L3181–3182](../paper/main.tex#L3181)): All local ranges follow from the cutoff and floor inequalities.

<a id="cross-dates"></a>
### `cross:dates` · proof-ingredient

Rounded lag calendar leaves space for all the comparison intervals if k<n.

Statement: [L3173–3182](../paper/main.tex#L3173). Argument or source context: [L3131–3182](../paper/main.tex#L3131).

[`LastIterate.Cross.six_lookBeta`](../LastIterate/Cross/Dates.lean), [`LastIterate.Cross.cutoff_bounds`](../LastIterate/Cross/Dates.lean), [`LastIterate.Cross.date_room`](../LastIterate/Cross/Dates.lean), [`LastIterate.Cross.damped_slope`](../LastIterate/Cross/Dates.lean). Take integer a=6, preserving original floors, ceiling and geometric ratio; bound the true attenuated slope.

[Proof note](notes/cross-clause-review.txt). Fix the permitted a=6 with a beta>1, keep the genuine floor/floor/ceiling and k=min(n,...); positivity and damped slope are proved only where a window is required.

<a id="cross-successful-path"></a>
### `cross:successful-path` · proof-ingredient

An actually high terminal outcome with eligible first crossings can satisfy the simultaneous successful protocol assertions only on an impossible path; activation and nonoverlap are proved.

Statement: [L3222–3225](../paper/main.tex#L3222). Argument or source context: [L3166–3395](../paper/main.tex#L3166).

[`LastIterate.Cross.successful_path`](../LastIterate/Cross/SuccessfulPath.lean). An actually high terminal outcome with eligible first crossings can satisfy the simultaneous successful protocol assertions only on an impossible path; activation and nonoverlap are proved.

[Proof note](notes/cross-clause-review.txt). Under all actual first hits, height spacing, valid bank samples and successful active outcomes, an overlap cannot occur. The contradiction applies pathwise even though the successful outcomes use the terminal point.

Proof inputs:

- [`cross:successful-geometry`](#cross-successful-geometry) — Realized lists at the original crossings (ingredient, [L3381–3394](../paper/main.tex#L3381)): No external assumption on directions or representative optimality.
- [`cross:locked-prefix`](#cross-locked-prefix) — The same past choices (ingredient, [L3342–3351](../paper/main.tex#L3342)): The list used locally is the global sequence on each active cell.
- [`cross:active`](#cross-active) — No loss on skipped starts (ingredient, [L3369–3374](../paper/main.tex#L3369)): Induction on the level shows every first crossing activates once its eligible predecessors vary little.
- [`cross:commit-contract`](#cross-commit-contract) — Exact constituent (premise, [L3166–3395](../paper/main.tex#L3166)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="cross-configured-tail"></a>
### `cross:configured-tail` · proof-ingredient

Transfer the finite lag extension back to the original law, bounding the actual terminal learner risk by the full three-source probability budget once deterministic numerical conditions hold. Includes k=n.

Statement: [L3225–3237](../paper/main.tex#L3225). Argument or source context: [L3128–3395](../paper/main.tex#L3128).

[`LastIterate.Cross.configured_tail`](../LastIterate/Cross/ConfiguredTail.lean). Transfer the finite lag extension back to the original law, bounding the actual terminal learner risk by the full three-source probability budget once deterministic numerical conditions hold. Includes k=n.

[Proof note](notes/cross-clause-review.txt). Given the proved uniform panel and deterministic scalar configuration, integrate true first-stage exceptions under the auxiliary law and project back. Positive part of the last increment also handles k=n without an active panel.

Proof inputs:

- [`cross:cut-tail`](#cross-cut-tail) — Remove final block (ingredient, [L3230–3236](../paper/main.tex#L3230)): On the complement of the true cut exception a high terminal value forces all hits.
- [`cross:bad-start`](#cross-bad-start) — Remove the ineligible starts (ingredient, [L3263–3272](../paper/main.tex#L3263)): One early crossing bound plus one steep bound for each level.
- [`cross:stage-partition`](#cross-stage-partition) — Sum comparison failures (ingredient, [L3223–3228](../paper/main.tex#L3223)): Use the proved single product-space exceptional event.
- [`cross:successful-path`](#cross-successful-path) — Apply the successful path contradiction (ingredient, [L3222–3228](../paper/main.tex#L3222)): A high terminal value is contained almost surely in the three source error sets.
- [`cross:commit`](#cross-commit) — Discharge the proved configured property (ingredient, [L3221–3228](../paper/main.tex#L3221)): The recipient proves a conditional implication with the precise certified property as an input; it cannot depend on a particular choice of producer. The named assembly proves the property, supplies it to the recipient and really uses both declarations.

<a id="cross-fail-sum"></a>
### `cross:fail-sum` · proof-ingredient

Sum conditional exceptions only on active first-crossing cells, with no time-count factor.

Statement: [L3225–3228](../paper/main.tex#L3225). Argument or source context: [L3166–3374](../paper/main.tex#L3166).

[`LastIterate.Cross.probReal_masked_condExp`](../LastIterate/Cross/FailureSum.lean), [`LastIterate.Cross.sum_crossing_failures`](../LastIterate/Cross/FailureSum.lean), [`LastIterate.Cross.sum_level_failures`](../LastIterate/Cross/FailureSum.lean). The weighted bound on each predictable start mask sums to epsilon per level and m epsilon total. The actual local failures must still be supplied by the full assembly.

[Proof note](notes/cross-clause-review.txt). Prove one masked integration inequality at arbitrary past fields. For each level, first-crossing date cells are disjoint; sum the resulting conditional exceptions over levels without a horizon factor.

<a id="cross-stage-partition"></a>
### `cross:stage-partition` · proof-ingredient

Disjoint first-crossing cells charge epsilon once per level on the product experiment even though each stage uses its own filtration.

Statement: [L3225–3228](../paper/main.tex#L3225). Argument or source context: [L3166–3374](../paper/main.tex#L3166).

[`LastIterate.Cross.partition_conditional`](../LastIterate/Cross/StagePartition.lean), [`LastIterate.Cross.stage_partition`](../LastIterate/Cross/StagePartition.lean). Disjoint first-crossing cells charge epsilon once per level on the product experiment even though each stage uses its own filtration.

[Proof note](notes/cross-clause-review.txt). Each level may have its own enlarged filtration. At that level distinct date cells imply distinct values of one crossing time, so their total probability is at most one; the full budget is m epsilon.

Proof inputs:

- [`cross:stage-success`](#cross-stage-success) — Disjoint conditional charges (ingredient, [L3223–3228](../paper/main.tex#L3223)): Apply the simultaneous bounds for the actual accepted start at each level.
- [`cross:fail-sum`](#cross-fail-sum) — No horizon cost (ingredient, [L3223–3228](../paper/main.tex#L3223)): Use the disjoint-date integral inequality once per stage.

<a id="cross-configured-rate"></a>
### `cross:configured-rate` · proof-ingredient

Explicitly consume every deterministic configuration field, including the scalar sum of the exponential budgets. The full unconditional theorem still needs the independent universal calibration theorem.

Statement: [L3229–3243](../paper/main.tex#L3229). Argument or source context: [L3128–3395](../paper/main.tex#L3128).

[`LastIterate.Cross.risk_with_config`](../LastIterate/Cross/ChoiceToRisk.lean), [`LastIterate.Cross.uniform_risk_of_config`](../LastIterate/Cross/ChoiceToRisk.lean). Explicitly consume every deterministic configuration field, including the scalar sum of the exponential budgets. The full unconditional theorem still needs the independent universal calibration theorem.

[Proof note](notes/cross-clause-review.txt). Consume all the proved numerical inequalities, then enlarge the threshold 4L by its upper bound; the inclusion for strict upper tails has the correct direction. The outer PAC theorem supplies calibration and the fixed panel.

Proof inputs:

- [`cross:configured-tail`](#cross-configured-tail) — Substitute the real error budget (ingredient, [L3230–3237](../paper/main.tex#L3230)): All remaining premises are scalar numerical bounds.
- [`cross:actual-mean`](#cross-actual-mean) — Joint rate for the actual learner (ingredient, [L3238–3243](../paper/main.tex#L3238)): Use one enlarged constant in both tail and mean.

<a id="cross-cut-tail"></a>
### `cross:cut-tail` · proof-ingredient

Control the true positive terminal k-step increment and force all first crossings by the deadline.

Statement: [L3230–3236](../paper/main.tex#L3230). Argument or source context: [L3221–3236](../paper/main.tex#L3221).

[`LastIterate.FiniteSampleRun.cut_failure`](../LastIterate/Cross/CutFailure.lean), [`LastIterate.Cross.all_first_crossed_of_small_terminal`](../LastIterate/Cross/CutFailure.lean). Use orbit_cut and Markov including k=n, under an explicit deterministic comparison between L and the logarithmic cutoff cost.

[Proof note](notes/cross-clause-review.txt). The positive part of V_n minus V_(n-k) is tested using every real moment order at least two, including ceil(s0) and the larger order actually used. A high terminal and a small cut increment force all levels to have been crossed by n-k.

Proof inputs:

- [`cross:first`](#cross-first) — All first crossings (ingredient, [L3222–3223](../paper/main.tex#L3222)): A high terminal level and small final increment imply actual hits before the common deadline.
- [`orbit:cut`](#orbit-cut) — Terminal jump risk (ingredient, [L3230–3236](../paper/main.tex#L3230)): The actual finite-window unconditional Lp bound is converted by Markov.

<a id="cross-actual-mean"></a>
### `cross:actual-mean` · proof-ingredient

The actual terminal excess of the given run is integrable; a uniform tail yields both source conclusions with a single enlarged constant.

Statement: [L3238–3243](../paper/main.tex#L3238). Argument or source context: [L3238–3243](../paper/main.tex#L3238).

[`LastIterate.Cross.terminal_excess_integrable`](../LastIterate/Cross/RiskMoment.lean), [`LastIterate.Cross.terminal_joint`](../LastIterate/Cross/RiskMoment.lean). The actual terminal excess of the given run is integrable; a uniform tail yields both source conclusions with a single enlarged constant.

[Proof note](notes/cross-clause-review.txt). Terminal excess divided by eta is integrable on the true bounded learner. Tail integration uses the uniform-in-delta bound, not a single chosen quantile, and enlarges to the same 5C for confidence and mean.

Proof inputs:

- [`cross:integrate`](#cross-integrate) — Layer cake (ingredient, [L3238–3243](../paper/main.tex#L3238)): Integrate the all-confidence bound for the now-proved integrable actual variable.

<a id="cross-integrate"></a>
### `cross:integrate` · proof-ingredient

Integrate the stated confidence estimate to obtain its A²+d² expectation corollary.

Statement: [L3238–3243](../paper/main.tex#L3238). Argument or source context: [L3238–3243](../paper/main.tex#L3238).

[`LastIterate.Cross.mean_le_of_linear_exponential_tail`](../LastIterate/Cross/TailMean.lean), [`LastIterate.Cross.mean_of_cross_confidence`](../LastIterate/Cross/TailMean.lean). A proved analytic implication for integrable X: the full confidence statement with C gives expectation with 5C. It does not prove that missing confidence estimate.

[Proof note](notes/cross-clause-review.txt). Layer cake allows any integrable signed X and positive affine tail slope. Substituting the actual normalized terminal excess and delta=exp(-v) absorbs d sqrt(d) log(ed) in the d squared term.

<a id="aux-tail-start"></a>
### `aux:tail-start` · boxed

Exceptional starting time indices

Statement: [L3250–3256](../paper/main.tex#L3250). Argument or source context: [L3258–3273](../paper/main.tex#L3258).

[`LastIterate.Manuscript.aux_tail_start`](../LastIterate/Manuscript/ExplicitTailStart.lean). The actual calibrated family of levels and cutoff, stronger all-visit event, paper's early/late union and first-crossing event with their common bound at most delta/4.

[Proof note](notes/explicit-compound.txt). The actual calibrated family of levels and cutoff, stronger all-visit event, paper's early/late union and first-crossing event with their common bound at most delta/4.

Proof inputs:

- [`cross:bad-start`](#cross-bad-start) — Early and steep rejections (assembly, [L3261–3272](../paper/main.tex#L3261)): Exclude these actual stopping dates by a finite union over prescribed levels.
- [`orbit:outer`](#orbit-outer) — Early start failures (ingredient, [L3261–3269](../paper/main.tex#L3261)): Bound probability of any crossing before the deterministic cutoff.
- [`orbit:steep`](#orbit-steep) — Bad midpoint slopes (ingredient, [L3263–3270](../paper/main.tex#L3263)): Exclude late crossing with excessive sigma at the prescribed levels.
- [`cross:bad-start`](#cross-bad-start) — Bad starting cells (ingredient, [L3258–3273](../paper/main.tex#L3258)): The actual first-crossing and excessive-slope event.
- [`cross:numerical-prob`](#cross-numerical-prob) — Numeric exception budget (ingredient, [L3258–3273](../paper/main.tex#L3258)): The exponential terms total at most delta/4.
- [`cross:first-exists`](#cross-first-exists) — First-crossing procedure (ingredient, [L3258–3272](../paper/main.tex#L3258)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`cross:first-spec`](#cross-first-spec) — First-crossing procedure (ingredient, [L3258–3272](../paper/main.tex#L3258)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`cross:bad-visits`](#cross-bad-visits) — Exact constituent (ingredient, [L3263–3272](../paper/main.tex#L3263)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="cross-bad-visits"></a>
### `cross:bad-visits` · proof-ingredient

Joint early-event and full late-visit probability bound, over every specified level interval, not just first crossings.

Statement: [L3250–3256](../paper/main.tex#L3250). Argument or source context: [L3263–3272](../paper/main.tex#L3263).

[`LastIterate.FiniteSampleRun.bad_level_visits`](../LastIterate/Manuscript/TailStart.lean). Joint early-event and full late-visit probability bound, over every specified level interval, not just first crossings.

[Proof note](notes/proof-route-details.txt). The first-crossing theorem takes the measurable event subset of this proved union and uses its actual bound.

<a id="cross-first"></a>
### `cross:first` · proof-ingredient

Actual bounded first crossing, upper overshoot and stopping-time history.

Statement: [L3259–3262](../paper/main.tex#L3259). Argument or source context: [L3259–3272](../paper/main.tex#L3259).

[`LastIterate.Cross.firstCross_le`](../LastIterate/Cross/FirstCrossing.lean), [`LastIterate.Cross.firstCross_stopping`](../LastIterate/Cross/FirstCrossing.lean), [`LastIterate.Cross.firstCross_visit`](../LastIterate/Cross/FirstCrossing.lean), [`LastIterate.Cross.firstCross_after_interval`](../LastIterate/Cross/FirstCrossing.lean). The extra date c+1 denotes no crossing and is never counted as a hit. Overshoot and closure are on the true forecast path.

[Proof note](notes/cross-clause-review.txt). For any real adapted path use no-hit sentinel c+1. A genuine upcrossing from strictly below with jumps at most two has overshoot at most two, and the next higher level cannot be hit through a low-variation close.

<a id="cross-first-adaptation"></a>
### `cross:first-adaptation` · proof-ingredient

Direct stopping-time specialization to the normalized learner.

Statement: [L3259–3262](../paper/main.tex#L3259). Argument or source context: [L3259–3272](../paper/main.tex#L3259).

[`LastIterate.FiniteSampleRun.first_forecast_crossing_stopping`](../LastIterate/Cross/BadStarts.lean). Direct stopping-time specialization to the normalized learner.

[Proof note](notes/cross-clause-review.txt). Apply firstCross_stopping to the genuinely adapted population forecast up to the actual cut; no stopping of any terminal success test.

Proof inputs:

- [`cross:first`](#cross-first) — Forecast adaptation (ingredient, [L3259–3262](../paper/main.tex#L3259)): Apply the general stopping property to the bounded population forecast.

<a id="cross-bad-start"></a>
### `cross:bad-start` · proof-ingredient

One early failure plus a union over steep failures at the actually prescribed levels.

Statement: [L3263–3272](../paper/main.tex#L3263). Argument or source context: [L3258–3272](../paper/main.tex#L3258).

[`LastIterate.FiniteSampleRun.bad_first_crossings`](../LastIterate/Cross/BadStarts.lean). True first-crossing rejection probability at most exp(-L/10^12)+4m exp(-z²/10^13); not yet a total terminal probability.

[Proof note](notes/cross-clause-review.txt). The outer event is charged once and the late slope event once per width-two band, on the actual stopped forecast. The source's sigma>z violation is contained in the proven steep upper tail including equality.

Proof inputs:

- [`cross:first`](#cross-first) — Actual intervals (ingredient, [L3269–3272](../paper/main.tex#L3269)): First crossings have overshoot at most two.
- [`orbit:steep`](#orbit-steep) — Exclude late steep dates (ingredient, [L3263–3268](../paper/main.tex#L3263)): Apply the true short-lag estimate at each of the specified levels.
- [`orbit:outer`](#orbit-outer) — One early event (ingredient, [L3263–3268](../paper/main.tex#L3263)): Charge reaching 2L early once over all prescribed levels.

<a id="aux-tail-comparison"></a>
### `aux:tail-comparison` · boxed

A successful comparison at a level crossing

Statement: [L3275–3301](../paper/main.tex#L3275). Argument or source context: [L3303–3374](../paper/main.tex#L3303).

[`LastIterate.Manuscript.aux_tail_comparison`](../LastIterate/Manuscript/ExplicitTailComparison.lean). The universal panel constants and every actual calibrated configuration give the explicit joint TailComparisonAt and PaperStageConclusions on a single conditional good event.

[Proof note](notes/explicit-compound.txt). The universal panel constants and every actual calibrated configuration give the explicit joint TailComparisonAt and PaperStageConclusions on a single conditional good event.

Proof inputs:

- [`cross:record-censor`](#cross-record-censor) — Censor unavailable records (construction, [L3342–3351](../paper/main.tex#L3342)): The same global earlier list must be known at the commitment date even on failed paths; the censor provides this separate measurability ingredient for the full protocol.
- [`cross:room`](#cross-room) — Choose constants before sampling (ingredient, [L3326–3336](../paper/main.tex#L3326)): Simultaneous scale room pays both angular precision and permitted forecast variation.
- [`cross:window-tail`](#cross-window-tail) — Condition before the window (ingredient, [L3307–3324](../paper/main.tex#L3307)): Moment tails control admissible starts without conditioning on subsequent acceptance.
- [`cross:filtered`](#cross-filtered) — Store the retained list (construction, [L3337–3351](../paper/main.tex#L3337)): Discard failing candidate observations using the known population risk.
- [`cross:predictable`](#cross-predictable) — Choose earlier representatives (construction, [L3342–3351](../paper/main.tex#L3342)): Read only available historical inputs, including off success events.
- [`cross:old-risk`](#cross-old-risk) — Earlier risk cap (ingredient, [L3353–3359](../paper/main.tex#L3353)): Actual convex hull risk remains below the current commitment forecast.
- [`cross:stage-success`](#cross-stage-success) — Actual one-comparison event (ingredient, [L3303–3374](../paper/main.tex#L3303)): Conditionally control its geometric and panel properties.
- [`cross:protocol`](#cross-protocol) — Actual comparison protocol (ingredient, [L3303–3374](../paper/main.tex#L3303)): The earlier points and current independent bank belong to the correct histories.
- [`orbit:variation-slope-fixed`](#orbit-variation-slope-fixed) — Large variations (ingredient, [L3310–3315](../paper/main.tex#L3310)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:midcut-fixed`](#orbit-midcut-fixed) — Motion input (ingredient, [L3305–3311](../paper/main.tex#L3305)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`panel:local-fixed`](#panel-local-fixed) — Common candidate comparisons (ingredient, [L3353–3373](../paper/main.tex#L3353)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:midcut-fixed`](#orbit-midcut-fixed) — Selected terminal suffix (ingredient, [L3306–3312](../paper/main.tex#L3306)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`cross:numerical-config`](#cross-numerical-config) — Exact constituent (ingredient, [L3303–3374](../paper/main.tex#L3303)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`cross:stage-explicit`](#cross-stage-explicit) — Joint geometric conclusions (ingredient, [L3338–3373](../paper/main.tex#L3338)): Derive every displayed local assertion from the very same conditional stage outcome.

<a id="cross-stage-explicit"></a>
### `cross:stage-explicit` · proof-ingredient

On the same stage outcome, the actual retained set is nonempty, prior hull representatives belong to their hulls, the risk and chord bounds hold, and no other first crossing occurs during the interval.

Statement: [L3275–3301](../paper/main.tex#L3275). Argument or source context: [L3303–3373](../paper/main.tex#L3303).

[`LastIterate.Manuscript.stage_conclusions_of_outcome`](../LastIterate/Manuscript/ExplicitTailComparison.lean). On the same stage outcome, the actual retained set is nonempty, prior hull representatives belong to their hulls, the risk and chord bounds hold, and no other first crossing occurs during the interval.

[Proof note](notes/explicit-compound.txt). On the same stage outcome, the actual retained set is nonempty, prior hull representatives belong to their hulls, the risk and chord bounds hold, and no other first crossing occurs during the interval.

Proof inputs:

- [`cross:old-risk`](#cross-old-risk) — Older hull risk (ingredient, [L3340–3347](../paper/main.tex#L3340)): Use the actual hull risk and level separation on that successful stage.
- [`cross:filtered`](#cross-filtered) — Unpadded retained candidates (ingredient, [L3328–3340](../paper/main.tex#L3328)): The stored row agrees with the genuine retained candidate set on the success event.
- [`cross:predictable`](#cross-predictable) — Actual earlier points (ingredient, [L3328–3340](../paper/main.tex#L3328)): The certified measurable prefix representative is in the appropriate prior hull.

<a id="cross-panel-motion"></a>
### `cross:panel-motion` · proof-ingredient

Exact panelMotion normalized by eta sqrt(ju), with constant 4380000 before the e-Markov multiplier. No unconditional small-motion hypothesis.

Statement: [L3307–3324](../paper/main.tex#L3307). Argument or source context: [L3305–3324](../paper/main.tex#L3305).

[`LastIterate.Cross.panel_motion_failure`](../LastIterate/Cross/PanelMotion.lean). Exact panelMotion normalized by eta sqrt(ju), with constant 4380000 before the e-Markov multiplier. No unconditional small-motion hypothesis.

[Proof note](notes/cross-clause-review.txt). Use each 1<=j<=J and only a predictable opening mask with slope bounded there. The norm-and-residual motion bound pays exp(-u) at e times 4380000 eta sqrt(ju).

Proof inputs:

- [`cross:window-tail`](#cross-window-tail) — Panel motion (ingredient, [L3308–3313](../paper/main.tex#L3308)): The normalized dissipative maximum bounds the sum of starting residual and motion.

<a id="cross-window-tail"></a>
### `cross:window-tail` · proof-ingredient

Admissible-start conditional exceptions for actual forecast variation and motion at each admissible lag.

Statement: [L3307–3324](../paper/main.tex#L3307). Argument or source context: [L3305–3324](../paper/main.tex#L3305).

[`LastIterate.Cross.masked_moment_tail`](../LastIterate/Cross/WindowFailures.lean), [`LastIterate.Cross.variation_failure`](../LastIterate/Cross/WindowFailures.lean), [`LastIterate.Cross.motion_failure`](../LastIterate/Cross/WindowFailures.lean). The conditional probability of the actual predictable slope mask intersected with a large motion/variation is at most exp(-u).

[Proof note](notes/cross-clause-review.txt). Apply conditional Markov to nonnegative powers on predictable masks for true variation and scaled terminal dissipation. No small slope or conditional bound is asserted off the opening cell.

Proof inputs:

- [`cross:dates`](#cross-dates) — Damping (ingredient, [L3308–3322](../paper/main.tex#L3308)): The actual lag and floor estimates attenuate the midpoint-slope term.
- [`orbit:midcut-fixed`](#orbit-midcut-fixed) — Motion tail (ingredient, [L3308–3313](../paper/main.tex#L3308)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:variation-slope-fixed`](#orbit-variation-slope-fixed) — Maximal variation (ingredient, [L3314–3320](../paper/main.tex#L3314)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="cross-anchor-geometry"></a>
### `cross:anchor-geometry` · proof-ingredient

An interval variation test covers every intermediate date; one endpoint motion bound gives both distance and relative slope for the next commitment.

Statement: [L3321–3326](../paper/main.tex#L3321). Argument or source context: [L3306–3351](../paper/main.tex#L3306).

[`LastIterate.Cross.stage_variation`](../LastIterate/Cross/AnchorPath.lean), [`LastIterate.Cross.anchor_geometry`](../LastIterate/Cross/AnchorPath.lean). An interval variation test covers every intermediate date; one endpoint motion bound gives both distance and relative slope for the next commitment.

[Proof note](notes/cross-clause-review.txt). The opening-to-close sup controls all required windows. End-span motion at arbitrary scale J>0 implies both actual terminal distance and constrained support slope at the same J-step orbit forecast.

<a id="cross-room"></a>
### `cross:room` · proof-ingredient

A single universal level multiplier gives variance, angular and spacing room independent of the horizon.

Statement: [L3326–3335](../paper/main.tex#L3326). Argument or source context: [L3133–3336](../paper/main.tex#L3133).

[`LastIterate.Cross.level_multiplier`](../LastIterate/Cross/Calibration.lean), [`LastIterate.Cross.comparison_calibration`](../LastIterate/Cross/Calibration.lean). For every preceding numerical constant obtain C0 before A,d and confidence. Explicit z=h/(1000 C sqrt u), u=C s; simultaneous slope, angular, logarithm, and A² bounds.

[Proof note](notes/cross-clause-review.txt). For every universal starting coefficient choose C0 once for all A,d,s; h=L/(6d+1) and z=h/(1000 C sqrt u) satisfy both angular and variation room, as well as cut and steep thresholds.

<a id="cross-actual-records"></a>
### `cross:actual-records` · proof-ingredient

The actual risk-retained old records are observed by their closing date and the actual orbit center already at its anchor.

Statement: [L3337–3351](../paper/main.tex#L3337). Argument or source context: [L3173–3376](../paper/main.tex#L3173).

[`LastIterate.Cross.stageRecord_adapted`](../LastIterate/Cross/StageRecords.lean), [`LastIterate.Cross.stageCenter_adapted`](../LastIterate/Cross/StageRecords.lean), [`LastIterate.Cross.stageRecord_mem`](../LastIterate/Cross/StageRecords.lean). The actual risk-retained old records are observed by their closing date and the actual orbit center already at its anchor.

[Proof note](notes/cross-clause-review.txt). Prior rows are measured at their closing date in the stage filtration that is allowed those older bank values. Centers use the actual proximal forecasts at the anchor; padded records are always feasible.

Proof inputs:

- [`cross:filtered`](#cross-filtered) — Risk-retained records (ingredient, [L3337–3349](../paper/main.tex#L3337)): Actual previous rows are filtered at true W(n-K).
- [`cross:bank-support`](#cross-bank-support) — Older rows observable (ingredient, [L3181–3181](../paper/main.tex#L3181)): Use the ability to read older bank rows to establish measurability at closing.

<a id="cross-filter-padding"></a>
### `cross:filter-padding` · proof-ingredient

Fill failed slots by a passing point or by the fixed singleton when none pass; actual set unaffected.

Statement: [L3337–3351](../paper/main.tex#L3337). Argument or source context: [L3119–3351](../paper/main.tex#L3119).

[`LastIterate.Cross.candidateRow_range`](../LastIterate/Cross/Candidates.lean), [`LastIterate.Cross.candidateRow_empty`](../LastIterate/Cross/Candidates.lean), [`LastIterate.Cross.candidateRow_measurable`](../LastIterate/Cross/Candidates.lean). Fill failed slots by a passing point or by the fixed singleton when none pass; actual set unaffected.

[Proof note](notes/cross-clause-review.txt). Only a passing element may fill empty slots when some candidate passes; otherwise the fixed feasible point fills them. The represented set, not its multiplicities, is what enters the hull.

<a id="cross-filtered"></a>
### `cross:filtered` · proof-ingredient

Keep exactly the points satisfying the population risk cap, known at closing even on failed paths.

Statement: [L3337–3351](../paper/main.tex#L3337). Argument or source context: [L3119–3351](../paper/main.tex#L3119).

[`LastIterate.Cross.filteredRow_measurable`](../LastIterate/Cross/FilteredRow.lean), [`LastIterate.Cross.filteredRow_exact`](../LastIterate/Cross/FilteredRow.lean). Actual filtered W at n-K, clamped from below on out-of-support entries for everywhere measurability; on valid rows the original set is unchanged.

[Proof note](notes/cross-clause-review.txt). On valid sampled lags the exact represented row is the set at true risk at most the opening value plus h/8. On all paths the read rule uses no iterate later than n-t.

Proof inputs:

- [`cross:filter-padding`](#cross-filter-padding) — Keep exactly the points satisfying the population risk cap, known at closing even on failed paths. (ingredient, [L3337–3351](../paper/main.tex#L3337)): The separately pinned component implements this part of the stated historical construction.

<a id="cross-actual-history"></a>
### `cross:actual-history` · proof-ingredient

Actual first-crossing masks imply their slope test and the genuine earlier prefix is both feasible and anchor-measurable.

Statement: [L3342–3351](../paper/main.tex#L3342). Argument or source context: [L3181–3351](../paper/main.tex#L3181).

[`LastIterate.Cross.stageActive_adapted`](../LastIterate/Cross/StageHistory.lean), [`LastIterate.Cross.stageActive_slope`](../LastIterate/Cross/StageHistory.lean), [`LastIterate.Cross.stagePrefix_adapted`](../LastIterate/Cross/StageHistory.lean), [`LastIterate.Cross.stagePrefix_mem`](../LastIterate/Cross/StageHistory.lean). Actual first-crossing masks imply their slope test and the genuine earlier prefix is both feasible and anchor-measurable.

[Proof note](notes/cross-clause-review.txt). Active cells use only ordinary history and enforce sigma_s at most z. In the prior-row extension the actual full prefix is known by the anchor and each entry lies in H, including fallback paths.

Proof inputs:

- [`cross:locked-prefix`](#cross-locked-prefix) — Actual list at anchor (ingredient, [L3342–3349](../paper/main.tex#L3342)): Apply the predictable prefix construction to true records and centers.
- [`cross:actual-records`](#cross-actual-records) — Inputs to the prefix (ingredient, [L3342–3349](../paper/main.tex#L3342)): Old rows and newer centers are known at the allotted dates.

<a id="cross-locked-prefix"></a>
### `cross:locked-prefix` · proof-ingredient

The censored list available at the anchor equals the earlier global choices on every actual active cell.

Statement: [L3342–3351](../paper/main.tex#L3342). Argument or source context: [L3119–3351](../paper/main.tex#L3119).

[`LastIterate.Cross.panelPrefix_adapted`](../LastIterate/Cross/ProtocolLists.lean), [`LastIterate.Cross.panelPrefix_on_cell`](../LastIterate/Cross/ProtocolLists.lean). The censored list available at the anchor equals the earlier global choices on every actual active cell.

[Proof note](notes/cross-clause-review.txt). For arbitrary stopping records and Borel maps, censor each prior row at its own closing date. At the current anchor the masked prefix agrees on each active cell with the global protocol representatives.

Proof inputs:

- [`cross:record-censor`](#cross-record-censor) — Stopped records (ingredient, [L3342–3349](../paper/main.tex#L3342)): Keep exactly the information available to this opening.
- [`cross:predictable`](#cross-predictable) — Same recursive decisions (ingredient, [L3342–3349](../paper/main.tex#L3342)): Past values which coincide give identical recursively committed representatives.

<a id="cross-predictable"></a>
### `cross:predictable` · proof-ingredient

Censor unavailable older records and recursively commit only from lists and center known at the comparison date.

Statement: [L3342–3351](../paper/main.tex#L3342). Argument or source context: [L3119–3351](../paper/main.tex#L3119).

[`LastIterate.Cross.commitment_maps`](../LastIterate/Cross/Representatives.lean), [`LastIterate.Cross.repSeq_agrees`](../LastIterate/Cross/Representatives.lean), [`LastIterate.Cross.repSeq_measurable`](../LastIterate/Cross/Representatives.lean). Select Borel maps before observing samples. Earlier representatives are recursively predictable when the input records are, and agree when the input prefix agrees.

[Proof note](notes/cross-clause-review.txt). Borel commitment maps are fixed before the auxiliary observations; recursive representatives depend only on their input prefix. Identical revealed prefixes give identical representatives without any future restriction.

Proof inputs:

- [`cross:commit`](#cross-commit) — Append the older representative (ingredient, [L3342–3349](../paper/main.tex#L3342)): The Borel selection precedes all future observations.

<a id="cross-record-censor"></a>
### `cross:record-censor` · proof-ingredient

Generic bounded stopping-date record, returning fallback everywhere it is not yet available; does not by itself stitch the stochastic protocol.

Statement: [L3342–3351](../paper/main.tex#L3342). Argument or source context: [L3119–3351](../paper/main.tex#L3119).

[`LastIterate.Cross.readBy_measurable`](../LastIterate/Cross/ReadBy.lean), [`LastIterate.Cross.readBy_eq`](../LastIterate/Cross/ReadBy.lean). Generic bounded stopping-date record, returning fallback everywhere it is not yet available; does not by itself stitch the stochastic protocol.

[Proof note](notes/cross-clause-review.txt). Arbitrary stopped records are read only when valid and revealed no later than the query date. At an eligible true crossing this coincides with the actual stored record.

<a id="cross-actual-panel"></a>
### `cross:actual-panel` · proof-ingredient

Apply the fixed-panel uniform law on the actual masked product learner using the previous prefix, current uniform row and proved motion tail.

Statement: [L3353–3368](../paper/main.tex#L3353). Argument or source context: [L3181–3368](../paper/main.tex#L3181).

[`LastIterate.Cross.actual_stage_run`](../LastIterate/Cross/StagePanel.lean), [`LastIterate.Cross.stage_panel`](../LastIterate/Cross/StagePanel.lean). Apply the fixed-panel uniform law on the actual masked product learner using the previous prefix, current uniform row and proved motion tail.

[Proof note](notes/cross-clause-review.txt). The real learner is pulled back unchanged; the prefix and independently uniform current row instantiate the fixed panel on the start mask. Boundedness applies to the feasible domain, not to raw losses.

Proof inputs:

- [`cross:actual-history`](#cross-actual-history) — Known list (ingredient, [L3353–3360](../paper/main.tex#L3353)): Use the genuine anchor history and active cell before using the new uniform row.
- [`cross:panel-motion`](#cross-panel-motion) — Masked motion (ingredient, [L3307–3322](../paper/main.tex#L3307)): The active-stage conditional motion moments supply the panel hypothesis.

<a id="cross-local-to-chord"></a>
### `cross:local-to-chord` · proof-ingredient

The strict count makes the actual retained list nonempty; barycentric weights at an arbitrary point of the earlier hull yield coefficient one on the terminal chord.

Statement: [L3353–3371](../paper/main.tex#L3353). Argument or source context: [L3337–3373](../paper/main.tex#L3337).

[`LastIterate.Cross.local_exists_candidate`](../LastIterate/Cross/FromLocal.lean), [`LastIterate.Cross.local_hull_chord`](../LastIterate/Cross/FromLocal.lean), [`LastIterate.Cross.real_row_range`](../LastIterate/Cross/FromLocal.lean). The strict count makes the actual retained list nonempty; barycentric weights at an arbitrary point of the earlier hull yield coefficient one on the terminal chord.

[Proof note](notes/cross-clause-review.txt). Strict retained count and gamma at most one give a nonempty set at the real risk threshold. Any earlier hull point supplies barycentric weights and one passing row with the stated signed product and exact coefficient one.

Proof inputs:

- [`cross:filtered`](#cross-filtered) — Identify retained points (ingredient, [L3337–3351](../paper/main.tex#L3337)): Use the exact true risk filter for actual sampled candidates.

<a id="cross-old-risk"></a>
### `cross:old-risk` · proof-ingredient

Extend prior candidate risk caps to the whole previous hull and earlier representatives.

Statement: [L3353–3359](../paper/main.tex#L3353). Argument or source context: [L3353–3359](../paper/main.tex#L3353).

[`LastIterate.Cross.risk_hull`](../LastIterate/Cross/TerminalGeometry.lean), [`LastIterate.Cross.older_hull_risk`](../LastIterate/Cross/TerminalGeometry.lean). The actual convex risk yields F(q)-eta h/2 from the stated spacing and variation data.

[Proof note](notes/cross-clause-review.txt). Convex sublevels extend row risk to the entire earlier hull. The constant h/2 uses one overshoot two, the h/8 filter, variation v and positive eta; no change of the inequality sign.

<a id="cross-stage-success"></a>
### `cross:stage-success` · proof-ingredient

One conditional exception per opening gives interval-wide variation, anchor geometry and the local comparisons simultaneously.

Statement: [L3353–3374](../paper/main.tex#L3353). Argument or source context: [L3181–3374](../paper/main.tex#L3181).

[`LastIterate.Cross.stage_success`](../LastIterate/Cross/StageSuccess.lean). One conditional exception per opening gives interval-wide variation, anchor geometry and the local comparisons simultaneously.

[Proof note](notes/cross-clause-review.txt). The conditional bad set adds panel, variation and J-span motion exceptions before any terminal or acceptance test. A stage outcome on the active complement yields anchor geometry and local rows simultaneously.

Proof inputs:

- [`cross:window-tail`](#cross-window-tail) — Variation exception (ingredient, [L3310–3323](../paper/main.tex#L3310)): Exclude maximal variation on each actual masked interval.
- [`cross:actual-panel`](#cross-actual-panel) — Local comparisons (ingredient, [L3353–3368](../paper/main.tex#L3353)): The path obeys all masked local panel conclusions off its own exception.
- [`cross:anchor-geometry`](#cross-anchor-geometry) — Motion and variation good event (ingredient, [L3345–3351](../paper/main.tex#L3345)): A good interval gives both anchor bounds and all panel tests.

<a id="cross-active"></a>
### `cross:active` · proof-ingredient

Eligible crossing cells use only the past; on successful comparisons none of the m first crossings is skipped.

Statement: [L3369–3374](../paper/main.tex#L3369). Argument or source context: [L3167–3395](../paper/main.tex#L3167).

[`LastIterate.Cross.activeCell_adapted`](../LastIterate/Cross/ActiveCells.lean), [`LastIterate.Cross.all_active_of_variation`](../LastIterate/Cross/ActiveCells.lean). The proof construction stops at the first overlap; an overlap including closing date certifies failure of the previous active variation bound, so this is equivalent on all good paths.

[Proof note](notes/cross-clause-review.txt). Define active cells with stopping-time tests. On a path with true hits and successful variation no overlap can occur; paths after the first already-failed overlap need not simulate further comparisons.

Proof inputs:

- [`cross:first`](#cross-first) — No overlap (ingredient, [L3369–3373](../paper/main.tex#L3369)): Monotone first crossings and their actual overshoot exclude any intervening crossing on the variation event.

<a id="aux-tail-geometry"></a>
### `aux:tail-geometry` · boxed

Geometric obstruction to too many successful comparisons

Statement: [L3376–3378](../paper/main.tex#L3376). Argument or source context: [L3380–3395](../paper/main.tex#L3380).

[`LastIterate.Manuscript.aux_tail_geometry`](../LastIterate/Manuscript/AuxiliaryStatements.lean). The mapped declaration gives the stated conjunction; the proof note describes its hypotheses, constituents and quantifier order.

[Proof note](notes/statistical-and-stopping-bridges.txt). The actual m=6d comparison path with the stated risk, bank, angular and variation conditions cannot have terminal forecast above 4L.

Proof inputs:

- [`cross:committed-rows`](#cross-committed-rows) — Actual commitment contradiction (ingredient, [L3388–3394](../paper/main.tex#L3388)): On a putative successful path all preceding comparisons and the final optimizer supply the six-level contradiction.
- [`cross:last-min`](#cross-last-min) — Last representative (ingredient, [L3388–3391](../paper/main.tex#L3388)): Unlike earlier representatives an exact terminal minimizer can be used.
- [`panel:minimax`](#panel-minimax) — One direction (ingredient, [L3382–3389](../paper/main.tex#L3382)): Find a single representative inside the comparison hull with small cone projection.
- [`panel:budget`](#panel-budget) — Count successes (ingredient, [L3390–3394](../paper/main.tex#L3390)): At most 4d directions can pass; 6d successes would contradict this.
- [`cross:risk-separation`](#cross-risk-separation) — Terminal denominators (ingredient, [L3381–3387](../paper/main.tex#L3381)): Use convexity and the terminal risk gap to get a lower bound at every point of the new hull.
- [`cross:geometry`](#cross-geometry) — Incompatibility on a successful path (ingredient, [L3381–3394](../paper/main.tex#L3381)): Contradict all successful comparison stages on the large-risk event before aggregating their probabilities.
- [`cross:successful-path`](#cross-successful-path) — Successful path obstruction (ingredient, [L3380–3395](../paper/main.tex#L3380)): The cone/commitment geometry rules out a terminal value above 4L.

<a id="cross-geometry"></a>
### `cross:geometry` · proof-ingredient

Once comparisons succeed and the committed representatives are sufficiently near optimal, six levels per dimension are impossible.

Statement: [L3381–3394](../paper/main.tex#L3381). Argument or source context: [L3381–3394](../paper/main.tex#L3381).

[`LastIterate.Panel.Commit.impossible_six_levels`](../LastIterate/Panel/CrossingGeometry.lean), [`LastIterate.Panel.Commit.terminal_representative`](../LastIterate/Panel/CrossingGeometry.lean). From retained-point tests, distance bounds and near-minimality get the uniform budget contradiction. This is the geometric part; constructing the successful stochastic histories is not assumed proven.

[Proof note](notes/cross-clause-review.txt). With a high terminal state, minimax supplies cost 2/L on each nonempty retained hull, and near-minimality adds its signed excess. Projection norms at most 1/(4 sqrt d) contradict 6d successive vectors.

Proof inputs:

- [`cross:chord-score`](#cross-chord-score) — Turn selected points into rays (ingredient, [L3385–3392](../paper/main.tex#L3385)): The captured score equals the norm of the true projection at each prefix, with or without normalizing the earlier generators.
- [`panel:minimax`](#panel-minimax) — Uniform terminal comparator (ingredient, [L3385–3389](../paper/main.tex#L3385)): The source pointwise comparison gives a single representative from the retained hull passing every previous-direction test.
- [`panel:budget`](#panel-budget) — Contradiction from successive rays (ingredient, [L3390–3394](../paper/main.tex#L3390)): The actual 6d normalized chords have all prior-projection norms below the threshold; only 4d can do so.

<a id="cross-risk-separation"></a>
### `cross:risk-separation` · proof-ingredient

Low true risk on retained points and high terminal risk separate the terminal point from their entire convex hull by eta L/2.

Statement: [L3381–3385](../paper/main.tex#L3381). Argument or source context: [L3381–3385](../paper/main.tex#L3381).

[`LastIterate.Panel.Commit.terminal_risk_separation`](../LastIterate/Panel/CrossingGeometry.lean). Extends the retained risk sublevel to its convex hull and obtains eta L/2 from original 1-Lipschitz risk, terminal 4L and the explicit spacing condition.

[Proof note](notes/cross-clause-review.txt). The terminal strict risk exceeds Fstar+4 eta L. Convexity and feasible 1-Lipschitzness give distance at least eta L/2 from every point of the retained hull, not just its vertices.

<a id="cross-successful-geometry"></a>
### `cross:successful-geometry` · proof-ingredient

Use only the local panel conclusions, true row risk and the actual certificates to prove the contradiction; no separate existence of geometric witnesses.

Statement: [L3381–3394](../paper/main.tex#L3381). Argument or source context: [L3337–3394](../paper/main.tex#L3337).

[`LastIterate.Cross.impossible_local_panels`](../LastIterate/Cross/SuccessfulGeometry.lean). Use only the local panel conclusions, true row risk and the actual certificates to prove the contradiction; no separate existence of geometric witnesses.

[Proof note](notes/cross-clause-review.txt). The true filtered row is identified exactly after nonemptiness. Older hull risk, local certificates and six times d successful levels are incompatible with a high terminal state; no assumption selecting near-minimizers is made.

Proof inputs:

- [`cross:local-to-chord`](#cross-local-to-chord) — Local risk and terminal directions (ingredient, [L3353–3371](../paper/main.tex#L3353)): Select a retained point for each barycenter once the old risks are low.
- [`cross:committed-rows`](#cross-committed-rows) — Six-level contradiction (ingredient, [L3385–3394](../paper/main.tex#L3385)): The local inequalities and actual committed representatives give the cone contradiction.

<a id="cross-chord-score"></a>
### `cross:chord-score` · proof-ingredient

The terminal score over convex combinations of points equals the projection norm over the actual positive hull of earlier chord directions.

Statement: [L3385–3392](../paper/main.tex#L3385). Argument or source context: [L3385–3392](../paper/main.tex#L3385).

[`LastIterate.Panel.Commit.score_projection`](../LastIterate/Panel/ChordScore.lean), [`LastIterate.Panel.Commit.normalized_cone`](../LastIterate/Panel/ChordScore.lean). Exact equality of the score to the finite positive hull projection at the normalized terminal chord; removing positive generator lengths does not change the cone, including zero generators.

[Proof note](notes/cross-clause-review.txt). The positive angular score equals the norm of the projection on the positive hull of earlier chords. Normalizing generators leaves the cone unchanged, including zero generators.

Proof inputs:

- [`cone:projection`](#cone-projection) — Angular score and cone norm (ingredient, [L3385–3392](../paper/main.tex#L3385)): The compact cone slice supports the selected normalized chord at its projection norm.

<a id="cross-committed-rows"></a>
### `cross:committed-rows` · proof-ingredient

Earlier true Borel commitments and a true last minimizer imply the terminal cone contradiction from the explicit risk, motion and local chord inequalities.

Statement: [L3388–3394](../paper/main.tex#L3388). Argument or source context: [L3342–3394](../paper/main.tex#L3342).

[`LastIterate.Cross.impossible_committed_rows`](../LastIterate/Cross/GeometryAssembly.lean). Earlier true Borel commitments and a true last minimizer imply the terminal cone contradiction from the explicit risk, motion and local chord inequalities.

[Proof note](notes/cross-clause-review.txt). The certificate of each nonfinal row is tested at the next anchor. Replace only the final representative by a terminal minimizer. With the separated risks and exact chord test, 6d vectors contradict the 4d cone bound.

Proof inputs:

- [`cross:last-min`](#cross-last-min) — Terminal minimizer (ingredient, [L3388–3392](../paper/main.tex#L3388)): Use the true final minimizer, leaving all older representatives unchanged.
- [`cross:old-risk`](#cross-old-risk) — Eligibility of previous commitments (ingredient, [L3353–3359](../paper/main.tex#L3353)): The prior convex hull lies below the forecast at the new anchor.
- [`cross:geometry`](#cross-geometry) — Six levels cannot succeed (ingredient, [L3388–3394](../paper/main.tex#L3388)): Apply the actual cone count after controlling each true commitment.

<a id="cross-last-min"></a>
### `cross:last-min` · proof-ingredient

At the terminal point the final hull admits a true score minimizer.

Statement: [L3388–3391](../paper/main.tex#L3388). Argument or source context: [L3385–3392](../paper/main.tex#L3385).

[`LastIterate.Cross.exists_terminal_minimizer`](../LastIterate/Cross/TerminalGeometry.lean). True attained infimum of the terminal cone score on the actual hull; empty previous list allowed.

[Proof note](notes/cross-clause-review.txt). The compact nonempty final candidate hull has an actual minimizer at x; the separated older hull may be empty. No stopped-history measurability is claimed or needed for this final choice.

<a id="refine-expectation"></a>
### `refine:expectation` · boxed

Refined dimension dependence of the expected last-iterate risk

Statement: [L3413–3417](../paper/main.tex#L3413). Argument or source context: [L3421–3574](../paper/main.tex#L3421).

[`LastIterate.refined_expectation`](../LastIterate/Main.lean). Uniform normalized expected terminal V_n on the actual finite sample process. All constants precede dimension, horizon, stepsize, law and trajectory. K_d is d squared over log(e d).

[Proof note](notes/uniform-last-iterate.txt). The normalized risk V_n is actual terminal excess divided by eta, A=2/(eta sqrt n), and K_d=d^2/log(e d). The original bounded-diameter and data assumptions suffice. No unproved recursion is an input.

Proof inputs:

- [`refine:stochastic-tail`](#refine-stochastic-tail) — Original-measure recursion (ingredient, [L3555–3562](../paper/main.tex#L3555)): The stochastic term in the final integration is the terminal risk tail on the original sample probability space.
- [`refine:first-open-tail`](#refine-first-open-tail) — Probability of a first comparison (ingredient, [L3534–3547](../paper/main.tex#L3534)): Tracking preserves a terminal high-risk event with fixed conditional probability.
- [`refine:weighted-errors`](#refine-weighted-errors) — Scale the per-comparison failure (ingredient, [L3545–3550](../paper/main.tex#L3545)): Each later active event is contained in the admissible first-opening event.
- [`orbit:outer`](#orbit-outer) — Early stopping (ingredient, [L3532–3537](../paper/main.tex#L3532)): Bound first crossings before cutoff.
- [`orbit:steep`](#orbit-steep) — Later stopping (ingredient, [L3532–3537](../paper/main.tex#L3532)): Control large midpoint slopes at the fixed risk levels.
- [`orbit:cut`](#orbit-cut) — Tail integration (ingredient, [L3555–3562](../paper/main.tex#L3555)): Second moment of last increment controls overshoots after final permitted opening.
- [`refine:calibration`](#refine-calibration) — Constants of the expectation recursion (ingredient, [L3429–3454](../paper/main.tex#L3429)): The same data-independent choices must support the whole tail integral.
- [`refine:integrated-tail`](#refine-integrated-tail) — Conclude the normalized mean (ingredient, [L3557–3566](../paper/main.tex#L3557)): Integrating the actual recursion yields the asserted risk scale.
- [`aux:expect-budget`](#aux-expect-budget) — Budget at first opening (ingredient, [L3545–3561](../paper/main.tex#L3545)): Conditional Markov charge to the probability of first opening.
- [`panel:local-fixed`](#panel-local-fixed) — Discharge the proved configured property (ingredient, [L3526–3549](../paper/main.tex#L3526)): The recipient proves a conditional implication with the precise certified property as an input; it cannot depend on a particular choice of producer. The named assembly proves the property, supplies it to the recipient and really uses both declarations.
- [`refine:joint-cell`](#refine-joint-cell) — Use the configured consequence (ingredient, [L3526–3549](../paper/main.tex#L3526)): The recipient proves a conditional implication with the precise certified property as an input; it cannot depend on a particular choice of producer. The named assembly proves the property, supplies it to the recipient and really uses both declarations.
- [`orbit:tracking-fixed`](#orbit-tracking-fixed) — First-start probability (ingredient, [L3538–3546](../paper/main.tex#L3538)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:joint-cell`](#refine-joint-cell) — Lower energy on terminal event (ingredient, [L3537–3562](../paper/main.tex#L3537)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:real-charge`](#refine-real-charge) — Lower energy on terminal event (ingredient, [L3537–3562](../paper/main.tex#L3537)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="refine-calibration"></a>
### `refine:calibration` · proof-ingredient

Fix the sampling constants, allowed variation and slope fraction before the energy coefficient; then choose one threshold multiplier valid for every dimension and every integration level.

Statement: [L3435–3454](../paper/main.tex#L3435). Argument or source context: [L3429–3667](../paper/main.tex#L3429).

[`LastIterate.Refinement.refined_calibration`](../LastIterate/Refinement/LevelRoom.lean). Constants in the stated order. From any fixed panel/energy constants obtain room for the steep slope, variation, angular loss, level spacing and Markov charge with unchanged K_d.

[Proof note](notes/refined-clause-review.txt). Fix sampling constants and allowed positive alpha before the small slope coefficient and final level multiplier. Room inequalities hold simultaneously for every height above its lower endpoint, not just at one selected L.

Proof inputs:

- [`refine:sample-room`](#refine-sample-room) — Choose sampling first (ingredient, [L3435–3454](../paper/main.tex#L3435)): The same rounded rows and moment coefficient give the joint probability bound and order-d log-span.
- [`refine:level-scale`](#refine-level-scale) — Choose one threshold for all larger levels (ingredient, [L3618–3627](../paper/main.tex#L3618)): Pay the fixed energy coefficient, angular error and log-travel costs simultaneously without discarding the log gain in K_d.

<a id="refine-sample-room"></a>
### `refine:sample-room` · proof-ingredient

One dimension-independent row coefficient and logarithmic moment coefficient pay the conditional sign, motion and dyadic union budgets before multiplying by the number of levels.

Statement: [L3435–3439](../paper/main.tex#L3435). Argument or source context: [L3435–3453](../paper/main.tex#L3435).

[`LastIterate.Refinement.sampling_room`](../LastIterate/Refinement/SamplingRoom.lean), [`LastIterate.Refinement.logarithmic_payment`](../LastIterate/Refinement/SamplingRoom.lean). Probability budget 10^-5/(20d+1) includes the row, sign, dyadic variation and point failure terms, with the real integer span and ceiling row count.

[Proof note](notes/refined-clause-review.txt). Fix the sampling constants before dimension. Order proportional to log(ed), the actual ceiling lag count and the true dyadic-log term pay a per-comparison bound 1/(100000(20d+1)); the total log span is O(d).

<a id="refine-protocol"></a>
### `refine:protocol` · construction

Select grids immediately; record rejected intervals too, discard their candidate points only. No conditioning on acceptance.

Statement: [L3458–3488](../paper/main.tex#L3458). Argument or source context: [L3485–3521](../paper/main.tex#L3485).

[`LastIterate.Refined.stochastic_tail`](../LastIterate/Refined/StochasticTail.lean). The actual first-crossing protocol with opening/close and delay, early/steep termination, provisional hull representative, revealed candidate lags, and permanent charge of every grid including rejected ones. Its conditional tail theorem constructs the adapted process.

[Proof note](notes/refined-clause-review.txt). The proof of the original-law recursion constructs gates, permanent records, at-anchor provisional lists and at-close acceptances on a product of actual independent lag rows. All openings enter energy; only accepted rows enter commitment. The terminal choice needs no predictability.

Proof inputs:

- [`refine:start-controller`](#refine-start-controller) — Early and slope tests (construction, [L3485–3492](../paper/main.tex#L3485)): Only the earliest unblocked ordinary crossing may start a comparison, with no filtering by acceptance.
- [`refine:filtration`](#refine-filtration) — Adapted interactions (construction, [L3485–3508](../paper/main.tex#L3485)): Respect the reveal order when opening grids, appending points and testing acceptance.
- [`cross:commit`](#cross-commit) — Provisional representative (ingredient, [L3492–3499](../paper/main.tex#L3492)): Select at the forecast before evaluating the suffix comparison.
- [`refine:opening-moments`](#refine-opening-moments) — Exact constituent (ingredient, [L3485–3521](../paper/main.tex#L3485)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`refine:first-history`](#refine-first-history) — Exact constituent (ingredient, [L3485–3521](../paper/main.tex#L3485)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="refine-start-controller"></a>
### `refine:start-controller` · proof-ingredient

Irrevocable first-crossing starts, strictly after the last close, with permanent halt on an inadmissible crossing. No eventual variation or acceptance test enters the record.

Statement: [L3485–3492](../paper/main.tex#L3485). Argument or source context: [L3485–3492](../paper/main.tex#L3485).

[`LastIterate.Refined.covered_by_opening`](../LastIterate/Refined/Controller.lean), [`LastIterate.Refined.opening_has_first`](../LastIterate/Refined/Controller.lean), [`LastIterate.Refined.opening_separated`](../LastIterate/Refined/Controller.lean), [`LastIterate.Refined.opening_measurable`](../LastIterate/Refined/Controller.lean). Irrevocable first-crossing starts, strictly after the last close, with permanent halt on an inadmissible crossing. No eventual variation or acceptance test enters the record.

[Proof note](notes/refined-clause-review.txt). Scan ordinary first hits after the previous close, halt permanently at an inadmissible opportunity, and record before sampling lags. The cover includes both endpoints of the interval and the following opening is strictly later than its close.

<a id="refine-actual-prefix"></a>
### `refine:actual-prefix` · proof-ingredient

The feasible provisional list with the actual previous-bank filtration is known at n minus J; no current or later bank is used.

Statement: [L3494–3509](../paper/main.tex#L3494). Argument or source context: [L3494–3509](../paper/main.tex#L3494).

[`LastIterate.Refined.protoPrefix_adapted`](../LastIterate/Refined/ActualList.lean), [`LastIterate.Refined.protoPrefix_mem`](../LastIterate/Refined/ActualList.lean). The feasible provisional list with the actual previous-bank filtration is known at n minus J; no current or later bank is used.

[Proof note](notes/refined-clause-review.txt). The prior-level-bank filtration measures the genuine, feasibly padded prefix at n-J. Old acceptances are evaluated only once their rows close and no current-row coordinates appear.

Proof inputs:

- [`refine:read-accepted`](#refine-read-accepted) — Past-only prefix (ingredient, [L3494–3509](../paper/main.tex#L3494)): Read the old centers, rows and flags only after their closing date.
- [`refine:acceptance-cell`](#refine-acceptance-cell) — Revealed flags (ingredient, [L3494–3509](../paper/main.tex#L3494)): The membership flag used by the ordered prefix is observable at its previous close.

<a id="refine-read-accepted"></a>
### `refine:read-accepted` · proof-ingredient

Construct the provisional older list from the closed and actually accepted prefix at its forecast anchor. Its entries are measurable at that anchor.

Statement: [L3494–3509](../paper/main.tex#L3494). Argument or source context: [L3494–3509](../paper/main.tex#L3494).

[`LastIterate.Refined.panelList_measurable`](../LastIterate/Refined/Provisional.lean), [`LastIterate.Refined.oldAt_true`](../LastIterate/Refined/Provisional.lean). Construct the provisional older list from the closed and actually accepted prefix at its forecast anchor. Its entries are measurable at that anchor.

[Proof note](notes/refined-clause-review.txt). Any earlier stopped record can be read when already closed. Only accepted earlier records are used in the provisional construction at the current anchor; on closed records the censored and real values coincide.

<a id="refine-acceptance-cell"></a>
### `refine:acceptance-cell` · proof-ingredient

The actual conjunction of opening, small forecast variation and at least one passing sampled candidate is observable at the closing date.

Statement: [L3501–3510](../paper/main.tex#L3501). Argument or source context: [L3501–3510](../paper/main.tex#L3501).

[`LastIterate.Refined.accept_adapted`](../LastIterate/Refined/Acceptance.lean), [`LastIterate.Refined.variation_at_close`](../LastIterate/Refined/Acceptance.lean). The actual conjunction of opening, small forecast variation and at least one passing sampled candidate is observable at the closing date.

[Proof note](notes/refined-clause-review.txt). The close sees the real nonempty passing-row test and the actual sup through n-t. Their conjunction with opening is measurable there; no small-variation or acceptance flag enters the opening history.

<a id="refine-first-history"></a>
### `refine:first-history` · proof-ingredient

Stop at the first ordinary crossing, with its no-hit sentinel; the first admissible opening belongs to this stopped field, and every permanent record follows it.

Statement: [L3534–3547](../paper/main.tex#L3534). Argument or source context: [L3534–3547](../paper/main.tex#L3534).

[`LastIterate.Refined.actual_first`](../LastIterate/Refined/FirstHistory.lean). Stop at the first ordinary crossing, with its no-hit sentinel; the first admissible opening belongs to this stopped field, and every permanent record follows it.

[Proof note](notes/refined-clause-review.txt). The first ordinary hitting time has a valid finite sentinel. The event of a genuine admissible first start lies in its stopping field and contains every actual selection; later acceptances play no role.

Proof inputs:

- [`refine:first-open-tail`](#refine-first-open-tail) — Terminal tracking probability (ingredient, [L3534–3547](../paper/main.tex#L3534)): The stopping cell certifies the hypotheses of the genuine first-opening tracking estimate.

<a id="refine-first-open-tail"></a>
### `refine:first-open-tail` · proof-ingredient

Summing the true conditional tracking tail on disjoint first-opening cells, and transporting the midpoint slope to the terminal forecast point, bounds P(first) by twice P(Vn at least L).

Statement: [L3534–3547](../paper/main.tex#L3534). Argument or source context: [L3534–3547](../paper/main.tex#L3534).

[`LastIterate.Refined.first_open_probability`](../LastIterate/Refined/FirstOpening.lean). Summing the true conditional tracking tail on disjoint first-opening cells, and transporting the midpoint slope to the terminal forecast point, bounds P(first) by twice P(Vn at least L).

[Proof note](notes/refined-clause-review.txt). The lemma holds for any disjoint first-opening cells with the required measurable level and slope. Tracking and genuine monotonicity of the constrained orbit slope preserve at least three quarters on each cell, hence P(first)<=2P(V_n>=L).

<a id="refine-all-cells"></a>
### `refine:all-cells` · proof-ingredient

Partition over the honest starting histories at each level: joint calendar failures cost at most the level count times the single-stage budget times the first-opening probability.

Statement: [L3545–3550](../paper/main.tex#L3545). Argument or source context: [L3537–3555](../paper/main.tex#L3537).

[`LastIterate.Refined.actual_partition`](../LastIterate/Refined/Partition.lean), [`LastIterate.Refined.weighted_partition`](../LastIterate/Refined/Partition.lean). Partition over the honest starting histories at each level: joint calendar failures cost at most the level count times the single-stage budget times the first-opening probability.

[Proof note](notes/refined-clause-review.txt). Each level uses its own authorized private-bank history. Cell failures are charged at their ordinary first-crossing date, are disjoint within level, and remain weighted by the probability that the first comparison actually opened.

Proof inputs:

- [`refine:joint-cell`](#refine-joint-cell) — Each cell (ingredient, [L3545–3550](../paper/main.tex#L3545)): A different previous-bank filtration is allowed for each level.
- [`refine:weighted-errors`](#refine-weighted-errors) — Calendar summation (ingredient, [L3545–3550](../paper/main.tex#L3545)): Disjoint source dates at each level and first-opening inclusion preserve the first-opening factor.

<a id="refine-energy-event"></a>
### `refine:energy-event` · proof-ingredient

Weighted Markov on the actual first-opening event after the separate conditional budget.

Statement: [L3545–3552](../paper/main.tex#L3545). Argument or source context: [L3534–3694](../paper/main.tex#L3534).

[`LastIterate.Refined.actual_energy`](../LastIterate/Refined/EnergyEvent.lean). The weighted Markov bound at the actual first-opening history, after applying the separate aux:expect-budget conditional estimate.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`refine:first-history`](#refine-first-history) — Conditional event (ingredient, [L3545–3552](../paper/main.tex#L3545)): The calendar lies past the bounded stopping time and the first event belongs to its field.
- [`refine:opening-moments`](#refine-opening-moments) — Admissible energy records (ingredient, [L3581–3603](../paper/main.tex#L3581)): Actual permanent dyadic intervals satisfy both joint radius moments and strict nesting.
- [`refine:energy`](#refine-energy) — Stopped energy (ingredient, [L3581–3603](../paper/main.tex#L3581)): Apply the stopping-history terminal envelope estimate before weighted Markov.
- [`aux:expect-budget`](#aux-expect-budget) — Conditional budget before weighted Markov (ingredient, [L3545–3552](../paper/main.tex#L3545)): The old aggregate mapped both the earlier conditional estimate and the later Markov consequence. They are now distinct declarations: actual_energy invokes actual_stopped_energy, not the reverse.

<a id="refine-weighted-errors"></a>
### `refine:weighted-errors` · proof-ingredient

First-crossing masks disjoint within each level eliminate the calendar factor, and their inclusion in the first opening preserves its probability as a multiplier of m epsilon.

Statement: [L3545–3550](../paper/main.tex#L3545). Argument or source context: [L3537–3555](../paper/main.tex#L3537).

[`LastIterate.Refined.weighted_failures`](../LastIterate/Refined/FirstOpening.lean), [`LastIterate.Refined.weighted_level_failures`](../LastIterate/Refined/FirstOpening.lean). First-crossing masks disjoint within each level eliminate the calendar factor, and their inclusion in the first opening preserves its probability as a multiplier of m epsilon.

[Proof note](notes/refined-clause-review.txt). An arbitrary stopping calendar may be used; disjoint dates per level and inclusion of openings in the first event give m epsilon times P(first), not a conditional probability given later opening success.

<a id="refine-cut-second"></a>
### `refine:cut-second` · proof-ingredient

On the true finite learner the cutoff loss has a second-moment tail with linear A in its numerator, uniform for the permitted spans.

Statement: [L3555–3562](../paper/main.tex#L3555). Argument or source context: [L3555–3562](../paper/main.tex#L3555).

[`LastIterate.Refined.cut_tail`](../LastIterate/Refined/CutTail.lean). On the true finite learner the cutoff loss has a second-moment tail with linear A in its numerator, uniform for the permitted spans.

[Proof note](notes/refined-clause-review.txt). At p=2 apply the true positive-part cutoff increment. The bound is a square with numerator proportional to 1+d+log(1+L)+A, not an A-squared numerator. The deterministic span assumption is supplied in calibration.

Proof inputs:

- [`orbit:cut`](#orbit-cut) — Cutoff loss (ingredient, [L3555–3562](../paper/main.tex#L3555)): Apply the true L2 cutoff estimate before Markov with the linear initial-distance term.

<a id="refine-stochastic-tail"></a>
### `refine:stochastic-tail` · proof-ingredient

The genuine original law has a factor 1/16 times the lower terminal tail, plus the early, steep and cutoff terms. All other inputs are deterministic numerical inequalities.

Statement: [L3555–3562](../paper/main.tex#L3555). Argument or source context: [L3534–3694](../paper/main.tex#L3534).

[`LastIterate.Refined.stochastic_tail`](../LastIterate/Refined/StochasticTail.lean). The genuine original law has a factor 1/16 times the lower terminal tail, plus the early, steep and cutoff terms. All other inputs are deterministic numerical inequalities.

[Proof note](notes/refined-clause-review.txt). The original law, after eliminating the independent bank, compares a strict 4L upper tail to the nonstrict L tail divided by 16. The other terms are the actual early/steep cost and the squared cut cost, with the non-opening k=n case included.

Proof inputs:

- [`refine:energy-event`](#refine-energy-event) — Random energy failure (ingredient, [L3545–3552](../paper/main.tex#L3545)): The conditional estimate is multiplied by the true first-opening probability.
- [`refine:real-charge`](#refine-real-charge) — Good path (ingredient, [L3688–3694](../paper/main.tex#L3688)): All high-terminal paths avoiding the three other exceptions must pay the energy threshold.
- [`refine:all-cells`](#refine-all-cells) — Opening exception (ingredient, [L3545–3550](../paper/main.tex#L3545)): Charge the union bound over all dyadic openings to their common first event.
- [`refine:cut-second`](#refine-cut-second) — Cutoff probability (ingredient, [L3555–3562](../paper/main.tex#L3555)): This squared term has an integrable logarithmic numerator and linear A.
- [`cross:commit`](#cross-commit) — Discharge the proved configured property (ingredient, [L3670–3676](../paper/main.tex#L3670)): The recipient proves a conditional implication with the precise certified property as an input; it cannot depend on a particular choice of producer. The named assembly proves the property, supplies it to the recipient and really uses both declarations.

<a id="refine-integrated-tail"></a>
### `refine:integrated-tail` · proof-ingredient

Integrate the recursive probability bound at all large levels and absorb the old closed tail against the new strict tail; control the last-window, steep and outer errors at the same K_d scale.

Statement: [L3557–3566](../paper/main.tex#L3557). Argument or source context: [L3555–3566](../paper/main.tex#L3555).

[`LastIterate.Refinement.integrated_tail`](../LastIterate/Refinement/IntegratedTail.lean). Layer cake with the true original random variable, for all confidence levels in the recursive tail integration. This is the integration implication, not a theorem asserting the crossing recursion.

[Proof note](notes/refined-clause-review.txt). Apply the integral recursion to any nonnegative integrable X with the prescribed tail for every sufficiently large L. Keep the weak inequality at L, strict inequality at 4L and use layer integration rather than assuming no atoms.

Proof inputs:

- [`refine:level-scale`](#refine-level-scale) — Dimension overhead of the Gaussian union (ingredient, [L3561–3566](../paper/main.tex#L3561)): Choose the uniform integration scale using the actual lower-endpoint and width comparison.

<a id="refine-gaussian-scale"></a>
### `refine:gaussian-scale` · proof-ingredient

The Gaussian exponent at the lower endpoint is at least a numerical constant times C3 squared times d squared divided by log(ed) cubed.

Statement: [L3562–3565](../paper/main.tex#L3562). Argument or source context: [L3561–3565](../paper/main.tex#L3561).

[`LastIterate.Refinement.gaussian_exponent`](../LastIterate/Refinement/GaussianExponent.lean). For u=U log(ed), m=20d, the printed exponent is bounded below with explicit coefficient 1/(441U), valid for all L≥T K_d.

[Proof note](notes/refined-clause-review.txt). For eta-normalized h=L/(20d+1), u=U log(ed) and L at least T K_d, the true h squared/u is bounded below by T squared d squared/(441 U log(ed) cubed); the exponent sign is reversed correctly on taking exp of its negative.

<a id="aux-expect-budget"></a>
### `aux:expect-budget` · boxed

The expected budget for all recorded comparisons

Statement: [L3579–3588](../paper/main.tex#L3579). Argument or source context: [L3590–3604](../paper/main.tex#L3590).

[`LastIterate.Refined.actual_stopped_energy`](../LastIterate/Refined/StoppedEnergyStatement.lean). The physical eta-scaled conditional bound on every record at the first actual opening; this theorem is used in the following weighted Markov argument.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`refine:opening-moments`](#refine-opening-moments) — All records (ingredient, [L3590–3603](../paper/main.tex#L3590)): Supply the actual admissibility and radius conditions to the stopped energy estimate.
- [`refine:energy`](#refine-energy) — Envelope budget (ingredient, [L3590–3603](../paper/main.tex#L3590)): Condition at first selection; bound total energy over ALL opened intervals, including rejected comparisons.
- [`refine:first-history`](#refine-first-history) — All starting dates (ingredient, [L3590–3603](../paper/main.tex#L3590)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`orbit:midcut-fixed`](#orbit-midcut-fixed) — Energy hypotheses (ingredient, [L3592–3598](../paper/main.tex#L3592)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:distinct-controller`](#refine-distinct-controller) — Apply the general-record estimate (ingredient, [L3590–3603](../paper/main.tex#L3590)): The actual permanent distinct-date records have an identical embedding into the multiple-selection family.

<a id="refine-envelope-units"></a>
### `refine:envelope-units` · proof-ingredient

Exact pathwise change of units for the unique constrained proximal point, the Moreau objective and the two-term radius at each lag.

Statement: [L3581–3603](../paper/main.tex#L3581). Argument or source context: [L3581–3603](../paper/main.tex#L3581).

[`LastIterate.Refined.rescale_prox`](../LastIterate/Refined/EnvelopeUnits.lean), [`LastIterate.Refined.rescale_envelope`](../LastIterate/Refined/EnvelopeUnits.lean), [`LastIterate.Refined.rescale_rowRadius`](../LastIterate/Refined/EnvelopeUnits.lean). Exact pathwise change of units for the unique constrained proximal point, the Moreau objective and the two-term radius at each lag.

[Proof note](notes/refined-clause-review.txt). Scaling both decision and objective by inverse eta transforms the actual unique prox at lag j eta into the normalized prox at j, the value into eta inverse times physical envelope and row radius into eta inverse times true panel motion.

<a id="refine-opening-moments"></a>
### `refine:opening-moments` · proof-ingredient

The real learner fixes its two endpoints permanently at a forecast crossing and satisfies the required logarithmic spans, time separation and conditional second and fourth radius moments at each record, including eventual rejections.

Statement: [L3581–3603](../paper/main.tex#L3581). Argument or source context: [L3581–3603](../paper/main.tex#L3581).

[`LastIterate.Refined.activeRecords_exact`](../LastIterate/Refined/Records.lean), [`LastIterate.Refined.activeRecords_geom`](../LastIterate/Refined/Records.lean), [`LastIterate.Refined.activeRecords_moments`](../LastIterate/Refined/Records.lean). The real learner fixes its two endpoints permanently at a forecast crossing and satisfies the required logarithmic spans, time separation and conditional second and fourth radius moments at each record, including eventual rejections.

[Proof note](notes/refined-clause-review.txt). On the predictable pick cell, the fixed interval satisfies the actual count, separation, log span and both conditional second/fourth radius bounds. They include windows that will eventually be rejected.

Proof inputs:

- [`refine:opening-events`](#refine-opening-events) — Record geometry (ingredient, [L3590–3598](../paper/main.tex#L3590)): The ordinary hit calendar gives the actual number of intervals and the required ordering at every record.
- [`refine:envelope-units`](#refine-envelope-units) — Radius units (ingredient, [L3594–3598](../paper/main.tex#L3594)): The normalized radius equals the original two-term panel motion divided by eta.

<a id="refine-distinct-controller"></a>
### `refine:distinct-controller` · proof-ingredient

Embedding the distinct-date controller, or a single interval, in the full multiple-selection record family without changing the count, grid union or endpoint energy.

Statement: [L3590–3603](../paper/main.tex#L3590). Argument or source context: [L3590–3603](../paper/main.tex#L3590).

[`LastIterate.Refinement.IntervalRecords.asMulti_count`](../LastIterate/Manuscript/MultiIntervals.lean), [`LastIterate.Refinement.IntervalRecords.asMulti_energy`](../LastIterate/Manuscript/MultiIntervals.lean), [`LastIterate.Refinement.IntervalRecords.asMulti_live`](../LastIterate/Manuscript/MultiIntervals.lean). Embedding the distinct-date controller, or a single interval, in the full multiple-selection record family without changing the count, grid union or endpoint energy.

[Proof note](notes/proof-route-details.txt). The exact equalities allow the actual crossing and spectral bound to use the common free-ratio estimate with its original numerical coefficient.

<a id="refine-dyadic-dates"></a>
### `refine:dyadic-dates` · proof-ingredient

Actual rounded powers of two, valid row widths, log(N/J) independent of the number of rows, and J/t bounded by the prescribed span.

Statement: [L3590–3594](../paper/main.tex#L3590). Argument or source context: [L3485–3492](../paper/main.tex#L3485).

[`LastIterate.Refined.dyadic_room`](../LastIterate/Refined/Dates.lean). Actual rounded powers of two, valid row widths, log(N/J) independent of the number of rows, and J/t bounded by the prescribed span.

[Proof note](notes/refined-clause-review.txt). Both endpoints are actual powers of two rounded down in the order prescribed, not the integer-floor dates of the earlier PAC protocol. Positivity, J/t at most the chosen span and the independent bound on log(N/J) hold for k<n.

<a id="refine-opening-events"></a>
### `refine:opening-events` · proof-ingredient

Disjoint genuine first-crossing cells contain all starts, at most m records are selected, and later upper lags are at most half the preceding lower lag.

Statement: [L3590–3595](../paper/main.tex#L3590). Argument or source context: [L3485–3492](../paper/main.tex#L3485).

[`LastIterate.Refined.opening_in_first`](../LastIterate/Refined/OrdinaryHits.lean), [`LastIterate.Refined.firstCell_opening`](../LastIterate/Refined/OrdinaryHits.lean), [`LastIterate.Refined.hits_records_count`](../LastIterate/Refined/OrdinaryHits.lean), [`LastIterate.Refined.stop_separation`](../LastIterate/Refined/OrdinaryHits.lean). Disjoint genuine first-crossing cells contain all starts, at most m records are selected, and later upper lags are at most half the preceding lower lag.

[Proof note](notes/refined-clause-review.txt). For any finite ordered family with the first hitting time smallest, every opening belongs to the first admissible event and the count is bounded by the family size. For the actual rounded dates the next upper lag is at most half the previous lower lag.

Proof inputs:

- [`refine:start-controller`](#refine-start-controller) — Permanence and chronology (construction, [L3485–3492](../paper/main.tex#L3485)): The first accepted opening test is determined by the gate, not a later bank test.
- [`refine:dyadic-dates`](#refine-dyadic-dates) — Calendar lags (ingredient, [L3485–3492](../paper/main.tex#L3485)): Separation of successive openings combines the closed-date barrier with the dyadic half-horizon upper lag.

<a id="aux-expect-charge"></a>
### `aux:expect-charge` · boxed

Many level crossings force envelope growth

Statement: [L3606–3614](../paper/main.tex#L3606). Argument or source context: [L3616–3695](../paper/main.tex#L3616).

[`LastIterate.Manuscript.aux_expect_charge`](../LastIterate/Manuscript/ExplicitCharge.lean). One selector and one exception family, with the actual opened-event conditional bound at each selected stopping time and the physical charging implication on its complement.

[Proof note](notes/explicit-compound.txt). One selector and one exception family, with the actual opened-event conditional bound at each selected stopping time and the physical charging implication on its complement.

Proof inputs:

- [`refine:window-good`](#refine-window-good) — Envelope charge (ingredient, [L3632–3649](../paper/main.tex#L3632)): Large forecast variation forces significant positive terminal envelope energy.
- [`orbit:est`](#orbit-est) — Compare forecasts to envelope (ingredient, [L3633–3637](../paper/main.tex#L3633)): Bound endpoint forecast displacement and support at dyadic lags.
- [`panel:minimax`](#panel-minimax) — One common representative (ingredient, [L3676–3685](../paper/main.tex#L3676)): Find a hull point whose terminal direction has small projection.
- [`panel:budget`](#panel-budget) — Bound accepted directions (ingredient, [L3684–3690](../paper/main.tex#L3684)): Cap the number of small-variation successful comparisons by the cone budget.
- [`refine:accepted-geometry`](#refine-accepted-geometry) — Cap the count of accepted windows (ingredient, [L3684–3694](../paper/main.tex#L3684)): After selecting successful rows in chronological order their terminal cone rules out more than four d.
- [`refine:count-hit-charge`](#refine-count-hit-charge) — Pay for all remaining first hits (ingredient, [L3687–3694](../paper/main.tex#L3687)): Sum counts of high-variation windows and use the actual bound on low windows to force a terminal energy charge.
- [`refine:joint-cell`](#refine-joint-cell) — Conditional local exception (ingredient, [L3616–3695](../paper/main.tex#L3616)): Calendar cell has the joint required comparisons.
- [`refine:real-charge`](#refine-real-charge) — Genuine accepted-prefix charge (ingredient, [L3616–3695](../paper/main.tex#L3616)): The high-terminal path has enough energy.
- [`orbit:variation-slope-fixed`](#orbit-variation-slope-fixed) — Outer portion of interval (ingredient, [L3620–3628](../paper/main.tex#L3620)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:exception-selected`](#refine-exception-selected) — Selected opening exception (ingredient, [L3606–3608](../paper/main.tex#L3606)): The same family passed to the charging implication satisfies the stopped conditional bound.

<a id="refine-exception-selected"></a>
### `refine:exception-selected` · proof-ingredient

The selected exceptional event on each actual open cell has conditional probability bounded by the same epsilon in the stopped history.

Statement: [L3606–3608](../paper/main.tex#L3606). Argument or source context: [L3647–3663](../paper/main.tex#L3647).

[`LastIterate.Manuscript.selected_open_exception`](../LastIterate/Manuscript/ExplicitCharge.lean), [`LastIterate.Manuscript.selected_exception_bound`](../LastIterate/Manuscript/ExplicitCharge.lean). The selected exceptional event on each actual open cell has conditional probability bounded by the same epsilon in the stopped history.

[Proof note](notes/explicit-compound.txt). The selected exceptional event on each actual open cell has conditional probability bounded by the same epsilon in the stopped history.

Proof inputs:

- [`prob:cell-indicator`](#prob-cell-indicator) — Paste the selected conditional exceptions (ingredient, [L3648–3663](../paper/main.tex#L3648)): Apply the countable-cell conditional indicator identity at the actual opening.

<a id="refine-joint-cell"></a>
### `refine:joint-cell` · proof-ingredient

At one true opening the logarithmic dyadic envelope error, terminal anchor motion and local small-variation panel conclusions share one conditional exception budget.

Statement: [L3621–3667](../paper/main.tex#L3621). Argument or source context: [L3621–3667](../paper/main.tex#L3621).

[`LastIterate.Refined.cell_success`](../LastIterate/Refined/Cell.lean). At one true opening the logarithmic dyadic envelope error, terminal anchor motion and local small-variation panel conclusions share one conditional exception budget.

[Proof note](notes/refined-clause-review.txt). A joint measurable exception pays the dyadic union plus panel and anchor motion exactly once. It is conditionally small at the opening, while the favorable variation is checked only on its complement.

Proof inputs:

- [`refine:bank-panel`](#refine-bank-panel) — Masked row event (ingredient, [L3650–3667](../paper/main.tex#L3650)): Use the actual private uniform lag bank and unconditional-on-variation panel conclusion.
- [`refine:window-good`](#refine-window-good) — Envelope and anchor (ingredient, [L3621–3649](../paper/main.tex#L3621)): The envelope comparison and motion estimates hold in the same masked history.
- [`panel:fixed-contract`](#panel-fixed-contract) — Exact constituent (premise, [L3621–3667](../paper/main.tex#L3621)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="refine-window-good"></a>
### `refine:window-good` · proof-ingredient

Masked conditional dyadic union: outside the stated logarithmic failure budget the entire comparison variation is at most v/4 plus the normalized terminal envelope increment, and the anchor motion is controlled.

Statement: [L3621–3649](../paper/main.tex#L3621). Argument or source context: [L3621–3649](../paper/main.tex#L3621).

[`LastIterate.Refined.window_envelope_good`](../LastIterate/Refined/Window.lean). Masked conditional dyadic union: outside the stated logarithmic failure budget the entire comparison variation is at most v/4 plus the normalized terminal envelope increment, and the anchor motion is controlled.

[Proof note](notes/refined-clause-review.txt). Union only over the dyadic endpoints on a predictable opening mask. It controls every intermediate lag and anchor motion together, with the logarithmic number of exp(-u) terms and one early-variation exception.

Proof inputs:

- [`refine:envelope-comparison`](#refine-envelope-comparison) — Late forecast portion (ingredient, [L3632–3649](../paper/main.tex#L3632)): The realized energy increment controls the maximum late forecast change.
- [`refine:dyadic-cover`](#refine-dyadic-cover) — Dyadic union (ingredient, [L3632–3636](../paper/main.tex#L3632)): One true conditional loss bound per endpoint covers the full integer interval.

<a id="refine-level-scale"></a>
### `refine:level-scale` · proof-ingredient

Uniform room for the angular and log-travel costs, at every level above a universal multiple of one plus A squared plus d squared over log(ed).

Statement: [L3623–3627](../paper/main.tex#L3623). Argument or source context: [L3623–3627](../paper/main.tex#L3623).

[`LastIterate.Refinement.level_scale`](../LastIterate/Refinement/LevelScale.lean), [`LastIterate.Refinement.refine_log_square`](../LastIterate/Refinement/LevelScale.lean). Quantified inequalities hold for every L above the stated threshold, not only at its lower endpoint.

[Proof note](notes/refined-clause-review.txt). All heights L above T(1+A squared+K_d) are covered uniformly. The explicit log(ed) squared <=16 sqrt d gives the logarithm-versus-dimension comparison also at d=1.

<a id="refine-dyadic-cover"></a>
### `refine:dyadic-cover` · proof-ingredient

The integer lags between the exact endpoints are covered by half-intervals of dyadic points; the precise union size is one plus the logarithmic ratio divided by log 2.

Statement: [L3632–3636](../paper/main.tex#L3632). Argument or source context: [L3632–3636](../paper/main.tex#L3632).

[`LastIterate.Refined.dyadic_grid`](../LastIterate/Refined/DyadicGrid.lean). The integer lags between the exact endpoints are covered by half-intervals of dyadic points; the precise union size is one plus the logarithmic ratio divided by log 2.

[Proof note](notes/refined-clause-review.txt). For each integer lag between the endpoints, an actual dyadic v in the window satisfies j<=v<=2j. The exact endpoint count is 1+log(J/t)/log(2), including equal endpoints.

<a id="refine-envelope-comparison"></a>
### `refine:envelope-comparison` · proof-ingredient

The actual terminal Moreau value at lag j is within C eta u of the forecast risk. Monotonicity of these envelopes and the earlier forecast variation control the whole comparison interval.

Statement: [L3632–3649](../paper/main.tex#L3632). Argument or source context: [L3632–3649](../paper/main.tex#L3632).

[`LastIterate.Refined.forecast_envelope_error`](../LastIterate/Refined/EnvelopeVariation.lean), [`LastIterate.Refined.variation_by_envelopes`](../LastIterate/Refined/EnvelopeVariation.lean). The actual terminal Moreau value at lag j is within C eta u of the forecast risk. Monotonicity of these envelopes and the earlier forecast variation control the whole comparison interval.

[Proof note](notes/refined-clause-review.txt). Test both the true forecast support and the physical Moreau envelope. Uniform absolute error on t through J combines with early variation and monotonicity to yield v/4 plus the increment with the smaller-parameter value first.

Proof inputs:

- [`refine:envelope-units`](#refine-envelope-units) — Terminal objective (ingredient, [L3632–3649](../paper/main.tex#L3632)): Test the constrained envelope in true loss units and pass to the unit-step envelope with an exact equality.

<a id="refine-bank-panel"></a>
### `refine:bank-panel` · proof-ingredient

Apply the fixed panel on the original trajectory with the actual independent current bank and the measurable provisional older points. The implication on small variation is outside a masked conditional exception.

Statement: [L3650–3667](../paper/main.tex#L3650). Argument or source context: [L3413–3667](../paper/main.tex#L3413).

[`LastIterate.Refined.actual_panel`](../LastIterate/Refined/Panel.lean). Apply the fixed panel on the original trajectory with the actual independent current bank and the measurable provisional older points. The implication on small variation is outside a masked conditional exception.

[Proof note](notes/refined-clause-review.txt). The conditional panel estimate is unconditional on acceptance. On the opening cell outside its exceptional set, small actual variation implies the conclusions for the real uniform current row and provisional prefix.

Proof inputs:

- [`refine:actual-prefix`](#refine-actual-prefix) — Provisional older points (ingredient, [L3494–3502](../paper/main.tex#L3494)): All projected simplex mixtures refer to genuinely adapted feasible older points.

<a id="refine-representative-lock"></a>
### `refine:representative-lock` · proof-ingredient

On real accepted dates the padded panel prefix agrees coordinate by coordinate with the final sequence of representatives chosen at the next accepted forecast.

Statement: [L3669–3687](../paper/main.tex#L3669). Argument or source context: [L3413–3687](../paper/main.tex#L3413).

[`LastIterate.Refined.actual_rep_agreement`](../LastIterate/Refined/Locked.lean). On real accepted dates the padded panel prefix agrees coordinate by coordinate with the final sequence of representatives chosen at the next accepted forecast.

[Proof note](notes/refined-clause-review.txt). The sorted finite set of terminal accepted labels is used retrospectively only for verification. Every older entry in the actual predictable list equals its representative selected at the next accepted forecast.

<a id="refine-selected-rows"></a>
### `refine:selected-rows` · proof-ingredient

Each compressed committed representative lies in its actual retained hull and is certified at the next accepted anchor. The row range is precisely the passing low-risk sample set.

Statement: [L3669–3688](../paper/main.tex#L3669). Argument or source context: [L3669–3688](../paper/main.tex#L3669).

[`LastIterate.Refined.finalRep_cert`](../LastIterate/Refined/SelectedRows.lean), [`LastIterate.Refined.selected_row_range`](../LastIterate/Refined/SelectedRows.lean). Each compressed committed representative lies in its actual retained hull and is certified at the next accepted anchor. The row range is precisely the passing low-risk sample set.

[Proof note](notes/refined-clause-review.txt). The compressed representatives belong to the real retained hull and each nonlast certificate uses its next accepted anchor. On valid lag draws the row range is the exact population-risk-filtered set, irrespective of duplicate entries.

<a id="refine-accepted-geometry"></a>
### `refine:accepted-geometry` · proof-ingredient

Apply the terminal cone budget to the actual length m of a sequence of retained successful comparisons rather than preselecting six d levels. The last representative is paid for at the terminal center.

Statement: [L3676–3688](../paper/main.tex#L3676). Argument or source context: [L3647–3688](../paper/main.tex#L3647).

[`LastIterate.Refined.impossible_many_local_panels`](../LastIterate/Refined/SelectedGeometry.lean). Arbitrary accepted length greater than four d, the actual forecast and risk tests for every retained row, forecast commitment only with a successor; optimizes the final hull representative at the terminal center.

[Proof note](notes/refined-clause-review.txt). Apply the deterministic cone contradiction to the actual compressed ordered accepted sequence, of any length m exceeding 4d. All nonlast rows use the next anchor; only the terminal row may use the terminal center.

Proof inputs:

- [`panel:budget`](#panel-budget) — Count all retained directions (ingredient, [L3683–3688](../paper/main.tex#L3683)): Use the budget on the true number of retained rows, ruling out every count strictly above four d.
- [`panel:minimax`](#panel-minimax) — Choose one common direction (ingredient, [L3676–3685](../paper/main.tex#L3676)): A hull representative simultaneously controls projection on the earlier cone, including at the last comparison.

<a id="refine-real-count"></a>
### `refine:real-count` · proof-ingredient

The number actually accepted, not merely a preselected subset, is at most four times dimension on a high-terminal successful path.

Statement: [L3684–3690](../paper/main.tex#L3684). Argument or source context: [L3650–3690](../paper/main.tex#L3650).

[`LastIterate.Refined.retained_count`](../LastIterate/Refined/AcceptedCount.lean). The number actually accepted, not merely a preselected subset, is at most four times dimension on a high-terminal successful path.

[Proof note](notes/refined-clause-review.txt). Under the actual ordered visits, correct opening outcomes and high terminal risk, the cardinality bounded by 4d is that of every truly accepted label, not a predetermined family of favorable comparisons.

Proof inputs:

- [`refine:representative-lock`](#refine-representative-lock) — Fixed prefix (ingredient, [L3669–3688](../paper/main.tex#L3669)): Every genuine old comparator is precisely a representative available in the corresponding panel.
- [`refine:selected-rows`](#refine-selected-rows) — Committed lists (ingredient, [L3669–3688](../paper/main.tex#L3669)): The geometry is applied to actual low-risk candidate rows and actual forecast certificates.
- [`refine:accepted-geometry`](#refine-accepted-geometry) — Terminal cone budget (ingredient, [L3684–3690](../paper/main.tex#L3684)): Apply the cone contradiction to the exact number of accepted labels.

<a id="refine-count-hit-charge"></a>
### `refine:count-hit-charge` · proof-ingredient

With all 20d levels covered, at most 4d small-variation windows force normalized envelope increments at least alpha L/10 across all recorded intervals.

Statement: [L3687–3694](../paper/main.tex#L3687). Argument or source context: [L3640–3694](../paper/main.tex#L3640).

[`LastIterate.Refined.level_charge`](../LastIterate/Refined/LevelCharge.lean). On full coverage the true sum over all opened records is at least alpha L/10. Proves strict ordering from spacing and overshoot, bounds low/high cell multiplicities separately, allows overlapping covers.

[Proof note](notes/refined-clause-review.txt). All 20d hits are covered by actual opening intervals. At most 4d low-variation openings, exact spacing and the cost v/4+E on each interval yield alpha L/10 for the true sum without charging unselected gaps.

<a id="refine-real-charge"></a>
### `refine:real-charge` · proof-ingredient

The actual dyadic record energy is at least alpha L/10 when all twenty d ordinary levels are crossed admissibly with high terminal value and genuine panel estimates.

Statement: [L3688–3694](../paper/main.tex#L3688). Argument or source context: [L3650–3694](../paper/main.tex#L3650).

[`LastIterate.Refined.charge_path`](../LastIterate/Refined/ChargePath.lean). The actual dyadic record energy is at least alpha L/10 when all twenty d ordinary levels are crossed admissibly with high terminal value and genuine panel estimates.

[Proof note](notes/refined-clause-review.txt). Charge all 20d real ordinary hits to open records, bounding low-variation records by true acceptances. The lower bound alpha L/10 concerns normalized energy; multiply by positive eta for physical envelopes.

Proof inputs:

- [`refine:real-count`](#refine-real-count) — Low-variation count (ingredient, [L3688–3694](../paper/main.tex#L3688)): A small-variation record is accepted by the candidate test and counts toward the four d cap.
- [`refine:count-hit-charge`](#refine-count-hit-charge) — Coverage by fixed levels (ingredient, [L3688–3694](../paper/main.tex#L3688)): Sum the charges from the twenty d actual first crossings over their permanent intervals.
- [`refine:start-controller`](#refine-start-controller) — Coverage (ingredient, [L3688–3694](../paper/main.tex#L3688)): All first crossings of the actual run occur in a stored eligible interval.
- [`cross:commit-contract`](#cross-commit-contract) — Exact constituent (premise, [L3650–3694](../paper/main.tex#L3650)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="refine-filtration"></a>
### `refine:filtration` · construction

Auxiliary records are revealed progressively; original next update law unchanged by revealed independent records.

Statement: [L3701–3719](../paper/main.tex#L3701). Argument or source context: [L3701–3726](../paper/main.tex#L3701).

[`LastIterate.Refinement.revealed_update_expectation`](../LastIterate/Refinement/IndependentRecords.lean). Preserves the conditional law of every integrable full-learner observable, including all indicator tests, given records measurable from the old history and independent auxiliary seeds.

[Proof note](notes/refinement-history.txt). Use the learner's full finite-horizon field, independent auxiliary seed field and each record's generated sigma field. All integrable full-path observables, including real indicator tests of next-state events, have the original conditional expectation.

<a id="intro-physical-lag"></a>
### `intro:physical-lag` · clause

Conjugating the actual constrained prox rescales its parameter by eta; the physical envelope is equal to the attained minimum over the original domain.

Statement: [L3706–3718](../paper/main.tex#L3706). Argument or source context: [L3706–3718](../paper/main.tex#L3706).

[`LastIterate.Illustrations.physical_lag_units`](../LastIterate/Illustrations/Units.lean). For every real a>0 and ambient x the returned prox is the physical one and the displayed number is IsLeast in the physical image; specialize to x=W_t. No change of dates or lags.

[Proof note](notes/intro-displays.txt). For every real a>0 and ambient x the returned prox is the physical one and the displayed number is IsLeast in the physical image; specialize to x=W_t. No change of dates or lags.

Proof inputs:

- [`refine:envelope-units`](#refine-envelope-units) — Report the attained physical minimum (specialization, [L3708–3718](../paper/main.tex#L3708)): Multiply the exact prox and envelope rescalings by eta and check attainment and minimality on H.

<a id="refine-support"></a>
### `refine:support` · unboxed

Conditional expected displacement supports population risk up to a unit error after scaling.

Statement: [L3718–3726](../paper/main.tex#L3718). Argument or source context: [L3701–3726](../paper/main.tex#L3701).

[`LastIterate.Refinement.augmented_mean_support`](../LastIterate/Refinement/MeanSupport.lean). True enlarged-history conditional mean and simultaneous supporting inequality from the raw step and data law. The original-unit error is eta/2.

[Proof note](notes/refinement-history.txt). Write X=W/eta and divide F and its support inequality by eta. The half-unit error and normalized conditional motion are exact, and all feasible comparisons use one common event.

Proof inputs:

- [`refine:filtration`](#refine-filtration) — Conditional drift (construction, [L3718–3723](../paper/main.tex#L3718)): Enlarging by records through i leaves conditional mean of the next displacement unchanged.
- [`step:hyp`](#step-hyp) — Approximate support (premise, [L3718–3726](../paper/main.tex#L3718)): Expand scaled squared distances and integrate for every comparator; keep the additive unit error.

<a id="refine-innovation"></a>
### `refine:innovation` · proof-ingredient

The centered unit-step displacement innovations have norm at most two.

Statement: [L3726–3726](../paper/main.tex#L3726). Argument or source context: [L3718–3726](../paper/main.tex#L3718).

[`LastIterate.Refinement.scaled_noise_bound`](../LastIterate/Refinement/RunGrids.lean). The normalized learner motion minus its actual conditional mean has norm at most two.

[Proof note](notes/refinement-history.txt). Take the progressively enlarged filtration and unit-scaled W. Conditional norm contraction and the actual unit motion bound do not require auxiliary-seed independence for this norm estimate.

Proof inputs:

- [`trajectory:motion`](#trajectory-motion) — Bound on centered increments (ingredient, [L3718–3726](../paper/main.tex#L3718)): The normalized displacement has norm at most one; its conditional mean does too.

<a id="refine-energy"></a>
### `refine:energy` · boxed

Expected envelope change across intervals

Statement: [L3728–3739](../paper/main.tex#L3728). Argument or source context: [L3741–3750](../paper/main.tex#L3741).

[`LastIterate.Refinement.multi_energy_stopped_tight`](../LastIterate/Manuscript/MultiEnergy.lean). The general multiple-selection conditional and unconditional bound, with exactly the original sharp energyConstant; the actual one-date controller specializes it.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`refine:energy-tuning`](#refine-energy-tuning) — Tune the actual cost (ingredient, [L3741–3750](../paper/main.tex#L3741)): Bind its four concrete coefficients to one profile before applying the multiple-interval calibration.
- [`refine:ratio`](#refine-ratio) — Many intervals (ingredient, [L3741–3750](../paper/main.tex#L3741)): Use the integer dimension-dependent grid ratio after the earlier charging estimates.
- [`refine:grid-raw-multi`](#refine-grid-raw-multi) — Choose the grid ratio (ingredient, [L3741–3750](../paper/main.tex#L3741)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="refine-radius-integrability"></a>
### `refine:radius-integrability` · proof-ingredient

The finite learner's deterministic displacement and unit Lipschitz proximal cap make all fourth normalized radius moments integrable, independently of the opening tests.

Statement: [L3731–3734](../paper/main.tex#L3731). Argument or source context: [L3731–3935](../paper/main.tex#L3731).

[`LastIterate.Refinement.radius_fourth_integrable`](../LastIterate/Refinement/RunEnergyInputs.lean), [`LastIterate.Refinement.scaled_population_lip`](../LastIterate/Refinement/RunEnergyInputs.lean). No bounded-domain or global radius moment assumption: simultaneous finite learner motion and the canonical one-Lipschitz residual imply finite integrability.

[Proof note](notes/refinement-energy.txt). The finite normalized path and true residual make all moments used by conditional expectations well-defined, even away from an opening cell.

<a id="refine-energy-tuning"></a>
### `refine:energy-tuning` · proof-ingredient

An integer count cap follows by flooring the bound from interval counts and spans; the full numerical pre-tuning estimate has the calibrated profile with constants depending only on the data in the lemma.

Statement: [L3741–3750](../paper/main.tex#L3741). Argument or source context: [L3741–3832](../paper/main.tex#L3741).

[`LastIterate.Refinement.preBound_profile`](../LastIterate/Refinement/EnergyTuning.lean), [`LastIterate.Refinement.countCap_size`](../LastIterate/Refinement/EnergyTuning.lean). For positive dimensions including one, floor the allowable lag count and absorb exact entry, discard, row and matrix constants into one coefficient.

[Proof note](notes/refinement-energy.txt). With the paper's integer R and the floor of the real cap, the pre-bound is dominated by a constant multiple of the calibrated grid profile.

<a id="refine-ratio"></a>
### `refine:ratio` · proof-ingredient

Calibration of the pre-tuning bound under the multi-interval count and the actual integer choice of R, all positive integer dimensions.

Statement: [L3741–3750](../paper/main.tex#L3741). Argument or source context: [L3741–3832](../paper/main.tex#L3741).

[`LastIterate.Refinement.many_calibration`](../LastIterate/Refinement/ManyIntervals.lean). Multigrid tuning at the supplied count, coefficient 5000K including dimension one.

[Proof note](notes/refinement-matrix.txt). Multigrid tuning at the supplied count, coefficient 5000K including dimension one.

<a id="aux-envelope-grid"></a>
### `aux:envelope-grid` · boxed

Envelope change before choosing the grid ratio

Statement: [L3754–3773](../paper/main.tex#L3754). Argument or source context: [L3775–3832](../paper/main.tex#L3775).

[`LastIterate.Manuscript.aux_envelope_grid`](../LastIterate/Manuscript/AuxiliaryStatements.lean). The mapped declaration gives the stated conjunction; the proof note describes its hypotheses, constituents and quantifier order.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`refine:interval-records`](#refine-interval-records) — Count all grid points (construction, [L3778–3784](../paper/main.tex#L3778)): The end of a comparison never removes its already opened grid; count and separate the whole realized union.
- [`refine:grid-gaps`](#refine-grid-gaps) — Opening and discarded increments (ingredient, [L3808–3815](../paper/main.tex#L3808)): Charge entry gaps and the discarded-vector event using the genuine squared conditional envelope increment.
- [`refine:grid`](#refine-grid) — Choice of grid ratio (ingredient, [L3825–3825](../paper/main.tex#L3825)): Choose R at the dimension scale after bounding the expected envelope change.
- [`refine:multi-intervals`](#refine-multi-intervals) — Full opened records (construction, [L3775–3787](../paper/main.tex#L3775)): Reduce endpoint sum only by exact zero contributions.
- [`refine:grid`](#refine-grid) — Pre-tuning numerical formula (ingredient, [L3775–3832](../paper/main.tex#L3775)): The original grid and matrix proof for retained nonsingletons.
- [`aux:envelope-pairs`](#aux-envelope-pairs) — Original products in matrix budget (ingredient, [L3823–3825](../paper/main.tex#L3823)): Bound all original pair-products and the response mass.
- [`refine:grid-raw-multi`](#refine-grid-raw-multi) — Exact constituent (ingredient, [L3775–3832](../paper/main.tex#L3775)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`refine:population-rows`](#refine-population-rows) — Neighboring row estimates (ingredient, [L3788–3815](../paper/main.tex#L3788)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:local-budget`](#refine-local-budget) — Neighboring row estimates (ingredient, [L3788–3815](../paper/main.tex#L3788)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:opening-fourths`](#refine-opening-fourths) — Neighboring row estimates (ingredient, [L3788–3815](../paper/main.tex#L3788)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="refine-grid-raw-multi"></a>
### `refine:grid-raw-multi` · proof-ingredient

The generalized free-ratio grid estimate before absorbing its individual error terms into one coefficient.

Statement: [L3754–3773](../paper/main.tex#L3754). Argument or source context: [L3775–3832](../paper/main.tex#L3775).

[`LastIterate.Refinement.multi_grid_energy_raw`](../LastIterate/Manuscript/MultiEnergy.lean). The generalized free-ratio grid estimate before absorbing its individual error terms into one coefficient.

[Proof note](notes/proof-route-details.txt). It proves the actual preBound for all selected intervals with the same count caps and only p=2 and p=4 moments. The full opened union pair bound is obtained first and restricted only by nonnegativity. The displayed profile follows by preBound_general; the tuning retains the sharper coefficient.

Proof inputs:

- [`refine:multi-intervals`](#refine-multi-intervals) — Zero singleton energy (ingredient, [L3782–3782](../paper/main.tex#L3782)): Only the zero endpoint increments are removed; all opening/grid count and pair bounds are preserved.
- [`refine:full-pair-restriction`](#refine-full-pair-restriction) — Full union pair bound (ingredient, [L3782–3782](../paper/main.tex#L3782)): Retained nonnegative pair products are bounded by the complete opened union before conditional integration.

<a id="refine-integer-grid"></a>
### `refine:integer-grid` · construction

Construct the exact integer grid, prove multiplicative separation and bound its cardinality by one plus the logarithmic span divided by twice log R.

Statement: [L3754–3784](../paper/main.tex#L3754). Argument or source context: [L3728–3832](../paper/main.tex#L3728).

[`LastIterate.Refinement.integerGrid_count`](../LastIterate/Refinement/IntegerGrid.lean), [`LastIterate.Refinement.integerGrid_separated`](../LastIterate/Refinement/IntegerGrid.lean), [`LastIterate.Refinement.integerGrid_entry`](../LastIterate/Refinement/IntegerGrid.lean). Integer logarithm of k/l fixes the maximal exponent. Endpoint rounding, spacing and finite cardinality are proved.

[Proof note](notes/refinement-envelope-grid.txt). For positive integer l≤k and R≥2 use exactly l times powers of R² until the upper endpoint would be exceeded.

<a id="refine-interval-records"></a>
### `refine:interval-records` · construction

At each date take the union of all selected grids. Same-date selections can have at most one nonsingleton interval, and all selected lags remain separated; predictable membership holds before the lag begins.

Statement: [L3754–3784](../paper/main.tex#L3754). Argument or source context: [L3728–3832](../paper/main.tex#L3728).

[`LastIterate.Refinement.IntervalRecords.live_count`](../LastIterate/Refinement/IntervalRecords.lean), [`LastIterate.Refinement.IntervalRecords.live_separation`](../LastIterate/Refinement/IntervalRecords.lean), [`LastIterate.Refinement.IntervalRecords.live_union`](../LastIterate/Refinement/IntervalRecords.lean). No supplied total grid count; derive it from the number of opened intervals, their known log span and temporal separation.

[`LastIterate.Refinement.MultiIntervals.union_separated`](../LastIterate/Manuscript/MultiIntervals.lean), [`LastIterate.Refinement.MultiIntervals.unionGrid_mem`](../LastIterate/Manuscript/MultiIntervals.lean), [`LastIterate.Refinement.MultiIntervals.union_count`](../LastIterate/Manuscript/MultiIntervals.lean), [`LastIterate.Refinement.ordered_selection_pairs`](../LastIterate/Manuscript/MultiIntervals.lean). The new union and separation/count statement allows several intervals at the same date; the consecutive selection requirements imply the pairwise conditions.

[Proof note](notes/statistical-and-stopping-bridges.txt). The general union of predictable grids allows multiple selected intervals at one date; the existing one-interval record construction remains a special case.

Proof inputs:

- [`refine:integer-grid`](#refine-integer-grid) — All realized lag sets (construction, [L3778–3783](../paper/main.tex#L3778)): Union the arithmetic grids from all nonempty calendar records and sum their individual cardinality bounds.

<a id="refine-multi-intervals"></a>
### `refine:multi-intervals` · construction

Union of all same-date selected grid lags. The energy of a singleton interval is exactly zero; no singleton is dropped from the pair bound.

Statement: [L3776–3787](../paper/main.tex#L3776). Argument or source context: [L3754–3787](../paper/main.tex#L3754).

[`LastIterate.Refinement.MultiIntervals.union_separated`](../LastIterate/Manuscript/MultiIntervals.lean), [`LastIterate.Refinement.MultiIntervals.energy_eq`](../LastIterate/Manuscript/MultiIntervals.lean), [`LastIterate.Refinement.MultiIntervals.positive_live_subset`](../LastIterate/Manuscript/MultiIntervals.lean). Full union for the pair calculation, exact zero singleton deletion for endpoint energy.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

<a id="refine-full-pair-restriction"></a>
### `refine:full-pair-restriction` · proof-ingredient

Nonnegative pair products on the subset of grids retained for endpoint increments are bounded by the pair sum on the whole union.

Statement: [L3782–3782](../paper/main.tex#L3782). Argument or source context: [L3782–3782](../paper/main.tex#L3782).

[`LastIterate.Refinement.rowPairs_mono`](../LastIterate/Refinement/DistinctRows.lean). Nonnegative pair products on the subset of grids retained for endpoint increments are bounded by the pair sum on the whole union.

[Proof note](notes/proof-route-details.txt). This monotonicity is applied after the full union's proved conditional pair estimate, before the conditional matrix cost.

<a id="refine-ramp"></a>
### `refine:ramp` · proof-ingredient

The true lag ramp has total weight in [N/2,N] and turns displacement into its first-half average minus the terminal point; its weighted conditional mean is the square root of N times y.

Statement: [L3788–3794](../paper/main.tex#L3788). Argument or source context: [L3788–3794](../paper/main.tex#L3788).

[`LastIterate.Refinement.row_weight_bounds`](../LastIterate/Refinement/RowKinematics.lean), [`LastIterate.Refinement.ramp_motion`](../LastIterate/Refinement/RowKinematics.lean), [`LastIterate.Refinement.ramp_conditional_motion`](../LastIterate/Refinement/RowKinematics.lean). All positive integer lags with precisely the paper's ceil-half ramp, including lag one.

[Proof note](notes/refinement-rows.txt). The same first-half average, chronological orientation, total weights and true conditional innovations are used.

<a id="refine-grid"></a>
### `refine:grid` · proof-ingredient

Truncated matrix/determinant estimate before choosing geometric grid ratio R squared.

Statement: [L3803–3812](../paper/main.tex#L3803). Argument or source context: [L3803–3829](../paper/main.tex#L3803).

[`LastIterate.Refinement.pre_energy`](../LastIterate/Refinement/PreEnergy.lean), [`LastIterate.Refinement.pre_energy_with_pairs`](../LastIterate/Refinement/PreEnergy.lean). The original exact pre-tuning estimate and its internal cost aggregation supplied with a proved pair bound. The general multiple-selection proof uses the latter with the full union bound, not an oracle.

[Proof note](notes/refinement-energy.txt). For any integer R at least two, arbitrary nonempty-interval and started-lag caps enter separately and the bound is conditional at any history before selection.

Proof inputs:

- [`refine:halving`](#refine-halving) — Grid entry and increment moments (ingredient, [L3805–3810](../paper/main.tex#L3805)): Sum successive one-parameter halving bounds before inserting residual moments and paying grid entry gaps.
- [`refine:learner-matrix`](#refine-learner-matrix) — Matrix term in total envelope change (ingredient, [L3825–3828](../paper/main.tex#L3825)): The good-pair loss multiplies this initial-history bound by the coefficient 2R.
- [`refine:stopped-entries`](#refine-stopped-entries) — Entry term (ingredient, [L3810–3828](../paper/main.tex#L3810)): Sum one conditional entry charge per actual opened interval.
- [`refine:all-discards`](#refine-all-discards) — Bad-pair contribution (ingredient, [L3813–3828](../paper/main.tex#L3813)): Sum the stopped true rejection costs before bounding the matrix term on good pairs.
- [`refine:endpoint-telescope`](#refine-endpoint-telescope) — First pathwise reduction (ingredient, [L3803–3829](../paper/main.tex#L3803)): Separate true endpoint energies into initial entries and neighboring increments.
- [`refine:actual-good-row`](#refine-actual-good-row) — Good rows and unthresholded errors (ingredient, [L3816–3828](../paper/main.tex#L3816)): There is no second counting of donor or receiver errors; the true v,y supports provide exactly the factor 2R.
- [`refine:energy-integrability`](#refine-energy-integrability) — Conditional expectation after pathwise inequality (ingredient, [L3825–3829](../paper/main.tex#L3825)): The actual selected sums are integrable before applying conditional monotonicity and linearity.
- [`refine:radius-integrability`](#refine-radius-integrability) — No unfunded integrability hypothesis (ingredient, [L3805–3815](../paper/main.tex#L3805)): Opening-local radius bounds can be used directly because the finite trajectory already justifies conditional moments.
- [`refine:row-charge`](#refine-row-charge) — Support-row coefficient in the pre-tuning budget (ingredient, [L3816–3829](../paper/main.tex#L3816)): Apply the shared adjacent-row coefficient to actual lags; in the stopped version charge the discard, entry and matrix sums using the initial-history bounds.
- [`refine:pairs`](#refine-pairs) — Matrix estimate (ingredient, [L3817–3828](../paper/main.tex#L3817)): Bound accumulated squared truncated products by the absolute-product sum before Cauchy-Schwarz.
- [`ext:elliptical`](#ext-elliptical) — Leverage sum (external, [L3817–3824](../paper/main.tex#L3817)): Truncated norm bounds leverage; apply determinant potential with initial R² times identity.

<a id="refine-halving"></a>
### `refine:halving` · proof-ingredient

Test the old proximal point to bound one parameter halving by the old residual squared divided by twice its parameter.

Statement: [L3805–3806](../paper/main.tex#L3805). Argument or source context: [L3805–3806](../paper/main.tex#L3805).

[`LastIterate.Refinement.moreau_halving`](../LastIterate/Refinement/Moreau.lean). Exact two-sided halving inequality with the canonical old residual and unconstrained ambient query point.

[Proof note](notes/signed-moreau.txt). Any positive scale, actual constrained minimizers, and arbitrary ambient query. Specialize to the paper's terminal state and take the old scale b.

<a id="refine-diameter-bridge"></a>
### `refine:diameter-bridge` · proof-ingredient

For b at least one, the true terminal residual is bounded by the diameter plus starting residual at ceil b; below one use the actual unit Lipschitz proximal cap.

Statement: [L3806–3808](../paper/main.tex#L3806). Argument or source context: [L3805–3808](../paper/main.tex#L3805).

[`LastIterate.Refinement.halfGap_sq_large`](../LastIterate/Refinement/EnvelopeBridge.lean), [`LastIterate.Refinement.halfGap_sq_small`](../LastIterate/Refinement/EnvelopeBridge.lean). The terminal noninteger residual uses the ceiling lag on the same path, or the true primal Lipschitz bound for scales below one.

[Proof note](notes/refinement-envelope-grid.txt). Use monotonicity in the parameter and Lipschitz dependence on the query to move the rounded terminal residual to the true lag start plus its actual displacement maximum.

Proof inputs:

- [`refine:halving`](#refine-halving) — One dyadic gap (ingredient, [L3805–3808](../paper/main.tex#L3805)): Test the old canonical proximal point, then control its true terminal residual in either scale regime.

<a id="refine-grid-gaps"></a>
### `refine:grid-gaps` · proof-ingredient

The explicit integer grid has an entry gap of ratio at most 8R²; it and every consecutive envelope increment have opening-conditional second moment O(log²(2R)); the low endpoint l/8 controls l.

Statement: [L3808–3810](../paper/main.tex#L3808). Argument or source context: [L3803–3810](../paper/main.tex#L3803).

[`LastIterate.Refinement.grid_interval_moments`](../LastIterate/Refinement/IntervalGaps.lean), [`LastIterate.Refinement.interval_telescope`](../LastIterate/Refinement/IntervalGaps.lean). True entry and adjacent increments on the exact integer grid, conditional on a possibly event-local fourth-moment premise; the pathwise sum covers the complete requested interval.

[Proof note](notes/refinement-envelope-grid.txt). For any fixed opened interval, supply its normalized radius fourth-moment bounds on its opening event. The final estimate 64 log²(2R) max(1,K4) applies to the actual first gap and every intra-grid increment.

Proof inputs:

- [`refine:integer-grid`](#refine-integer-grid) — Physical adjacent and entry endpoints (construction, [L3808–3810](../paper/main.tex#L3808)): The last valid exponent overshoots at its successor; the first envelope parameter divides its lag by eight.
- [`refine:diameter-bridge`](#refine-diameter-bridge) — Conditional L² bound (ingredient, [L3806–3808](../paper/main.tex#L3806)): Use the fourth moment at each ceiling lag and finite Cauchy–Schwarz over the dyadic increments.

<a id="refine-endpoint-telescope"></a>
### `refine:endpoint-telescope` · proof-ingredient

Sum the genuine l to k envelope changes over interval records. The low grid endpoint l/8 covers l; only adjacent increments in the same grid contribute.

Statement: [L3810–3811](../paper/main.tex#L3810). Argument or source context: [L3803–3829](../paper/main.tex#L3803).

[`LastIterate.Refinement.IntervalRecords.energy_telescope`](../LastIterate/Refinement/EnergyPath.lean). Exact original l,k endpoints, one initial gap per interval and all actual neighbors, allowing no starts and singleton grids.

[Proof note](notes/refinement-energy.txt). Nothing is charged between the last lag of one interval and the first lag of another; all endpoint energies have their original physical parameters.

Proof inputs:

- [`refine:grid-gaps`](#refine-grid-gaps) — Original endpoints (ingredient, [L3803–3811](../paper/main.tex#L3803)): Telescope the adjacent grid values in each interval and dominate the genuine lower endpoint.
- [`refine:charge-records`](#refine-charge-records) — Exact sum over opened intervals (construction, [L3810–3829](../paper/main.tex#L3810)): Disjoint records transform the calendar sum back into the two distinct sets of charged upper and receiving lags.

<a id="refine-stopped-entries"></a>
### `refine:stopped-entries` · proof-ingredient

Each first entry gap is bounded at the opening from the ratio 8R²; summing its stopping-history expectation costs the interval count times log(2R), not the lag count.

Statement: [L3810–3811](../paper/main.tex#L3810). Argument or source context: [L3803–3811](../paper/main.tex#L3803).

[`LastIterate.Refinement.stopped_entry`](../LastIterate/Refinement/StoppedEntry.lean), [`LastIterate.Refinement.entry_dominates`](../LastIterate/Refinement/StoppedEntry.lean). The entry majorant at k/(8R²) covers the actual first physical parameter and its stopped sum costs at most 8 sqrt(max(1,L)) log(2R) times the interval cap.

[Proof note](notes/refinement-energy.txt). The bound for the dominating endpoint k/(8R²) covers any actual first grid point, and there is only one such charge per selected interval.

Proof inputs:

- [`refine:charge-records`](#refine-charge-records) — One top per interval (construction, [L3810–3811](../paper/main.tex#L3810)): The derived upper-lag record count is bounded by the number of actual interval dates, not all selected lags.
- [`refine:opening-charge`](#refine-opening-charge) — Conditional entry sum (ingredient, [L3810–3811](../paper/main.tex#L3810)): Lift the reveal-cell expectation of the top gap majorant to the earlier history.
- [`refine:halving`](#refine-halving) — Entry ratio (ingredient, [L3805–3810](../paper/main.tex#L3805)): The half-parameter increments control even the parameter k/(8R²) at the interval opening.

<a id="refine-conditional-markov"></a>
### `refine:conditional-markov` · proof-ingredient

At the opening history the conditional threshold-exceedance probability is bounded by the sum of fourth moments divided by R to the fourth.

Statement: [L3813–3814](../paper/main.tex#L3813). Argument or source context: [L3813–3814](../paper/main.tex#L3813).

[`LastIterate.Refinement.conditional_badPair`](../LastIterate/Refinement/ConditionalDiscard.lean). Conditional probability means the conditional expectation of the actual event indicator, under the original law.

[Proof note](notes/refinement-energy.txt). Apply conditional monotonicity to R to the fourth times the original threshold-event indicator.

<a id="refine-discard"></a>
### `refine:discard` · proof-ingredient

The fourth-moment bad event and its discarded second-moment increment cost.

Statement: [L3813–3815](../paper/main.tex#L3813). Argument or source context: [L3813–3815](../paper/main.tex#L3813).

[`LastIterate.Refinement.discarded_increment`](../LastIterate/Refinement/Discard.lean). For any probability law with the two displayed moments the actual radius-exceedance integral is at most L sqrt(V)/R². This does not derive the moments under a random history.

[Proof note](notes/refined-clause-review.txt). For nonnegative increments, the true fourth-moment bad-pair set and Cauchy bound the restricted integral by L sqrt(V)/R squared. The stopped opening-specific version is supplied separately by the proved conditional-discard modules.

<a id="refine-opened-discard"></a>
### `refine:opened-discard` · proof-ingredient

The actual original donor and receiver threshold event discards at most order log(2R)/R² in local conditional expectation for the physical envelope increment.

Statement: [L3814–3815](../paper/main.tex#L3814). Argument or source context: [L3805–3815](../paper/main.tex#L3805).

[`LastIterate.Refinement.run_discard_local`](../LastIterate/Refinement/RunDiscard.lean). The scaled learner, original terminal Moreau increment and v_{NR²},y_N are used. The only stochastic premise is the fourth normalized radius on the actual opening cell.

[Proof note](notes/refinement-energy.txt). The threshold, consecutive physical donor and receiver, and difference of the two proper Moreau envelopes are precisely the quantities at the recorded proof site.

Proof inputs:

- [`refine:opening-fourths`](#refine-opening-fourths) — Two different original lags (ingredient, [L3813–3815](../paper/main.tex#L3813)): Use the donor v at NR² and receiver y at N, each under the same opening history.
- [`refine:conditional-markov`](#refine-conditional-markov) — Threshold-exceedance probability (ingredient, [L3813–3815](../paper/main.tex#L3813)): Apply the actual local original-vector moments before conditioning further.
- [`refine:conditional-event-cauchy`](#refine-conditional-event-cauchy) — Discarded increment (ingredient, [L3814–3815](../paper/main.tex#L3814)): Apply the conditional product inequality to the event indicator and the Moreau gap on the same paths.
- [`refine:halving`](#refine-halving) — Second moment of the true gap (ingredient, [L3805–3815](../paper/main.tex#L3805)): The dyadic half-parameter estimate supplies the factor log(2R).

<a id="refine-all-discards"></a>
### `refine:all-discards` · proof-ingredient

Sum the conditional discard charges over every opened receiver, including rejected intervals; their total initial-history cost is at most the per-pair bound times the lag cap.

Statement: [L3815–3815](../paper/main.tex#L3815). Argument or source context: [L3803–3829](../paper/main.tex#L3803).

[`LastIterate.Refinement.stopped_discard`](../LastIterate/Refinement/StoppedDiscard.lean), [`LastIterate.Refinement.IntervalRecords.stopped_payload`](../LastIterate/Refinement/StoppedDiscard.lean). Local true threshold charges yield the initial-history bound with the deterministic lag cap, not a conditional fixed-count fiction.

[Proof note](notes/refinement-energy.txt). Take the initial stopping sigma-field and sum the actual conditional discard estimates, with no conditioning on their eventual count.

Proof inputs:

- [`refine:charge-records`](#refine-charge-records) — Charge only real pair receivers (construction, [L3813–3829](../paper/main.tex#L3813)): Use known-at-opening receiver records and their count bound by the complete lag union.
- [`refine:opened-discard`](#refine-opened-discard) — Sum the rejected threshold failures (ingredient, [L3814–3829](../paper/main.tex#L3814)): Lift each opening-cell estimate to the initial stopping history and charge all openings.
- [`refine:opening-charge`](#refine-opening-charge) — Random number of opened neighbors (ingredient, [L3815–3829](../paper/main.tex#L3815)): Use the stopped first-reveal tower on the derived receiver records.

<a id="refine-conditional-event-cauchy"></a>
### `refine:conditional-event-cauchy` · proof-ingredient

Conditional event Cauchy multiplies the square-root probability and square-root gap moment on the actual opening cell, with no independence.

Statement: [L3815–3815](../paper/main.tex#L3815). Argument or source context: [L3814–3815](../paper/main.tex#L3814).

[`LastIterate.Refinement.conditional_event_cauchy`](../LastIterate/Refinement/ConditionalDiscard.lean). The conditional Cauchy bound uses the square inequality on the threshold event and known positive local bounds; no independence from the gap.

[Proof note](notes/refinement-energy.txt). Use the weighted square proof of conditional Cauchy with known local moment bounds, allowing the data-dependent threshold event.

<a id="refine-actual-good-row"></a>
### `refine:actual-good-row` · proof-ingredient

Use the actual population rows at the neighboring physical lags to bound a good increment with coefficient 2R. The upper and lower errors each enter at most once.

Statement: [L3816–3816](../paper/main.tex#L3816). Argument or source context: [L3799–3935](../paper/main.tex#L3799).

[`LastIterate.Refinement.run_adjacent_rows`](../LastIterate/Refinement/EnergyRows.lean), [`LastIterate.Refinement.energy_path_bound`](../LastIterate/Refinement/EnergyRows.lean). An actual learner event simultaneous in all eligible lags feeds the physical neighboring supports and separately charged bad event; the path bound aggregates the row errors once.

[Proof note](notes/refinement-energy.txt). The good case uses both actual objective supports and replaces the original vectors only where the threshold succeeds. The complement is paid using its true loss.

Proof inputs:

- [`refine:population-rows`](#refine-population-rows) — Test later support at earlier average (ingredient, [L3816–3816](../paper/main.tex#L3816)): Use the two uniform objective inequalities on the same learner path and actual time window.

<a id="refine-row-charge"></a>
### `refine:row-charge` · proof-ingredient

Conditional-on-inputs charge inequality from the two support rows, caps, fourth moments and the earlier-pair bound; no claim here to prove those inputs.

Statement: [L3816–3828](../paper/main.tex#L3816). Argument or source context: [L3813–3829](../paper/main.tex#L3813).

[`LastIterate.Refinement.selected_charge`](../LastIterate/Refinement/GridCharge.lean), [`LastIterate.Refinement.adjacent_row`](../LastIterate/Refinement/GridCharge.lean). Explicit expected neighboring row increment and its pathwise support coefficient from both objective supports, spacing, errors and moments; excludes entry gaps.

[Proof note](notes/refined-clause-review.txt). The deterministic affine test gives a signed envelope change bounded by true row errors and 2R times the absolute cross product. The good-pair truncation and complementary fourth-moment cost are combined only for adjacent selected pairs.

Proof inputs:

- [`refine:matrix-mean`](#refine-matrix-mean) — Cost on capped pairs (ingredient, [L3824–3828](../paper/main.tex#L3824)): Multiply the expected truncated-pair charge by the row coefficient 2R.
- [`refine:discard`](#refine-discard) — Large vectors (ingredient, [L3813–3816](../paper/main.tex#L3813)): Add the discarded increment expectation from the fourth moments before summing the accepted threshold terms.

<a id="ext-elliptical"></a>
### `ext:elliptical` · external-input

Elliptical potential inequality; determinant bound for sums of truncated vector outer products.

Statement: [L3817–3823](../paper/main.tex#L3817). Argument or source context: [L3817–3823](../paper/main.tex#L3817).

[`LastIterate.Refinement.elliptical_potential`](../LastIterate/Refinement/SpectralBudget.lean). Self-contained proof of the externally cited capped Gram inequality in precisely the form used by the paper.

[Proof note](notes/refinement-matrix.txt). Self-contained proof of the externally cited capped Gram inequality in precisely the form used by the paper.

<a id="refine-chronological-mass"></a>
### `refine:chronological-mass` · proof-ingredient

In the descending list of distinct started lags, each strictly earlier prefix is exactly the set of larger lags; the untruncated Gram mass is the response square sum plus the earlier original absolute products.

Statement: [L3817–3824](../paper/main.tex#L3817). Argument or source context: [L3817–3824](../paper/main.tex#L3817).

[`LastIterate.Refinement.chronological_mass`](../LastIterate/Refinement/LagOrder.lean), [`LastIterate.Refinement.lagAt_prefix_sum`](../LastIterate/Refinement/LagOrder.lean), [`LastIterate.Refinement.lagIndex_next`](../LastIterate/Refinement/LagOrder.lean). The ordered lag list, rank and prefix sums are reconstructed from the realized finite set, including the empty case.

[Proof note](notes/refinement-realized-matrix.txt). Enumerate each finite lag set in decreasing order; both inverse identities, the strict prefix and the exact original mass hold without an adapted final rank.

<a id="refine-matrix-pairs"></a>
### `refine:matrix-pairs` · proof-ingredient

Pathwise weighted Cauchy on selected neighboring pairs uses strictly earlier truncated Gram prefixes and the original cross-products.

Statement: [L3817–3825](../paper/main.tex#L3817). Argument or source context: [L3817–3825](../paper/main.tex#L3817).

[`LastIterate.Refinement.consecutive_pairs`](../LastIterate/Refinement/TruncatedPairs.lean). Exact Euclidean quadratic form, true truncated vectors, arbitrary eligible adjacent pairs and all earlier original products.

[Proof note](notes/refinement-matrix.txt). Exact Euclidean quadratic form, true truncated vectors, arbitrary eligible adjacent pairs and all earlier original products.

Proof inputs:

- [`ext:elliptical`](#ext-elliptical) — Control Gram leverage (external, [L3820–3825](../paper/main.tex#L3820)): Use actual truncated leverage sum when taking weighted Cauchy over consecutive pairs.

<a id="refine-response-mass"></a>
### `refine:response-mass` · proof-ingredient

The summed original response squares and nonnegative upper and lower row errors cost at most a constant times the lag cap, conditional on the initial history.

Statement: [L3823–3824](../paper/main.tex#L3823). Argument or source context: [L3803–3936](../paper/main.tex#L3803).

[`LastIterate.Refinement.stopped_response`](../LastIterate/Refinement/ResponseMass.lean), [`LastIterate.Refinement.response_local`](../LastIterate/Refinement/ResponseMass.lean). Charge original residual squares and both actual nonnegative row errors together; a deterministic cap controls the sum from the initial stopping history.

[Proof note](notes/refinement-realized-matrix.txt). From the stated p=2 radius bound on the opening cells, control the combined original response squares and both row errors conditioned on an initial stopping history; in particular control the first Gram term by nonnegativity.

Proof inputs:

- [`refine:opening-charge`](#refine-opening-charge) — Sum moments at actual openings (ingredient, [L3823–3824](../paper/main.tex#L3823)): The first-reveal tower bound charges even later-rejected grids without conditioning on their total number.
- [`refine:local-budget`](#refine-local-budget) — Response and explicit row errors (ingredient, [L3844–3845](../paper/main.tex#L3844)): The local combined cost contains the squared original lag vector and both nonnegative errors.
- [`refine:noise-fourth`](#refine-noise-fourth) — Original residual y=m-v (ingredient, [L3844–3845](../paper/main.tex#L3844)): The ramp-noise fourth moment bounds the noise-square contribution to each response.

<a id="refine-actual-neighbors"></a>
### `refine:actual-neighbors` · proof-ingredient

Consecutive donor/receiver pairs in the same opened interval give neighboring ranks in the full realized order; their prefix quadratic bound sums against the actual original pair array.

Statement: [L3824–3825](../paper/main.tex#L3824). Argument or source context: [L3817–3825](../paper/main.tex#L3817).

[`LastIterate.Refinement.IntervalRecords.children_mass`](../LastIterate/Refinement/GridEdges.lean), [`LastIterate.Refinement.IntervalRecords.exact_neighbors`](../LastIterate/Refinement/GridEdges.lean). Only actual adjacent powers in one record are selected, not potential ratio matches across two records. The Gram ordering is used pathwise and no sigma-field claim is made for it.

[Proof note](notes/refinement-realized-matrix.txt). Within each fixed interval pair the donor equals R squared times the positive receiving lag; ordered interval separation excludes all intermediate ranks from other grids.

Proof inputs:

- [`refine:interval-records`](#refine-interval-records) — Pairs in the same grid only (construction, [L3824–3825](../paper/main.tex#L3824)): Use progressive endpoint records to recover both lags in the union and exclude any intervening point from a different interval.
- [`refine:chronological-mass`](#refine-chronological-mass) — Strictly earlier Gram prefixes (ingredient, [L3818–3825](../paper/main.tex#L3818)): The ordered finite lag sum rewrites exactly to the original cross-products indexed by larger lags.
- [`refine:matrix-pairs`](#refine-matrix-pairs) — Apply weighted Cauchy on the realized rows (ingredient, [L3818–3825](../paper/main.tex#L3818)): Feed the injective set of donor ranks into the deterministic consecutive-pair inequality.

<a id="refine-learner-matrix"></a>
### `refine:learner-matrix` · clause

The actual learner satisfies the stopped truncated-pair bound on every opened grid from the paper's radius premise; the response and pair energies are derived rather than stipulated.

Statement: [L3824–3825](../paper/main.tex#L3824). Argument or source context: [L3817–3825](../paper/main.tex#L3817).

[`LastIterate.Refinement.run_truncated_matrix`](../LastIterate/Refinement/RunMatrix.lean), [`LastIterate.Refinement.run_truncated_matrix_with_pairs`](../LastIterate/Refinement/RunMatrix.lean). The true truncated matrix estimate: either prove its own original pair bound or use the conditional pair bound already proved on all opened grids. No additional assumption of the root theorem.

[Proof note](notes/refinement-realized-matrix.txt). With L=2C1 squared the stated radius premise supplies the required conditional second moment. Multiply the proved expected sum by the row coefficient 2R to obtain precisely the order of the third term in the pre-tuning bracket.

Proof inputs:

- [`refine:pairs`](#refine-pairs) — Original products in the quadratic array (ingredient, [L3824–3825](../paper/main.tex#L3824)): Insert the initial-history bound for actual absolute cross-products before the final square root.
- [`refine:response-mass`](#refine-response-mass) — Untruncated response energy (ingredient, [L3824–3825](../paper/main.tex#L3824)): Discard the nonnegative row errors from the combined stopped charge to control the sum of response squares.
- [`refine:stopped-matrix`](#refine-stopped-matrix) — Actual learner specialization (ingredient, [L3824–3825](../paper/main.tex#L3824)): Use its measurable square-integrable vectors, true original conditional mass and deterministic count cap.

<a id="refine-matrix-mean"></a>
### `refine:matrix-mean` · proof-ingredient

The second Cauchy–Schwarz on the probability space bounds the actual expected selected truncated-pair sum.

Statement: [L3824–3825](../paper/main.tex#L3824). Argument or source context: [L3817–3828](../paper/main.tex#L3817).

[`LastIterate.Refinement.expected_consecutive_pairs`](../LastIterate/Refinement/ExpectedPairs.lean). Measurable selectors may depend on the path; the earlier absolute-product moment and response square moment are the two inputs.

[Proof note](notes/refined-clause-review.txt). Any measurable eligible adjacent-pair mask and global moment totals give an absolute truncated cross term bounded by R sqrt(2d log(1+N/d)) sqrt(Y+M). The stopped applied version controls the corresponding genuine chronological mask separately.

Proof inputs:

- [`refine:matrix-pairs`](#refine-matrix-pairs) — Take expectations (ingredient, [L3824–3827](../paper/main.tex#L3824)): Apply the second Cauchy step after bounding the response quadratics by the earlier untruncated absolute products.

<a id="refine-stopped-matrix"></a>
### `refine:stopped-matrix` · proof-ingredient

Conditional Jensen after the pathwise matrix inequality bounds the truncated sum over all actual neighboring pairs from a conditional bound on the original quadratic mass.

Statement: [L3824–3825](../paper/main.tex#L3824). Argument or source context: [L3817–3825](../paper/main.tex#L3817).

[`LastIterate.Refinement.IntervalRecords.conditional_children_matrix`](../LastIterate/Refinement/MatrixMean.lean), [`LastIterate.Refinement.conditional_sqrt_charge`](../LastIterate/Refinement/MatrixMean.lean). An actual conditional Jensen proof; all indices needed for coordinate measurability lie inside the horizon. The original energy bound is an input only at this generic stage.

[Proof note](notes/refinement-realized-matrix.txt). Specialize an arbitrary conditioning field to the initial stopping sigma-field. Only actual neighbors in a single grid are charged and the cap need only bound the cardinality of the realized union.

Proof inputs:

- [`refine:actual-neighbors`](#refine-actual-neighbors) — Conditional second Cauchy (ingredient, [L3824–3825](../paper/main.tex#L3824)): Square the realized bound and then apply conditional Jensen on the initial sigma-field.

<a id="refine-energy-integrability"></a>
### `refine:energy-integrability` · proof-ingredient

The random summed endpoint energy and realized truncated-pair sum are integrable, justifying the conditional inequalities on the original probability space.

Statement: [L3825–3831](../paper/main.tex#L3825). Argument or source context: [L3754–3936](../paper/main.tex#L3754).

[`LastIterate.Refinement.IntervalRecords.energy_integrable`](../LastIterate/Refinement/EnergyIntegrability.lean), [`LastIterate.Refinement.IntervalRecords.matrix_integrable`](../LastIterate/Refinement/EnergyIntegrability.lean). Finite opening-cell sum and bounded truncated vectors; reveal-time measurability of the final order is not required.

[Proof note](notes/refinement-energy.txt). The optional finite endpoint and matrix sums used in conditional monotonicity and integration are genuinely integrable.

<a id="aux-envelope-row"></a>
### `aux:envelope-row` · boxed

Risk comparisons at one selected lag

Statement: [L3837–3845](../paper/main.tex#L3837). Argument or source context: [L3847–3874](../paper/main.tex#L3847).

[`LastIterate.Manuscript.aux_envelope_row`](../LastIterate/Manuscript/AuxiliaryStatements.lean). The mapped declaration gives the stated conjunction; the proof note describes its hypotheses, constituents and quantifier order.

[Proof note](notes/statistical-and-stopping-bridges.txt). Actual v,m,y and envelope/support rows for any selected cell. Both explicit errors are nonnegative and their conditional sum, and each of the three fourth moments, are bounded using the p=2 and p=4 cases.

Proof inputs:

- [`refine:support`](#refine-support) — Row inequalities (ingredient, [L3851–3867](../paper/main.tex#L3851)): Use expected support at the proximal point, then take a weighted average at arbitrary z.
- [`refine:population-rows`](#refine-population-rows) — Actual support rows (ingredient, [L3847–3874](../paper/main.tex#L3847)): The error and moment bounds on selected cells.
- [`refine:local-budget`](#refine-local-budget) — Conditional error cost (ingredient, [L3847–3874](../paper/main.tex#L3847)): Bound the two errors together.
- [`refine:opening-fourths`](#refine-opening-fourths) — Conditional fourth moments (ingredient, [L3847–3874](../paper/main.tex#L3847)): Include the real v,m,y vectors.

<a id="refine-population-rows"></a>
### `refine:population-rows` · clause

Both actual population support rows hold jointly, with explicit nonnegative errors, simultaneously for all positive lags and all feasible comparators. Conditional moments of their errors are separate.

Statement: [L3838–3845](../paper/main.tex#L3838). Argument or source context: [L3837–3874](../paper/main.tex#L3837).

[`LastIterate.Refinement.run_population_rows`](../LastIterate/Refinement/RunRows.lean), [`LastIterate.Refinement.row_errors_nonneg`](../LastIterate/Refinement/RunRows.lean). Both rows and error signs for the actual arbitrary positive-step learner, jointly over every positive lag, with explicit martingale sums and maximal displacement.

[Proof note](notes/refinement-rows.txt). Positive physical stepsize, normalized population risk and feasible domain, actual run and progressively disclosed independent auxiliary randomness. Row errors and signs are explicit; their stopped moments are not part of this clause.

Proof inputs:

- [`refine:support`](#refine-support) — Normalized actual learner (ingredient, [L3852–3865](../paper/main.tex#L3852)): Use the simultaneous supporting inequality with the true conditional mean for the old proximal point and all weighted comparison points.
- [`refine:ramp`](#refine-ramp) — Normalize the lower plane (ingredient, [L3850–3869](../paper/main.tex#L3850)): The finite ramp sum of the true conditional displacement equals the actual lag vector y times the square root of its lag.
- [`refine:upper-row`](#refine-upper-row) — First population inequality (ingredient, [L3852–3859](../paper/main.tex#L3852)): Apply the deterministic half-average inequality to the normalized sample path and use the explicit affine-noise error.
- [`refine:lower-row`](#refine-lower-row) — Second population inequality (ingredient, [L3864–3872](../paper/main.tex#L3864)): Apply the weighted all-comparator lower bound using the actual maximum of lag-window displacement.

<a id="refine-upper-row"></a>
### `refine:upper-row` · proof-ingredient

Uniform Jensen at the first-half average followed by the telescoped motion and the spatially split Moreau penalty gives the actual upper row.

Statement: [L3840–3840](../paper/main.tex#L3840). Argument or source context: [L3852–3859](../paper/main.tex#L3852).

[`LastIterate.Refinement.upper_row`](../LastIterate/Refinement/UpperRow.lean). Tests the starting-state proximal point, then the actual terminal-scale proximal optimizer; no conditional variance bound included.

[Proof note](notes/refinement-rows.txt). The pathwise bound holds for any constrained objective and path with the support and unit-motion properties; apply to the normalized learner.

<a id="refine-lower-row"></a>
### `refine:lower-row` · proof-ingredient

Test the envelope at each iterate and average the support planes; shifting the origins retains the weighted signed noise and the increasing-weight squared-distance telescope.

Statement: [L3841–3842](../paper/main.tex#L3841). Argument or source context: [L3864–3872](../paper/main.tex#L3864).

[`LastIterate.Refinement.lower_row`](../LastIterate/Refinement/LowerRow.lean). Universal feasible comparator, factor 16 in the floor, full origin shift and increasing-weight telescoping bound.

[Proof note](notes/refinement-rows.txt). The pathwise weighted supporting plane holds for any valid displacement bound; specialize to the true running maximum on the realized lag.

<a id="refine-noise-fourth"></a>
### `refine:noise-fourth` · proof-ingredient

The lag-ramp martingale vector has a uniform conditional fourth moment at the time its random lag is selected.

Statement: [L3844–3844](../paper/main.tex#L3844). Argument or source context: [L3844–3850](../paper/main.tex#L3844).

[`LastIterate.Refinement.noise_fourth_at_stop`](../LastIterate/Refinement/NoiseMoment.lean), [`LastIterate.Refinement.noise_fourth_at`](../LastIterate/Refinement/NoiseMoment.lean). True ramp-weighted normalized innovations; the conditional fourth moment is at most 80 at a deterministic reveal date or at a stopping-time-chosen admissible lag.

[Proof note](notes/refinement-fourth.txt). Take the opened interval selection time and any positive integer lag fixed there. The actual scaled learner and disclosed auxiliary history give the source's martingale vector and its dimension-free conditional fourth moment.

Proof inputs:

- [`refine:innovation`](#refine-innovation) — Fourth-moment recursion (ingredient, [L3849–3850](../paper/main.tex#L3849)): The norm-two bound controls quadratic and higher terms after the predictable linear terms cancel.

<a id="refine-opening-fourths"></a>
### `refine:opening-fourths` · proof-ingredient

The fourth moment estimates for fixed physical donor or receiver lags hold locally on the paths where their interval opens; no moment assumption on the complementary histories is needed.

Statement: [L3844–3845](../paper/main.tex#L3844). Argument or source context: [L3847–3874](../paper/main.tex#L3847).

[`LastIterate.Refinement.opening_fourths`](../LastIterate/Refinement/OpeningFourths.lean), [`LastIterate.Refinement.run_row_measurable`](../LastIterate/Refinement/OpeningFourths.lean). The true fourth moments are conditioned locally at the actual reveal date; no required radius estimate outside its opening cell.

[Proof note](notes/refinement-energy.txt). The conditional estimate holds on any designated cell with the stated radius bound, in particular on a predictable interval-opening cell.

Proof inputs:

- [`refine:lag-norm`](#refine-lag-norm) — Original first-half vector (ingredient, [L3844–3845](../paper/main.tex#L3844)): At every opened lag compare the fourth power of the actual displacement vector with the normalized true radius.
- [`refine:noise-fourth`](#refine-noise-fourth) — Opening-time conditional moment (ingredient, [L3847–3850](../paper/main.tex#L3847)): The original bounded centered martingale gives the fourth noise bound at every deterministic reveal date.

<a id="refine-row-fourths"></a>
### `refine:row-fourths` · clause

At a stopping-time selected lag the conditional fourth moments of the original v, m and y are all bounded from the selected radius fourth-moment premise.

Statement: [L3844–3844](../paper/main.tex#L3844). Argument or source context: [L3788–3850](../paper/main.tex#L3788).

[`LastIterate.Refinement.selected_row_fourths`](../LastIterate/Refinement/SelectedRowFourth.lean). True stop-selected normalized rows have fourth moments at most 16L, 80, and 8(80+16L) if the normalized radius fourth moment is at most L.

[Proof note](notes/refinement-pair-moments.txt). Normalize the p=4 hypothesis by the measurable square root of the selected admissible lag at the stopping history. The theorem chooses no deterministic endpoint or post-acceptance subset.

Proof inputs:

- [`refine:lag-norm`](#refine-lag-norm) — Original v vector (ingredient, [L3844–3845](../paper/main.tex#L3844)): The pathwise norm is bounded by twice the normalized radius at the selected lag.
- [`refine:noise-fourth`](#refine-noise-fourth) — Original m and residual (ingredient, [L3844–3850](../paper/main.tex#L3844)): Use the selected fourth moment of the true ramp noise, then y=m−v and the fourth-power norm inequality.

<a id="refine-lag-norm"></a>
### `refine:lag-norm` · proof-ingredient

The norm of the true normalized first-half displacement is at most twice the window diameter divided by the square root of the lag.

Statement: [L3847–3850](../paper/main.tex#L3847). Argument or source context: [L3837–3874](../paper/main.tex#L3837).

[`LastIterate.Refinement.lagVector_diameter`](../LastIterate/Refinement/LagNorms.lean). Exact normalized displacement, first-half average, factor two, and the actual finite supremum.

[Proof note](notes/refinement-pair-moments.txt). Use the precise first-half average, exact finite maximum and positive integer lag of the paper.

<a id="refine-row-variance"></a>
### `refine:row-variance` · proof-ingredient

Both centered scalar noise sums have reveal-conditional second moments at most four times their number of summands times the conditional second moment of the diameter plus initial residual.

Statement: [L3858–3873](../paper/main.tex#L3858). Argument or source context: [L3844–3873](../paper/main.tex#L3844).

[`LastIterate.Refinement.both_row_variances`](../LastIterate/Refinement/RowVariance.lean). The two row noise sums have reveal-time second moments bounded by 4u and 4N times the second moment of the true radius.

[Proof note](notes/refinement-pair-moments.txt). The terminal radius need not be predictable; the proximal anchor need only be known at n−N. Apply the radius premise to the two conditional second-moment inequalities.

<a id="aux-envelope-pairs"></a>
### `aux:envelope-pairs` · boxed

Inner products on predictable grids

Statement: [L3876–3882](../paper/main.tex#L3876). Argument or source context: [L3884–3936](../paper/main.tex#L3884).

[`LastIterate.Refinement.multi_grid_pairs`](../LastIterate/Manuscript/MultiEnergy.lean). Conditional and unconditional pair sum over the entire union of every opened grid, including singleton records; the actual energy proof uses this bound.

[Proof note](notes/statistical-and-stopping-bridges.txt). Full union of all selected lags; actual row products and conditional cancellation, not independence of terminal vectors. Both unconditional and initial-stopped-history bounds count every opened grid, even a singleton.

Proof inputs:

- [`refine:multi-intervals`](#refine-multi-intervals) — Full selected lag union (construction, [L3884–3891](../paper/main.tex#L3884)): All lags including singleton records are predictable and separated.
- [`refine:pairs`](#refine-pairs) — Predictable pair bound (ingredient, [L3884–3936](../paper/main.tex#L3884)): The conditional cancellation of actual original pair products.
- [`refine:population-rows`](#refine-population-rows) — Two support rows (ingredient, [L3884–3936](../paper/main.tex#L3884)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:local-budget`](#refine-local-budget) — Two support rows (ingredient, [L3884–3936](../paper/main.tex#L3884)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="refine-pairs"></a>
### `refine:pairs` · proof-ingredient

Conditional sum of original absolute cross-products over all started pairs is at most a constant times the maximum number of started lags; no filtering by eventual acceptance.

Statement: [L3877–3935](../paper/main.tex#L3877). Argument or source context: [L3796–3935](../paper/main.tex#L3796).

[`LastIterate.Refinement.run_original_pairs`](../LastIterate/Refinement/RunPairs.lean). No postulated rows, error moments or pair bounds. The moment of the actual radius at grid opening is the p=2 instance of the manuscript hypothesis. Includes every later-rejected comparison.

[Proof note](notes/refinement-pair-moments.txt). Use the actual started grids and their pathwise separation/cap, initial stopping history and the p=2 reveal-time radius premise. For the displayed C1 sqrt(2N) bound take K=2 C1²; the conditional pair bound is 200(81+13K) times the cap.

Proof inputs:

- [`refine:noise-fourth`](#refine-noise-fourth) — Terminal remainder (ingredient, [L3927–3932](../paper/main.tex#L3927)): At each selected lag bound the product of the remaining displacement and the normalized noise by their moments.
- [`refine:population-rows`](#refine-population-rows) — The two rows at a common point (ingredient, [L3885–3890](../paper/main.tex#L3885)): Test the proved lower population row at the earlier feasible average and then apply the upper population row; controlling the means of the explicit errors is separate.
- [`refine:pair-assembly`](#refine-pair-assembly) — Conditional assembly (ingredient, [L3878–3933](../paper/main.tex#L3878)): The assembly needs the source's separate support-row, error and conditional diameter-moment inputs.
- [`refine:local-budget`](#refine-local-budget) — Moment at each opening (ingredient, [L3927–3932](../paper/main.tex#L3927)): Use the bound for the actual combined row cost on the event of opening, before summing over the random lag count.
- [`refine:replace`](#refine-replace) — Signed sum bound (ingredient, [L3925–3932](../paper/main.tex#L3925)): Only the remaining terminal displacement is bounded by geometric summability and conditional moments.
- [`refine:support`](#refine-support) — Distinct-lag inner products (ingredient, [L3796–3890](../paper/main.tex#L3796)): Apply upper and lower row inequalities derived from the support bound across two lags.
- [`refine:filtration`](#refine-filtration) — Cross-grid cancellation (construction, [L3894–3923](../paper/main.tex#L3894)): Known-at-opening grid inclusion makes the relevant indicators predictable at each martingale time.

<a id="refine-pair-assembly"></a>
### `refine:pair-assembly` · proof-ingredient

Conditional original pair bound from the support rows and reveal-time local cost, including the full terminal product and row errors; not the construction of these inputs.

Statement: [L3878–3935](../paper/main.tex#L3878). Argument or source context: [L3796–3935](../paper/main.tex#L3796).

[`LastIterate.Refinement.GridRecords.conditional_original_pairs`](../LastIterate/Refinement/PairAssembly.lean). Produces the true conditional bound from two support rows and reveal-time norm/error moments. These separate inputs are not proved by the assembly.

[Proof note](notes/refinement-pairs.txt). Scoped conditional implication given the row inequalities and their local conditional charges, not a stand-in for constructing the support rows or proving the boxed energy estimate.

Proof inputs:

- [`refine:cross-rows`](#refine-cross-rows) — All negative cross-products (ingredient, [L3885–3890](../paper/main.tex#L3885)): The two genuine support rows tested at one point control the difference between absolute and signed products.
- [`refine:signed-pairs`](#refine-signed-pairs) — Signed noise sum (ingredient, [L3925–3932](../paper/main.tex#L3925)): Control the noise part of y by the possibly dependent terminal product at every started lag.
- [`refine:self-products`](#refine-self-products) — Residual self term (ingredient, [L3878–3933](../paper/main.tex#L3878)): Subtract the self-products by the pathwise sum of individual squares.
- [`refine:opening-charge`](#refine-opening-charge) — Revealed local costs (ingredient, [L3878–3935](../paper/main.tex#L3878)): Charge the terminal product, square and both support errors at the first reveal of each lag.

<a id="refine-cross-rows"></a>
### `refine:cross-rows` · clause

Testing the later support at the earlier average gives the exact coefficient; the sum of absolute products exceeds the signed sum by at most six times the row error sum.

Statement: [L3885–3890](../paper/main.tex#L3885). Argument or source context: [L3884–3936](../paper/main.tex#L3884).

[`LastIterate.Refinement.distinct_row_test`](../LastIterate/Refinement/DistinctRows.lean), [`LastIterate.Refinement.distinct_rows_absolute`](../LastIterate/Refinement/DistinctRows.lean). Exact original inner product and constant six, conditional on the actual two inequalities for a common loss.

[Proof note](notes/refinement-pairs.txt). The exact cross-lag row coefficient is retained before dropping the nonnegative envelope difference; absolute-value costs are the sum of the two negative-part charges.

Proof inputs:

- [`refine:geometric-weights`](#refine-geometric-weights) — Charge each error a constant number of times (ingredient, [L3890–3890](../paper/main.tex#L3890)): After testing the two rows, sum the nonnegative costs along rows and columns using geometric separation.

<a id="refine-geometric-weights"></a>
### `refine:geometric-weights` · proof-ingredient

The square-root scale ratio is summable in both row and column for any factor-two separated set of positive lags.

Statement: [L3890–3890](../paper/main.tex#L3890). Argument or source context: [L3884–3891](../paper/main.tex#L3884).

[`LastIterate.Refinement.row_weight`](../LastIterate/Refinement/SeparatedLags.lean), [`LastIterate.Refinement.column_weight`](../LastIterate/Refinement/SeparatedLags.lean). Both geometric weight sums bounded by three, including gaps between different grids.

[Proof note](notes/refinement-pairs.txt). Take the finite set of distinct lags from all started grids; no particular value of the common ratio is required besides factor-two separation.

<a id="refine-open-grid"></a>
### `refine:open-grid` · construction

Grid membership is measurable at the left endpoint; the earlier half-grid averages give a predictable vector including ultimately rejected grids.

Statement: [L3892–3909](../paper/main.tex#L3892). Argument or source context: [L3891–3910](../paper/main.tex#L3891).

[`LastIterate.Refinement.GridRecords.started_eq_early`](../LastIterate/Refinement/PredictableGrid.lean), [`LastIterate.Refinement.GridRecords.pastVector_measurable`](../LastIterate/Refinement/PredictableGrid.lean), [`LastIterate.Refinement.GridRecords.pastVector_zero_before`](../LastIterate/Refinement/PredictableGrid.lean). For arbitrary progressively revealed grids and adapted path; selection is at opening, not eventual acceptance.

[Proof note](notes/refinement-matrix.txt). For arbitrary progressively revealed grids and adapted path; selection is at opening, not eventual acceptance.

<a id="refine-cancel"></a>
### `refine:cancel` · proof-ingredient

The weighted noise has zero predictable inner product, including conditionally on the starting stopping history.

Statement: [L3911–3916](../paper/main.tex#L3911). Argument or source context: [L3894–3923](../paper/main.tex#L3894).

[`LastIterate.Refinement.GridRecords.stopped_grid_cancellation`](../LastIterate/Refinement/GridCancellation.lean). True vector conditional expectation at an arbitrary preselection stopping history.

[Proof note](notes/refinement-matrix.txt). True vector conditional expectation at an arbitrary preselection stopping history.

Proof inputs:

- [`refine:open-grid`](#refine-open-grid) — Predictable coefficient (construction, [L3905–3915](../paper/main.tex#L3905)): Use the location of the last term of the earlier average and membership of every opened lag to pull the vector out at each martingale date.

<a id="refine-replace"></a>
### `refine:replace` · clause

Replace the earlier mean by the later start in the signed terminal displacement; do not discard its possibly correlated terminal remainder.

Statement: [L3925–3926](../paper/main.tex#L3925). Argument or source context: [L3891–3926](../paper/main.tex#L3891).

[`LastIterate.Refinement.GridRecords.terminal_signed_replacement`](../LastIterate/Refinement/TerminalReplacement.lean). Actual stopped-history identity for all started earlier lag contributions at a fixed later lag.

[Proof note](notes/refinement-matrix.txt). Actual stopped-history identity for all started earlier lag contributions at a fixed later lag.

Proof inputs:

- [`refine:cancel`](#refine-cancel) — Remove the predictable part (ingredient, [L3922–3926](../paper/main.tex#L3922)): Subtract zero conditional covariance against the earlier-start component, retaining the complete terminal remainder.

<a id="refine-signed-pairs"></a>
### `refine:signed-pairs` · clause

The sum of signed lag-vector/noise products in initial conditional expectation is bounded above by the sum of the remaining terminal products. The factors may be dependent.

Statement: [L3925–3931](../paper/main.tex#L3925). Argument or source context: [L3891–3931](../paper/main.tex#L3891).

[`LastIterate.Refinement.GridRecords.conditional_signed_pairs`](../LastIterate/Refinement/SignedPairs.lean). One-sided signed sum bound needed by the absolute-pair argument; no claim here of an independent terminal term or of a separate reverse one-sided bound.

[Proof note](notes/refinement-pairs.txt). For the explicitly scoped upper inequality: true stopped conditional expectation, normalized noise, and joint terminal residual product. This mapping does not claim a separate lower signed inequality.

Proof inputs:

- [`refine:replace`](#refine-replace) — Predictable part only (ingredient, [L3925–3926](../paper/main.tex#L3925)): Sum the fixed-lag stopped covariance substitution over every deterministic potential lag.
- [`refine:terminal-coefficient`](#refine-terminal-coefficient) — Correlated terminal term (ingredient, [L3927–3930](../paper/main.tex#L3927)): Bound the surviving common terminal vector by the sum of inverse roots of preceding selected lags.

<a id="refine-absolute-signed"></a>
### `refine:absolute-signed` · clause

The absolute value of the signed conditional mean after replacing the predictable part is bounded by the conditional expected terminal product; absolute value stays outside the signed expectation.

Statement: [L3927–3931](../paper/main.tex#L3927). Argument or source context: [L3891–3931](../paper/main.tex#L3891).

[`LastIterate.Refinement.GridRecords.conditional_abs_signed_pairs`](../LastIterate/Refinement/SignedAbsolute.lean). The absolute value of the original signed conditional mean is bounded by the true joint terminal-product charge, without independence or eventual acceptance.

[Proof note](notes/refinement-pair-moments.txt). An arbitrary adapted square-integrable path and all revealed grids suffice. Keep absolute value outside the signed mean and apply the triangle inequality only after conditional replacement.

Proof inputs:

- [`refine:replace`](#refine-replace) — Take absolute value after subtracting zero (ingredient, [L3925–3931](../paper/main.tex#L3925)): The local signed conditional mean is exactly that of the surviving terminal product, without moving absolute value inside the cancellation.
- [`refine:terminal-coefficient`](#refine-terminal-coefficient) — Absolute conditional terminal remainder (ingredient, [L3927–3931](../paper/main.tex#L3927)): For each active later lag bound the absolute terminal product by the geometric coefficient times the two random norms.

<a id="refine-local-budget"></a>
### `refine:local-budget` · proof-ingredient

Bound the full nonnegative local charge, including the true terminal product, squared norm and both explicit errors, by the second conditional moment of the stated radius.

Statement: [L3927–3932](../paper/main.tex#L3927). Argument or source context: [L3788–3932](../paper/main.tex#L3788).

[`LastIterate.Refinement.run_local_cost`](../LastIterate/Refinement/ConditionalCost.lean). For a real learner the local conditional cost is at most 200 times 81 plus 13 times the lag-normalized conditional radius square inside the parentheses; integrability is proved.

[Proof note](notes/refinement-pair-moments.txt). Apply the learner-level local conditional inequality to its normalized constrained objective at an opening date on the opening event; no local error or absolute-pair assumption.

Proof inputs:

- [`refine:lag-norm`](#refine-lag-norm) — Square and mixed costs (ingredient, [L3844–3845](../paper/main.tex#L3844)): Bound the normalized first-half vector in terms of the actual diameter before applying a moment estimate.
- [`refine:noise-fourth`](#refine-noise-fourth) — Noise norm (ingredient, [L3844–3850](../paper/main.tex#L3844)): The uniform fourth moment dominates the quadratic noise terms produced by bounding the mixed products.
- [`refine:row-variance`](#refine-row-variance) — Scalar martingale errors (ingredient, [L3858–3873](../paper/main.tex#L3858)): The proximal-anchor and starting-anchor sums each retain orthogonality and hence pay only their true number of increments.

<a id="refine-terminal-coefficient"></a>
### `refine:terminal-coefficient` · proof-ingredient

The earlier started lags have inverse-root sum at most three divided by the square root of the later lag.

Statement: [L3927–3927](../paper/main.tex#L3927). Argument or source context: [L3925–3931](../paper/main.tex#L3925).

[`LastIterate.Refinement.GridRecords.terminal_coefficient`](../LastIterate/Refinement/PairVectors.lean), [`LastIterate.Refinement.GridRecords.terminal_noise_bound`](../LastIterate/Refinement/PairVectors.lean). Exact sum over earlier live lags and the remaining terminal displacement, norm bound three.

[Proof note](notes/refinement-pairs.txt). A uniform bound three follows for all factor-two separated finite lag sets; the theorem also keeps the actual terminal displacement vector.

<a id="refine-opening-charge"></a>
### `refine:opening-charge` · proof-ingredient

Uniform reveal-time conditional one-lag charges add to at most their cap times the maximum number of started lags, even if the realized count is random.

Statement: [L3932–3932](../paper/main.tex#L3932). Argument or source context: [L3878–3935](../paper/main.tex#L3878).

[`LastIterate.Refinement.GridRecords.stopped_opening_charge`](../LastIterate/Refinement/OpeningCharge.lean). The localized tower and unique first reveal give a conditional sum up to the actual random count of distinct started lags.

[Proof note](notes/refinement-pairs.txt). First-open partition permits the same lag in multiple opened grids. Stopping before the reveal is needed only on its actual opening event.

<a id="refine-self-products"></a>
### `refine:self-products` · proof-ingredient

Negative earlier self-products are bounded pathwise by half the sum of squared norms.

Statement: [L3933–3933](../paper/main.tex#L3933). Argument or source context: [L3933–3933](../paper/main.tex#L3933).

[`LastIterate.Refinement.pair_self_lower`](../LastIterate/Refinement/PairVectors.lean). The exact half-square bound follows from the nonnegative squared norm of the sum of the untruncated vectors.

[Proof note](notes/refinement-pairs.txt). Expand the squared norm of the sum of all individual lag vectors; every distinct earlier-later pair is counted exactly once.

<a id="refine-charge-records"></a>
### `refine:charge-records` · construction

One derived positive-lag record per interval top and one per true neighboring receiver; ordered intervals give an exact disjoint sum for either payload.

Statement: [L3935–3935](../paper/main.tex#L3935). Argument or source context: [L3779–3935](../paper/main.tex#L3779).

[`LastIterate.Refinement.IntervalRecords.sum_derived`](../LastIterate/Refinement/ChargeRecords.lean), [`LastIterate.Refinement.IntervalRecords.child_live`](../LastIterate/Refinement/ChargeRecords.lean), [`LastIterate.Refinement.IntervalRecords.top_count`](../LastIterate/Refinement/ChargeRecords.lean). Every payload lies inside its source interval. Actual ordered disjointness proves the disjoint sum; later acceptance is never used.

[Proof note](notes/refinement-energy.txt). The proved reusable measurable record constructor specializes to singleton upper lags and adjacent receivers, preserving records of rejected intervals.

<a id="example-boundary"></a>
### `example:boundary` · example

A touching convex lower approximation without slope control may move away from a minimizer at the boundary.

Statement: [L3945–3948](../paper/main.tex#L3945). Argument or source context: [L3959–3972](../paper/main.tex#L3959).

[`LastIterate.BoundaryExample.unique_step`](../LastIterate/BoundaryExample.lean), [`LastIterate.BoundaryExample.expected_terminal_excess`](../LastIterate/BoundaryExample.lean), [`LastIterate.BoundaryExample.lower_model_fails`](../LastIterate/BoundaryExample.lean), [`LastIterate.BoundaryExample.no_uniform_rate`](../LastIterate/BoundaryExample.lean). Actual touching convex minorant and its unique updates on the interval, over the singleton sample law. At n=k² the excess is exactly 1−1/k.

[Proof note](notes/boundary-example.txt). On the interval and with the supplied initial state, true unique minimizers give the stated boundary path and exact terminal excess at n=k². Touching alone does not imply the required lower cone.

<a id="aux-boundary-example"></a>
### `aux:boundary-example` · boxed

Failure without the lower approximation bound

Statement: [L3950–3956](../paper/main.tex#L3950). Argument or source context: [L3958–3973](../paper/main.tex#L3958).

[`LastIterate.Manuscript.aux_boundary_example`](../LastIterate/Manuscript/ExplicitBoundaryDrift.lean). One deterministic instance per k, all update and loss properties and the terminal excess for that same path, plus failure of the uniform canonical-step rate.

[Proof note](notes/explicit-compound.txt). One deterministic instance per k, all update and loss properties and the terminal excess for that same path, plus failure of the uniform canonical-step rate.

Proof inputs:

- [`example:boundary`](#example-boundary) — Concrete counterexample (ingredient, [L3958–3973](../paper/main.tex#L3958)): Unique touching-minorant update and terminal excess.

<a id="prop-squared-last"></a>
### `prop:squared-last` · boxed

Last-iterate risk for bounded scalar regression

Statement: [L3977–3996](../paper/main.tex#L3977). Argument or source context: [L3997–4049](../paper/main.tex#L3997).

[`LastIterate.Regression.squared_last`](../LastIterate/Regression/Complete.lean). Both projected SGD with the actual sample derivative and exact proximal point, true supremum over all laws on the square and infimum over every positive constant step. Fixed and tuned assertions share simultaneous numerical comparison constants.

[Proof note](notes/bounded-regression.txt). All admissible laws and all strictly positive steps enter the same sup and inf, with no swap of quantifiers. The actual algorithms and their two witness laws are realized. A single pair of constants works for both comparisons and both choices of method.

Proof inputs:

- [`main:expected`](#main-expected) — Regression upper bound (ingredient, [L3999–4004](../paper/main.tex#L3999)): Specialize mean theorem to one dimension with bounded range and Lipschitz constant two.
- [`sq:small`](#sq-small) — Slow progress witness (ingredient, [L4007–4019](../paper/main.tex#L4007)): Choose a deterministic constant feature small enough that both explicit and implicit output stay far from zero.
- [`sq:noise`](#sq-noise) — Noise floor witness (ingredient, [L4022–4049](../paper/main.tex#L4022)): Use fair labels for unit feature, analyze the linear recursion or the saturated explicit projection, then combine witnesses.

<a id="sq-small"></a>
### `sq:small` · proof-ingredient

Constant feature of small size, deterministic zero label: distance cannot decay rapidly.

Statement: [L4007–4012](../paper/main.tex#L4007). Argument or source context: [L4007–4019](../paper/main.tex#L4007).

[`LastIterate.Regression.slow_witness`](../LastIterate/Regression/Slow.lean), [`LastIterate.Regression.slow_iterate`](../LastIterate/Regression/Slow.lean). The genuine iid deterministic observation with squared feature min(1,1/(2n eta)) and label zero gives a last-iterate lower bound for each method, not only its abstract recurrence.

[Proof note](notes/bounded-regression.txt). At a²=min(1,1/(2n eta)) and label zero both prescribed recurrences remain feasible. The true Dirac loss and Bernoulli inequality give the coefficient 1/16 against min(1,1/(n eta)).

<a id="sq-noise"></a>
### `sq:noise` · proof-ingredient

Fair signs create an explicit variance floor; implicit effective step and large-step projected explicit case differ.

Statement: [L4022–4029](../paper/main.tex#L4022). Argument or source context: [L4022–4049](../paper/main.tex#L4022).

[`LastIterate.Regression.noise_witness`](../LastIterate/Regression/Noise.lean), [`LastIterate.Regression.second_formula`](../LastIterate/Regression/Noise.lean), [`LastIterate.Regression.noise_step`](../LastIterate/Regression/Noise.lean). The exact symmetric two-point law on the sample square generates the stated variance recursion, including projected saturation for explicit steps larger than one.

[Proof note](notes/bounded-regression.txt). Under the fair-sign law the exact second-moment recursion uses alpha=eta or eta/(1+eta). For explicit eta>1 the true projection equals the last sign, giving excess one half rather than extrapolating the small-step recursion.

<a id="sq-rescaled"></a>
### `sq:rescaled` · alternative

In dimension one the constrained implicit step is projected explicit SGD for the rescaled sample loss. The latter is convex and 2-Lipschitz; the original excess is at most the rescaled excess plus 2 eta.

Statement: [L4054–4063](../paper/main.tex#L4054). Argument or source context: [L4054–4063](../paper/main.tex#L4054).

[`LastIterate.Regression.implicit_as_explicit`](../LastIterate/Regression/Rescaled.lean), [`LastIterate.Regression.rescaled_deriv`](../LastIterate/Regression/Rescaled.lean), [`LastIterate.Regression.rescaled_regular`](../LastIterate/Regression/Rescaled.lean), [`LastIterate.Regression.rescaled_excess`](../LastIterate/Regression/Rescaled.lean). Actual derivative, constrained update identity and uniform 2 eta comparison for population excess under every law on the square. Independent alternative observation, not a step in the displayed proof of squared-last.

[Proof note](notes/bounded-regression.txt). On the original interval, the implicit update is clipping of the explicit derivative for the eta-dependent surrogate. Uniform sample smoothness is not an assumption: its computed convex derivative and on-domain loss bound give the additive evaluation bias 2 eta.

<a id="app-ridge-generalization"></a>
### `app:ridge-generalization` · proof-ingredient

Clipped empirical ridge minimization, with the unit quadratic regularizer and actual iid leave-one-out sample, has expected excess at most 9 over twice n plus two.

Statement: [L4071–4073](../paper/main.tex#L4071). Argument or source context: [L4071–4073](../paper/main.tex#L4071).

[`LastIterate.Regression.Statistical.ridge_upper`](../LastIterate/Regression/RidgeRisk.lean), [`LastIterate.Regression.Statistical.delete_expectation`](../LastIterate/Regression/RidgeRisk.lean). Actual population integral under each law. The test observation is separated by a measure-preserving finite-product equivalence before the leave-one-out stability comparison is integrated.

[Proof note](notes/statistical-comparison.txt). For every law on the stated bounded feature/response square the actual constrained empirical ridge optimum and the independent leave-one-out identity give 9/(2(n+1)) for population excess. This is not a rate for the online last iterate.

<a id="app-statistical-comparison"></a>
### `app:statistical-comparison` · external-comparison

Scalar bounded regression minimax optimum of order 1/n over all measurable learners and all square-supported laws, not the fixed-step rate.

Statement: [L4071–4079](../paper/main.tex#L4071). Argument or source context: [L4071–4079](../paper/main.tex#L4071).

[`LastIterate.Regression.Statistical.statistical_comparison`](../LastIterate/Regression/Statistical.lean). Infimum over all measurable full-sample estimators for any independent seed law, supremum over all laws on the original square, with lower 1/(800n) and upper 9/(2(n+1)) for the manuscript's half-squared loss.

[Proof note](notes/statistical-comparison.txt). The infimum is over arbitrary measurable full-data estimators with any independent seed law; the square, response scaling, positive sample size and order of infimum and supremum are exactly the statistical problem of the text.

Proof inputs:

- [`ext:regression`](#ext-regression) — All-learners scalar comparison (external, [L4071–4079](../paper/main.tex#L4071)): Uses a generalization upper bound and a separate statistical lower bound, not the fixed-step lower bound.

<a id="ext-regression"></a>
### `ext:regression` · external-input

square-koren-levy Corollary 2 and square-shamir Theorem 3 including scales and minimax quantifiers.

Statement: [L4071–4079](../paper/main.tex#L4071). Argument or source context: [L4071–4079](../paper/main.tex#L4071).

[`LastIterate.Regression.Statistical.upper`](../LastIterate/Regression/Statistical.lean), [`LastIterate.Regression.Statistical.lower`](../LastIterate/Regression/Statistical.lean). Only the external specializations actually used, explicitly re-proved: Koren-Levy Corollary 2 with d=B=1 and Shamir Theorem 3 with d=B=1, Y=1/2 and arbitrary independent learner randomness. Not a Lean verification of their higher-dimensional general theorems.

[Proof note](notes/statistical-comparison.txt). Only the exact scalar bounded domain used for the comparison is claimed. Koren-Levy's ridge upper and Shamir's two-law lower are reconstructed with their different estimator quantifiers; the constants are not attributed as general theorems of those papers.

Proof inputs:

- [`app:ridge-generalization`](#app-ridge-generalization) — Regularized ERM upper (ingredient, [L4071–4073](../paper/main.tex#L4071)): The finite sample estimator and its actual holdout risk give the required all-law specialization.
- [`app:rare-regression`](#app-rare-regression) — Testing lower (ingredient, [L4073–4077](../paper/main.tex#L4073)): The common sample and incompatible optimal predictors charge a concrete lower bound even to a randomized procedure.

<a id="app-rare-regression"></a>
### `app:rare-regression` · proof-ingredient

The specialized bounded-response regression pair shares the all-common sample with probability at least one half; its two quadratic excess risks have separated minimizers.

Statement: [L4073–4077](../paper/main.tex#L4073). Argument or source context: [L4073–4077](../paper/main.tex#L4073).

[`LastIterate.Regression.Statistical.exact_gap`](../LastIterate/Regression/StatisticalLaws.lean), [`LastIterate.Regression.Statistical.paired_gap`](../LastIterate/Regression/StatisticalLaws.lean), [`LastIterate.Regression.Statistical.base_sample`](../LastIterate/Regression/StatisticalLaws.lean). The lower-bound pair has response exactly one half, zero feature with probability one minus p and the two distinct optimum predictors one and three fifths.

[Proof note](notes/statistical-comparison.txt). The two rare-observation real square-loss laws give the explicit quadratic gaps at targets 1 and 3/5. Their common all-baseline data produce a law-independent output, including for any estimator with a separate seed.

<a id="sharp-affine"></a>
### `sharp:affine` · unboxed

Actual same-public-input affine hard experiment and the two-law testing lower bounds at the numerical separation.

Statement: [L4085–4107](../paper/main.tex#L4085). Argument or source context: [L4107–4114](../paper/main.tex#L4107).

[`LastIterate.UniverseTesting.performance`](../LastIterate/Lower/UniverseTesting.lean), [`LastIterate.UniverseTesting.admissible`](../LastIterate/Lower/UniverseTesting.lean), [`LastIterate.UniverseTesting.lifted_minimizers`](../LastIterate/Lower/UniverseTesting.lean). Independent sample and seed universes, true lifted iid law and gap, an arbitrary common full estimator. The integrated small-universe infimum itself is unchanged.

[`LastIterate.AffineMinimax.hard_instance`](../LastIterate/Lower/AffineMinimax.lean), [`LastIterate.AffineMinimax.performance_lower`](../LastIterate/Lower/AffineMinimax.lean). The actual common two-law experiment and the per-learner lower bounds at the testing separation; rate calibration and the infimum are separate.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`testing:seeded-law`](#testing-seeded-law) — Exact constituent (ingredient, [L4109–4113](../paper/main.tex#L4109)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="aux-statistical-lower"></a>
### `aux:statistical-lower` · boxed

Statistical lower bounds for all learners

Statement: [L4087–4097](../paper/main.tex#L4087). Argument or source context: [L4099–4115](../paper/main.tex#L4099).

[`LastIterate.AffineMinimax.per_learner_statistical_lower`](../LastIterate/Lower/AffineMinimax.lean). Every full-data randomized learner, with exact numerical lower constants and both mean and all confidence levels; the minimax lower half follows by taking the infimum.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`sharp:affine`](#sharp-affine) — Same affine testing law (ingredient, [L4099–4115](../paper/main.tex#L4099)): Both unrestricted statistical rates from one shared public input.
- [`testing:seeded-law`](#testing-seeded-law) — Exact constituent (ingredient, [L4109–4113](../paper/main.tex#L4109)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`testing:chosen-error`](#testing-chosen-error) — Exact constituent (ingredient, [L4111–4113](../paper/main.tex#L4111)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`testing:separation-rate`](#testing-separation-rate) — Exact constituent (ingredient, [L4111–4114](../paper/main.tex#L4111)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.

<a id="testing-separation-rate"></a>
### `testing:separation-rate` · proof-ingredient

The exact numerical separation bounds the capped sqrt(log(e/delta)/n) rate from below.

Statement: [L4104–4104](../paper/main.tex#L4104). Argument or source context: [L4111–4114](../paper/main.tex#L4111).

[`LastIterate.AffineTesting.separation_rate`](../LastIterate/Lower/AffineTesting.lean). The exact numerical separation bounds the capped sqrt(log(e/delta)/n) rate from below.

[Proof note](notes/proof-route-details.txt). The same calculation fixes the constant after the two-law comparison.

<a id="testing-seeded-law"></a>
### `testing:seeded-law` · proof-ingredient

Two product Bernoulli laws: the maximum test error is bounded below by the Hellinger-affinity expression even with a common independent seed.

Statement: [L4109–4113](../paper/main.tex#L4109). Argument or source context: [L4109–4113](../paper/main.tex#L4109).

[`LastIterate.AffineTesting.seeded_testing`](../LastIterate/Lower/AffineTesting.lean). Two product Bernoulli laws: the maximum test error is bounded below by the Hellinger-affinity expression even with a common independent seed.

[Proof note](notes/proof-route-details.txt). The only required output is a measurable test event on the common experiment, independent of which loss parametrization defines it.

<a id="testing-chosen-error"></a>
### `testing:chosen-error` · proof-ingredient

The prescribed separation produces a testing-error lower bound strictly greater than delta, for every 0<delta<=1/8.

Statement: [L4111–4113](../paper/main.tex#L4111). Argument or source context: [L4111–4113](../paper/main.tex#L4111).

[`LastIterate.AffineTesting.chosen_error_strict`](../LastIterate/Lower/AffineTesting.lean). The prescribed separation produces a testing-error lower bound strictly greater than delta, for every 0<delta<=1/8.

[Proof note](notes/proof-route-details.txt). Uses the numerical separation and logarithm estimate from the paper.

<a id="aux-hinge-statistical-lower"></a>
### `aux:hinge-statistical-lower` · boxed

Statistical lower bounds for hinge-loss learning

Statement: [L4118–4120](../paper/main.tex#L4118). Argument or source context: [L4122–4148](../paper/main.tex#L4122).

[`LastIterate.Manuscript.aux_hinge_statistical_lower`](../LastIterate/Manuscript/AuxiliaryStatements.lean). The mapped declaration gives the stated conjunction; the proof note describes its hypotheses, constituents and quantifier order.

[Proof note](notes/statistical-and-stopping-bridges.txt). Exact two regimes DG<=2 or d>=2, true hinge-instance infima over full learners and the same numerical rates (1/64 and 1/16).

Proof inputs:

- [`sharp:hinge`](#sharp-hinge) — Hinge reductions (ingredient, [L4122–4148](../paper/main.tex#L4122)): Both regimes embed the same affine testing argument.

<a id="sharp-hinge"></a>
### `sharp:hinge` · unboxed

Affine testing embeds into hinge on an interval for DG<=2 or in two dimensions for arbitrary DG.

Statement: [L4118–4124](../paper/main.tex#L4118). Argument or source context: [L4122–4148](../paper/main.tex#L4122).

[`LastIterate.HingeExperiment.sharp_hinge_interval`](../LastIterate/Lower/HingeMinimax.lean), [`LastIterate.HingeExperiment.sharp_hinge_plane`](../LastIterate/Lower/HingeMinimax.lean). The infimum and supremum are restricted to the physical hinge experiment, including unrestricted measurable learners with an independent seed. Separate witnesses for DG<=2 in positive dimension and arbitrary DG in dimension at least two.

[Proof note](notes/sharp-hinge.txt). On the interval the radius is D/2 and the actual signed feature has norm G; DG<=2 ensures no clipping. The translated planar witness uses the exact G/sqrt(2) coefficient. The infima quantify over all law-blind randomized full learners of this hinge class.

Proof inputs:

- [`testing:seeded-law`](#testing-seeded-law) — Testing inside hinge (ingredient, [L4134–4147](../paper/main.tex#L4134)): The hinge experiment embeds the same seeded two-law test in different losses. The affine minimax conclusion itself does not logically imply the hinge result.

<a id="sharp-small"></a>
### `sharp:small` · proof-ingredient

The actual two nonnegative ray instances establish the lower rates, even for a learner defined only on the nonnegative public-input class.

Statement: [L4155–4270](../paper/main.tex#L4155). Argument or source context: [L4155–4270](../paper/main.tex#L4155).

[`LastIterate.Nonnegative.lower`](../LastIterate/Manuscript/NonnegativeSharp.lean). Both lower bounds for the actual nonnegative subclass.

[Proof note](notes/statistical-and-stopping-bridges.txt). The two nonnegative witnesses and actual suprema give the displayed lower bounds with numerical constants 1/16 and 1/40.

Proof inputs:

- [`sharp:ray`](#sharp-ray) — Two witnesses (ingredient, [L4162–4248](../paper/main.tex#L4162)): Deterministic small slope bounds progress; final negative sign run forces motion for every admissible rule.
- [`sharp:clipped`](#sharp-clipped) — Nonnegative adverse witness (ingredient, [L4206–4248](../paper/main.tex#L4206)): The true clipped loss forces the same terminal gain.

<a id="sharp-ray"></a>
### `sharp:ray` · proof-ingredient

The affine ray estimates force the slow displacement bound; an adverse clipped nonnegative loss forces the gain eta G on every reachable state, and the unbounded signed ray gain is available for the averaged-iterate construction.

Statement: [L4162–4189](../paper/main.tex#L4162). Argument or source context: [L4162–4240](../paper/main.tex#L4162).

[`LastIterate.SmallStep.ray_force`](../LastIterate/Lower/SmallStep.lean), [`LastIterate.SmallStep.forced_gain`](../LastIterate/Lower/SmallStep.lean). Arbitrary simultaneous one-step path: test a sufficiently distant comparator and obtain equality when g is minus G. No projected-gradient update assumed.

[`LastIterate.SmallStep.clipped_force`](../LastIterate/Manuscript/NonnegativeRay.lean). Forced gain with a finite comparator at the clipping point.

[Proof note](notes/statistical-and-stopping-bridges.txt). The slow affine comparator and the finite comparator at B=(n+1)eta G both give precisely the needed displacement conclusions; the signed-ray version is also retained for the average.

Proof inputs:

- [`step:hyp`](#step-hyp) — Forced motion (premise, [L4183–4184](../paper/main.tex#L4183)): Use simultaneously all u on an unbounded ray; testing arbitrarily far away forces the slope inequality.

<a id="sharp-clipped"></a>
### `sharp:clipped` · proof-ingredient

Actual clipped adverse sample loss, exact nonnegativity, same population gap on reached states, and forced affine movement from a simultaneous-comparator test.

Statement: [L4206–4248](../paper/main.tex#L4206). Argument or source context: [L4199–4267](../paper/main.tex#L4199).

[`LastIterate.SmallStep.clipped_learning_problem`](../LastIterate/Manuscript/NonnegativeRay.lean), [`LastIterate.SmallStep.clipped_force`](../LastIterate/Manuscript/NonnegativeRay.lean), [`LastIterate.SmallStep.sharp_clipped_embedded`](../LastIterate/Manuscript/NonnegativeRay.lean). The exact clipped loss and its realized equality to the signed-ray excess on the actual trajectory.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`sharp:signed-bridge`](#sharp-signed-bridge) — Exact clipped-to-affine comparison (ingredient, [L4245–4245](../paper/main.tex#L4245)): Transfer the actual trajectory and its excess, not the off-trajectory loss.

<a id="sharp-signed-bridge"></a>
### `sharp:signed-bridge` · proof-ingredient

The clipped loss trajectory satisfies the affine signed comparisons and has precisely the same realized population excess.

Statement: [L4245–4245](../paper/main.tex#L4245). Argument or source context: [L4245–4245](../paper/main.tex#L4245).

[`LastIterate.SmallStep.clipped_steps_to_signed`](../LastIterate/Manuscript/NonnegativeRay.lean), [`LastIterate.SmallStep.clipped_excess_ae`](../LastIterate/Manuscript/NonnegativeRay.lean). The clipped loss trajectory satisfies the affine signed comparisons and has precisely the same realized population excess.

[Proof note](notes/proof-route-details.txt). A finite comparator B forces the adverse step; no assumption about comparisons beyond B or nonnegativity of the auxiliary signed loss is made.

<a id="prop-average-confidence"></a>
### `prop:average-confidence` · boxed

Impossibility of confidence-independent tuning on an unbounded domain

Statement: [L4275–4285](../paper/main.tex#L4275). Argument or source context: [L4287–4323](../paper/main.tex#L4287).

[`LastIterate.ConfidenceScalar.average_confidence`](../LastIterate/Manuscript/AverageConfidence.lean). All adapted one-step trajectories of one law-blind seeded rule, same observation space [-1,1], c=1/32.

[Proof note](notes/statistical-and-stopping-bridges.txt). Public half-line, full observation interval [-1,1], W0=D, common seed and step measurable before the sample, adapted trajectories and simultaneous comparator inequality for all laws with zero optimal. The two exact laws yield c=1/32 and the stated confidence alternatives.

Proof inputs:

- [`avg-conf:slow`](#avg-conf-slow) — Small-step median branch (ingredient, [L4295–4307](../paper/main.tex#L4295)): All old iterates have large risk.
- [`avg-conf:adverse`](#avg-conf-adverse) — Large-step median branch (ingredient, [L4309–4322](../paper/main.tex#L4309)): True independent adverse event.

<a id="avg-conf-slow"></a>
### `avg-conf:slow` · proof-ingredient

Same public half-line learning problem, deterministic small positive slope and median step event force all old iterates above D/2.

Statement: [L4295–4307](../paper/main.tex#L4295). Argument or source context: [L4287–4308](../paper/main.tex#L4287).

[`LastIterate.ConfidenceScalar.slow_ray_path`](../LastIterate/Manuscript/ConfidenceScalar.lean), [`LastIterate.ConfidenceScalar.average_ge`](../LastIterate/Manuscript/ConfidenceScalar.lean). Exact deterministic path and old-iterate average lower bound.

[Proof note](notes/statistical-and-stopping-bridges.txt). The deterministic comparator bound and arithmetic average lower bound are proved for arbitrary realized constant eta and simultaneous one-step inequalities.

Proof inputs:

- [`sharp:ray`](#sharp-ray) — Slow ray step (ingredient, [L4289–4307](../paper/main.tex#L4289)): Distant comparator prevents too much backward motion.

<a id="avg-conf-adverse"></a>
### `avg-conf:adverse` · proof-ingredient

The same public input, biased observation law and independent adverse prefix force the exact affine motion and the claimed averaged excess.

Statement: [L4309–4322](../paper/main.tex#L4309). Argument or source context: [L4309–4322](../paper/main.tex#L4309).

[`LastIterate.ConfidenceScalar.negative_ray_prefix`](../LastIterate/Manuscript/ConfidenceScalar.lean), [`LastIterate.ConfidenceScalar.arithmetic_average`](../LastIterate/Manuscript/ConfidenceScalar.lean), [`LastIterate.ConfidenceScalar.seeded_adverse`](../LastIterate/Manuscript/ConfidenceScalar.lean). Exact displacement and prefix event, independent of step.

[Proof note](notes/statistical-and-stopping-bridges.txt). Actual independent seeded product probability, exact negative-slope movement, and the n old-iterate arithmetic average; no terminal iterate is inserted.

<a id="prop-constant-confidence"></a>
### `prop:constant-confidence` · boxed

The cost of confidence-independent constant stepsizes

Statement: [L4336–4359](../paper/main.tex#L4336). Argument or source context: [L4361–4438](../paper/main.tex#L4361).

[`LastIterate.ConstantConfidence.constant_confidence_cost`](../LastIterate/Manuscript/ConstantMain.lean). Actual infimum over public-input step laws for both actual algorithms, eventual uniform two-sided comparisons.

[Proof note](notes/statistical-and-stopping-bridges.txt). Uniform cost is an infimum over step laws indexed only by the public problem; covers both method predicates, every adapted path and every admissible supporting slope, all bounded instances, both confidence ranges, with one upper constant per d and numerical lower constant 1/128.

Proof inputs:

- [`constant-conf:upper`](#constant-conf-upper) — Uniform upper policy (ingredient, [L4362–4393](../paper/main.tex#L4362)): Two actual confidence-independent calibrations.
- [`constant-conf:lower`](#constant-conf-lower) — Arbitrary positive step law (ingredient, [L4395–4434](../paper/main.tex#L4395)): Actual median split on a common interval.
- [`constant-conf:grids`](#constant-conf-grids) — Both choices of k (ingredient, [L4435–4438](../paper/main.tex#L4435)): Confidence parameters really lie in each range.

<a id="constant-conf-upper"></a>
### `constant-conf:upper` · proof-ingredient

Actual bounded-class uniform guarantee for either method, with the two confidence-independent deterministic step calibrations and the deterministic 2DG cap.

Statement: [L4362–4393](../paper/main.tex#L4362). Argument or source context: [L4361–4393](../paper/main.tex#L4361).

[`LastIterate.ConstantConfidence.fixed_bounded_probability`](../LastIterate/Manuscript/ConstantPolicy.lean). Uniform bound over all admissible supporting selections for the deterministic policy.

[`LastIterate.ConstantConfidence.polynomial_calibration`](../LastIterate/Manuscript/ConstantRates.lean), [`LastIterate.ConstantConfidence.full_calibration`](../LastIterate/Manuscript/ConstantRates.lean). Both exact step choices and log-region arithmetic.

[Proof note](notes/statistical-and-stopping-bridges.txt). The main PAC applied to the same fixed-law trajectory plus the deterministic diameter cap. Both deterministic step choices are realized by public policies.

Proof inputs:

- [`main:pac`](#main-pac) — Main PAC with bounded cap (ingredient, [L4362–4393](../paper/main.tex#L4362)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="constant-conf-lower"></a>
### `constant-conf:lower` · proof-ingredient

Same bounded public interval experiment and arbitrary positive step law, embedded in every dimension; actual affine projected and sample proximal updates and two law choices at the median.

Statement: [L4395–4434](../paper/main.tex#L4395). Argument or source context: [L4395–4434](../paper/main.tex#L4395).

[`LastIterate.ConstantConfidence.policy_lower_at_k`](../LastIterate/Manuscript/ConstantEmbedding.lean), [`LastIterate.ConstantConfidence.affineRun_actual`](../LastIterate/Manuscript/ConstantEmbedding.lean). Actual embedded experiment for both methods; any public-input step law.

[`LastIterate.ConfidenceScalar.bounded_lower_at_k`](../LastIterate/Manuscript/BoundedWitness.lean). Same median split and exact two observation laws/strict probability events.

[Proof note](notes/statistical-and-stopping-bridges.txt). Any positive step distribution is realized by an actual seed on the common interval; both methods have the clipped affine update and the same two hidden law choices. Strict tail event rules out any smaller uniform factor.

<a id="constant-conf-grids"></a>
### `constant-conf:grids` · proof-ingredient

Exact two integer choices of k, both confidence levels in the required range, with comparison to log(n)^(1/4) and n^(1/6).

Statement: [L4435–4438](../paper/main.tex#L4435). Argument or source context: [L4395–4438](../paper/main.tex#L4395).

[`LastIterate.ConstantConfidence.polynomial_grid`](../LastIterate/Manuscript/ConstantRates.lean), [`LastIterate.ConstantConfidence.full_grid`](../LastIterate/Manuscript/ConstantRates.lean). Exact floors and both confidence levels, no asymptotic assumption left unproved.

[Proof note](notes/statistical-and-stopping-bridges.txt). The two literal floors are selected as in the manuscript. The two confidence alternatives are in the respective ranges and the root comparisons give the eventual rate.

<a id="spectral-cut"></a>
### `spectral:cut` · boxed

Expected change in the Moreau envelope on a fixed time interval

Statement: [L4472–4481](../paper/main.tex#L4472). Argument or source context: [L4485–4556](../paper/main.tex#L4485).

[`LastIterate.Spectral.spectral_cut`](../LastIterate/Spectral/Stopped.lean). The conditional signed Moreau-envelope difference obeys the exact profile for a stopping time and two positive history-measurable lengths, arbitrary closed convex feasible domain and every admissible update.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`spectral:ball-reduction`](#spectral-ball-reduction) — Actual compact-domain reduction (ingredient, [L4488–4505](../paper/main.tex#L4488)): The actual fixed-date proof now calls ball_reduction, completes the restarted normalized run, applies the cut there and restores the conditional difference.
- [`spectral:cancel`](#spectral-cancel) — Final combination (assembly, [L4547–4555](../paper/main.tex#L4547)): Combine the signed first segment with the restarted preliminary cut, then restore the step units.
- [`spectral:transfer`](#spectral-transfer) — Pay the intermediate severity (ingredient, [L4544–4551](../paper/main.tex#L4544)): Supply the actual finite-run residual forecast for every member of the signed prefix.
- [`spectral:random-lag`](#spectral-random-lag) — Selected history (ingredient, [L4488–4504](../paper/main.tex#L4488)): Apply the fixed-date bound on all countably many start and lag cells without any prefactor.
- [`trajectory:motion`](#trajectory-motion) — Local reduction (ingredient, [L4489–4504](../paper/main.tex#L4489)): A deterministic radius bounds all states over the interval; restrict the process history by history.
- [`spectral:fixed-cut`](#spectral-fixed-cut) — Exact constituent (ingredient, [L4485–4556](../paper/main.tex#L4485)): This proved clause is used in the indicated enclosing proof; the separate final aliases need not be invoked.
- [`spectral:signed-sum`](#spectral-signed-sum) — Remove severity term (ingredient, [L4537–4555](../paper/main.tex#L4537)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`spectral:preliminary`](#spectral-preliminary) — Entry-cost estimate (ingredient, [L4537–4555](../paper/main.tex#L4537)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`prob:cell-pasting`](#prob-cell-pasting) — Reassemble the selected histories (ingredient, [L4488–4491](../paper/main.tex#L4488)): The signed gap is integrable and is selected on the actual stopped history cells.

<a id="spectral-fixed-cut"></a>
### `spectral:fixed-cut` · proof-ingredient

Fixed-calendar-date interval cut with arbitrary positive lengths, the same envelope difference and dimension-sensitive profile.

Statement: [L4472–4481](../paper/main.tex#L4472). Argument or source context: [L4485–4556](../paper/main.tex#L4485).

[`LastIterate.Spectral.spectral_fixed`](../LastIterate/Spectral/Fixed.lean). Fixed-calendar-date interval cut with arbitrary positive lengths, the same envelope difference and dimension-sensitive profile.

[Proof note](notes/proof-route-details.txt). The proof uses iid padding, the compact restarted window, a normalized prefix completion, and restoration of the conditional expectation.

Proof inputs:

- [`spectral:complete-window`](#spectral-complete-window) — Complete and normalize (ingredient, [L4505–4505](../paper/main.tex#L4505)): Apply the actual adapted compact restart with its deterministic prefix before the cancellation.
- [`spectral:ball-reduction`](#spectral-ball-reduction) — Restrict and restore (ingredient, [L4488–4504](../paper/main.tex#L4488)): The fixed-date interval proof uses the actual padded-ball reduction.

<a id="spectral-ball-reduction"></a>
### `spectral:ball-reduction` · alternative

The actual compact-ball restart on iid padded observations, normalization, prefix completion and conditional restoration.

Statement: [L4488–4505](../paper/main.tex#L4488). Argument or source context: [L4488–4505](../paper/main.tex#L4488).

[`LastIterate.Spectral.Ball.ball_reduction`](../LastIterate/Spectral/BallReduction.lean). Actual padded restricted-ball restart and normalization, conditional restoration on the starting event; directly used by spectral_fixed.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`spectral:ball-restart`](#spectral-ball-restart) — Actual restarted learner (construction, [L4491–4504](../paper/main.tex#L4491)): Use the history-measurable restart on the selected ball; the complement takes full sample proximal updates.
- [`spectral:ball-conditional`](#spectral-ball-conditional) — Original conditional signed difference (ingredient, [L4491–4504](../paper/main.tex#L4491)): The normalized loss evaluation agrees after integrating on the history cell.
- [`spectral:ball-units`](#spectral-ball-units) — True normalized experiments (construction, [L4502–4504](../paper/main.tex#L4502)): Construct the actual diameter-two run with scaled loss and step.
- [`spectral:iid-padding`](#spectral-iid-padding) — Extra dates if needed (construction, [L4491–4504](../paper/main.tex#L4491)): The appended sample-proximal experiment reaches the full virtual horizon.

<a id="spectral-random-lag"></a>
### `spectral:random-lag` · proof-ingredient

Pass to a stopping date and two possibly unbounded history-selected smoothing indices without assuming integrability of the selected lag.

Statement: [L4488–4489](../paper/main.tex#L4488). Argument or source context: [L4474–4504](../paper/main.tex#L4474).

[`LastIterate.Spectral.stopped_from_fixed`](../LastIterate/Spectral/Stopped.lean). The selected signed difference is integrable by the pathwise bound 3 eta h, uniformly in the lag; stopping-cell localization introduces no factor.

[Proof note](notes/spectral-cut.txt). The selected signed difference is integrable by the pathwise bound 3 eta h, uniformly in the lag; stopping-cell localization introduces no factor.

<a id="spectral-ball-values"></a>
### `spectral:ball-values` · proof-ingredient

On each starting-history ball the old states and the true proximal minimizers at all admissible smoothing parameters lie in the enlarged compact domain.

Statement: [L4490–4502](../paper/main.tex#L4490). Argument or source context: [L4488–4502](../paper/main.tex#L4488).

[`LastIterate.Spectral.Ball.restricted_values`](../LastIterate/Spectral/BallEnvelope.lean), [`LastIterate.Spectral.Ball.prox_travel`](../LastIterate/Spectral/BallEnvelope.lean). True full-domain minimizers stay feasible for the restricted comparison, from the proximal support and Lipschitz sample data.

[Proof note](notes/spectral-ball.txt). On each starting-history ball the old states and the true proximal minimizers at all admissible smoothing parameters lie in the enlarged compact domain.

<a id="spectral-ball-restart"></a>
### `spectral:ball-restart` · construction

On the event follow the original shifted learner, and on its complement start at a feasible anchor and use exact sample proximal updates.

Statement: [L4491–4502](../paper/main.tex#L4491). Argument or source context: [L4490–4502](../paper/main.tex#L4490).

[`LastIterate.Spectral.Ball.restart_on_ball`](../LastIterate/Spectral/BallRestart.lean), [`LastIterate.Spectral.Ball.empty_event_of_empty_domain`](../LastIterate/Spectral/BallRestart.lean). All future path comparisons are preserved; the alternative branch is a measurable exact proximal kernel. No claim of deterministic initialization at the shifted date.

[Proof note](notes/spectral-ball.txt). On the event follow the original shifted learner, and on its complement start at a feasible anchor and use exact sample proximal updates.

<a id="spectral-ball-conditional"></a>
### `spectral:ball-conditional` · proof-ingredient

Identify the conditional signed envelope difference on the predictable ball and exhaust the space over integer radii.

Statement: [L4501–4504](../paper/main.tex#L4501). Argument or source context: [L4490–4504](../paper/main.tex#L4490).

[`LastIterate.Spectral.Ball.conditional_units`](../LastIterate/Spectral/BallConditional.lean), [`LastIterate.Spectral.Ball.exhaust_radii`](../LastIterate/Spectral/BallConditional.lean). Conditional equality on the old measurable event uses conditional expectations of indicators and integrability of the true signed difference.

[Proof note](notes/spectral-ball.txt). Identify the conditional signed envelope difference on the predictable ball and exhaust the space over integer radii.

Proof inputs:

- [`spectral:ball-values`](#spectral-ball-values) — Equality on the history cell (ingredient, [L4501–4504](../paper/main.tex#L4501)): The original proximal minimizer remains feasible in the ball.
- [`spectral:ball-units`](#spectral-ball-units) — Exact units under conditional expectation (ingredient, [L4502–4504](../paper/main.tex#L4502)): The same spatial factor rescales both actual envelope values.

<a id="spectral-ball-units"></a>
### `spectral:ball-units` · proof-ingredient

Scaling position, risk and stepsize by one common positive spatial factor gives a compact diameter-two feasible domain, unchanged Lipschitz constant and exact proportional Moreau values.

Statement: [L4502–4503](../paper/main.tex#L4502). Argument or source context: [L4490–4503](../paper/main.tex#L4490).

[`LastIterate.Spectral.Ball.normalized_ball`](../LastIterate/Spectral/BallUnits.lean), [`LastIterate.Spectral.Ball.loss_units`](../LastIterate/Spectral/BallUnits.lean), [`LastIterate.Spectral.Ball.scale_steps`](../LastIterate/Spectral/BallUnits.lean), [`LastIterate.Spectral.Ball.restored_value`](../LastIterate/Spectral/BallUnits.lean), [`LastIterate.Spectral.Ball.risk_units`](../LastIterate/Spectral/BallUnits.lean). Uncentered sample losses are rescaled, and their actual integral is the rescaled objective; both individual envelope values restore in original units.

[Proof note](notes/spectral-ball.txt). Scaling position, risk and stepsize by one common positive spatial factor gives a compact diameter-two feasible domain, unchanged Lipschitz constant and exact proportional Moreau values.

<a id="spectral-conditional-pullback"></a>
### `spectral:conditional-pullback` · proof-ingredient

Return the padded conditional inequality to the original learner law at the original prefix.

Statement: [L4502–4504](../paper/main.tex#L4502). Argument or source context: [L4487–4504](../paper/main.tex#L4487).

[`LastIterate.Spectral.Padding.cond_le_of_product`](../LastIterate/Spectral/PaddingIndep.lean). No equality of different conditional versions is assumed; the conditional expectation commutes with first-coordinate pullback almost surely.

[Proof note](notes/spectral-cut.txt). No equality of different conditional versions is assumed; the conditional expectation commutes with first-coordinate pullback almost surely.

<a id="spectral-complete-window"></a>
### `spectral:complete-window` · proof-ingredient

The actual compact restarted window completed with the original deterministic-start prefix lying in the ball almost surely.

Statement: [L4505–4505](../paper/main.tex#L4505). Argument or source context: [L4505–4505](../paper/main.tex#L4505).

[`LastIterate.Spectral.Ball.complete_window`](../LastIterate/Spectral/BallComplete.lean). The actual compact restarted window completed with the original deterministic-start prefix lying in the ball almost surely.

[Proof note](notes/proof-route-details.txt). The normalized run has the same iid samples and history through its virtual horizon; the prefix completion is adapted and obeys the one-step inequality.

<a id="spectral-iid-padding"></a>
### `spectral:iid-padding` · proof-ingredient

Extend the genuine finite learner by independent observations and full sample-prox updates without changing the old history.

Statement: [L4538–4538](../paper/main.tex#L4538). Argument or source context: [L4491–4504](../paper/main.tex#L4491).

[`LastIterate.Spectral.Padding.exists_extension`](../LastIterate/Spectral/Padding.lean). The product preserves old states and sample fields pointwise and has the same seed pulled back along the first coordinate.

[Proof note](notes/spectral-cut.txt). The product preserves old states and sample fields pointwise and has the same seed pulled back along the first coordinate.

<a id="spectral-transfer"></a>
### `spectral:transfer` · proof-ingredient

The later severity conditional at lag v is bounded by a universal constant times one plus the severity at v.

Statement: [L4539–4540](../paper/main.tex#L4539). Argument or source context: [L4537–4541](../paper/main.tex#L4537).

[`LastIterate.Spectral.transfer_original`](../LastIterate/Spectral/Fixed.lean). A virtual terminal beyond the original data is handled by genuine product extension and conditional pullback.

[Proof note](notes/spectral-cut.txt). A virtual terminal beyond the original data is handled by genuine product extension and conditional pullback.

Proof inputs:

- [`spectral:iid-padding`](#spectral-iid-padding) — Beyond the finite observation horizon (construction, [L4538–4540](../paper/main.tex#L4538)): Build a real extension by independent samples and full sample proximal updates matching all old iterates.
- [`spectral:conditional-pullback`](#spectral-conditional-pullback) — Preservation under extension (ingredient, [L4538–4540](../paper/main.tex#L4538)): Transfer the actual conditional expectation comparison back to the original law on the unchanged prefix.
- [`orbit:diss-fixed`](#orbit-diss-fixed) — Residual at a later lag (ingredient, [L4539–4541](../paper/main.tex#L4539)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="spectral-split"></a>
### `spectral:split` · proof-ingredient

Floor at k exp(-B); the harmonic mass of the first segment belongs to [B,B+3].

Statement: [L4541–4546](../paper/main.tex#L4541). Argument or source context: [L4541–4546](../paper/main.tex#L4541).

[`LastIterate.Spectral.split_geometry`](../LastIterate/Spectral/Split.lean), [`LastIterate.Spectral.short_span`](../LastIterate/Spectral/Split.lean), [`LastIterate.Spectral.large_span`](../LastIterate/Spectral/Split.lean). Small log spans retain a multiplicative profile bound; the large branch has j at least twice l.

[Proof note](notes/spectral-cut.txt). Small log spans retain a multiplicative profile bound; the large branch has j at least twice l.

<a id="spectral-cancel"></a>
### `spectral:cancel` · proof-ingredient

Project both segments to the original prefix and absorb the intermediate conditional severity with its negative coefficient.

Statement: [L4547–4553](../paper/main.tex#L4547). Argument or source context: [L4537–4555](../paper/main.tex#L4537).

[`LastIterate.Spectral.fixed_from_transfer`](../LastIterate/Spectral/Cancellation.lean). All individual signed coefficients are preserved until the geometric split pays the entry term; the transfer hypothesis of this assembly lemma is separately discharged for the actual law.

[Proof note](notes/spectral-cut.txt). All individual signed coefficients are preserved until the geometric split pays the entry term; the transfer hypothesis of this assembly lemma is separately discharged for the actual law.

Proof inputs:

- [`spectral:split`](#spectral-split) — Intermediate lag (ingredient, [L4541–4551](../paper/main.tex#L4541)): The logarithmic loss before j has enough signed harmonic mass to absorb the entry cost.
- [`spectral:signed-sum`](#spectral-signed-sum) — First segment (ingredient, [L4547–4549](../paper/main.tex#L4547)): Keep all negative conditional severities until they can be compared to the common later severity.
- [`spectral:preliminary`](#spectral-preliminary) — Second segment (ingredient, [L4549–4551](../paper/main.tex#L4549)): Restart the genuine preliminary cut at j and apply the tower rule to its entry cost.

<a id="spectral-global"></a>
### `spectral:global` · boxed

Dependence on dimension and horizon

Statement: [L4558–4567](../paper/main.tex#L4558). Argument or source context: [L4569–4580](../paper/main.tex#L4569).

[`LastIterate.Spectral.spectral_global`](../LastIterate/Spectral/Global.lean). Actual terminal population excess on every adapted finite one-step trajectory in the original units. The minimum includes both exact factors and the pathwise cap; the corollary's prescribed step uses the same universal bound constant.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`main:expected`](#main-expected) — Dimension term (ingredient, [L4577–4578](../paper/main.tex#L4577)): Intersect the interval estimate with the sharper unrestricted mean theorem.
- [`trajectory:cap`](#trajectory-cap) — Pathwise term (ingredient, [L4577–4579](../paper/main.tex#L4577)): Use terminal distance bound and Lipschitzness for the other side of the minimum.
- [`spectral:fixed-cut`](#spectral-fixed-cut) — Horizon term (ingredient, [L4569–4576](../paper/main.tex#L4569)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="spectral-drift"></a>
### `spectral:drift` · proof-ingredient

Decreasing-horizon Moreau potential: retain negative residual contribution in one-step conditional drift.

Statement: [L4584–4591](../paper/main.tex#L4584). Argument or source context: [L4596–4606](../paper/main.tex#L4596).

[`LastIterate.Refinement.conditional_signed_drift`](../LastIterate/Refinement/SignedDrift.lean). Full one-step conditional inequality in the actual finite sample run; dividing by eta gives the unit-coordinate display. Does not assert the telescoped or stopped interval bound.

[Proof note](notes/signed-moreau.txt). Put the old date i=s+k-v, take integer v at least two, and divide the original-unit formula by eta. This gives exactly the conditional drift and the signed squared residual of the manuscript, without a diameter bound.

Proof inputs:

- [`step:hyp`](#step-hyp) — One-step envelope drift (premise, [L4596–4604](../paper/main.tex#L4596)): Test at current proximal envelope minimizer and take conditional expectation; use its support for the negative term.

<a id="aux-envelope-drift"></a>
### `aux:envelope-drift` · boxed

One-step drift of the shrinking envelope

Statement: [L4585–4593](../paper/main.tex#L4585). Argument or source context: [L4595–4607](../paper/main.tex#L4595).

[`LastIterate.Manuscript.aux_envelope_drift`](../LastIterate/Manuscript/ExplicitBoundaryDrift.lean). All one-step drift inequalities, the signed sum and the harmonic-log bound on the same full-measure event for one objective and window.

[Proof note](notes/explicit-compound.txt). All one-step drift inequalities, the signed sum and the harmonic-log bound on the same full-measure event for one objective and window.

Proof inputs:

- [`spectral:drift`](#spectral-drift) — Signed one-step drift (ingredient, [L4595–4607](../paper/main.tex#L4595)): Keep the negative residual and then sum.
- [`spectral:signed-sum`](#spectral-signed-sum) — Conditional drift sum (ingredient, [L4595–4607](../paper/main.tex#L4595)): Drop only nonnegative residuals.

<a id="spectral-signed-sum"></a>
### `spectral:signed-sum` · proof-ingredient

Conditionally sum the decreasing-horizon drift, preserving each negative residual.

Statement: [L4603–4606](../paper/main.tex#L4603). Argument or source context: [L4583–4606](../paper/main.tex#L4583).

[`LastIterate.Spectral.signed_segment`](../LastIterate/Spectral/DriftSum.lean). Each step is exposed at its actual filtration then projected by the tower law.

[Proof note](notes/spectral-cut.txt). Each step is exposed at its actual filtration then projected by the tower law.

Proof inputs:

- [`spectral:drift`](#spectral-drift) — Signed drift summation (ingredient, [L4589–4606](../paper/main.tex#L4589)): Project the actual one-step inequality back to the prefix without dropping its severity.

<a id="spectral-harmonic"></a>
### `spectral:harmonic` · proof-ingredient

Discard only nonnegative conditional severity and compare the exact descending harmonic sum to the log span.

Statement: [L4604–4606](../paper/main.tex#L4604). Argument or source context: [L4584–4606](../paper/main.tex#L4584).

[`LastIterate.Spectral.elementary_segment`](../LastIterate/Spectral/Elementary.lean). The cost is at most eta times the logarithm, also for very small spans.

[Proof note](notes/spectral-cut.txt). The cost is at most eta times the logarithm, also for very small spans.

Proof inputs:

- [`spectral:signed-sum`](#spectral-signed-sum) — Unsigned control (ingredient, [L4604–4606](../paper/main.tex#L4604)): Use nonnegativity to drop each conditional residual and bound the resulting descending harmonic sum.

<a id="aux-envelope-entry"></a>
### `aux:envelope-entry` · boxed

Conditional envelope estimate with an entry cost

Statement: [L4609–4615](../paper/main.tex#L4609). Argument or source context: [L4617–4662](../paper/main.tex#L4617).

[`LastIterate.Manuscript.aux_envelope_entry`](../LastIterate/Manuscript/AuxiliaryStatements.lean). The mapped declaration gives the stated conjunction; the proof note describes its hypotheses, constituents and quantifier order.

[Proof note](notes/proof-route-details.txt). Read the scope of the mapped declaration(s) together with the proof note for the hypotheses, scaling and constants at this site.

Proof inputs:

- [`spectral:ratio`](#spectral-ratio) — One interval (ingredient, [L4656–4661](../paper/main.tex#L4656)): Control the pre-tuning count and matrix term by one plus the dimension-sensitive profile.
- [`spectral:drift`](#spectral-drift) — Entry cost (ingredient, [L4632–4637](../paper/main.tex#L4632)): Sum drift on initial subinterval; later retain signed term to remove dependence on initial residual.
- [`refine:grid`](#refine-grid) — Unoptimized grid estimate (ingredient, [L4645–4660](../paper/main.tex#L4645)): Use the one-interval estimate before choosing R; the final statement of refine:energy alone does not give this dependence.
- [`spectral:preliminary`](#spectral-preliminary) — Entry-cost estimate (ingredient, [L4617–4662](../paper/main.tex#L4617)): The retained interval and its calibrated profile.
- [`orbit:diss-fixed`](#orbit-diss-fixed) — Single-grid moments (ingredient, [L4626–4631](../paper/main.tex#L4626)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:grid-raw-multi`](#refine-grid-raw-multi) — One retained grid (ingredient, [L4645–4660](../paper/main.tex#L4645)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.
- [`refine:distinct-controller`](#refine-distinct-controller) — Single-interval specialization (ingredient, [L4645–4660](../paper/main.tex#L4645)): The same exact record embedding preserves the one-grid count and endpoint energy.

<a id="spectral-preliminary"></a>
### `spectral:preliminary` · proof-ingredient

The preliminary profile bound carries one initial severity term before signed cancellation.

Statement: [L4617–4620](../paper/main.tex#L4617). Argument or source context: [L4617–4661](../paper/main.tex#L4617).

[`LastIterate.Spectral.preliminary`](../LastIterate/Spectral/Preliminary.lean). True deterministic window with arbitrary admissible learner; discards the short final harmonic window when m is below l.

[Proof note](notes/spectral-cut.txt). True deterministic window with arbitrary admissible learner; discards the short final harmonic window when m is below l.

Proof inputs:

- [`spectral:harmonic`](#spectral-harmonic) — Initial and short-tail segments (ingredient, [L4632–4636](../paper/main.tex#L4632)): Apply the elementary prefix inequality to discarded steps and to the retained tail when m is shorter than l.
- [`spectral:aperture`](#spectral-aperture) — Discarded length (ingredient, [L4632–4634](../paper/main.tex#L4632)): The actual ratio h/m bounds the logarithmic discard charge by one plus the initial severity.
- [`spectral:one-grid`](#spectral-one-grid) — Remaining terminal gap (ingredient, [L4645–4661](../paper/main.tex#L4645)): Apply the stopped single-grid estimate at the retained aperture, on the actual prefix truncated at s+h.
- [`spectral:new-center`](#spectral-new-center) — Old and new centers (ingredient, [L4638–4646](../paper/main.tex#L4638)): Pay the bounded expected gap before the final terminal grid.

<a id="spectral-aperture"></a>
### `spectral:aperture` · proof-ingredient

The floor and maximum defining the retained m control both damping and the discarded logarithmic span.

Statement: [L4622–4625](../paper/main.tex#L4622). Argument or source context: [L4620–4634](../paper/main.tex#L4620).

[`LastIterate.Spectral.shrink_geom`](../LastIterate/Spectral/Shrink.lean), [`LastIterate.Spectral.shrink_log`](../LastIterate/Spectral/Shrink.lean). The exact floor is retained including its exceptional singleton value.

[Proof note](notes/spectral-cut.txt). The exact floor is retained including its exceptional singleton value.

<a id="spectral-aperture-moments"></a>
### `spectral:aperture-moments` · proof-ingredient

All retained lags have conditional second and fourth radius moments on the aperture-selection cell.

Statement: [L4626–4631](../paper/main.tex#L4626). Argument or source context: [L4620–4631](../paper/main.tex#L4620).

[`LastIterate.Spectral.shrunk_inputs`](../LastIterate/Spectral/ShrunkMoments.lean). Use true horizon-h orbit dissipation; in the singleton case each movement and prox residual is bounded by one.

[Proof note](notes/spectral-cut.txt). Use true horizon-h orbit dissipation; in the singleton case each movement and prox residual is bounded by one.

Proof inputs:

- [`spectral:aperture`](#spectral-aperture) — Aperture-local radius (ingredient, [L4624–4631](../paper/main.tex#L4624)): The chosen floor damps every retained lag except the singleton, handled directly.
- [`orbit:diss-fixed`](#orbit-diss-fixed) — Second and fourth moments (ingredient, [L4626–4631](../paper/main.tex#L4626)): The old supplier bundled a larger statement or construction. The named constituent(s) below are the actual clauses used in both proofs. Each source node here represents that clause, not an artificial invocation of the enclosing alias.

<a id="spectral-three-residual"></a>
### `spectral:three-residual` · proof-ingredient

Relative support at the shorter proximal point bounds the longer residual by three times the shorter.

Statement: [L4641–4642](../paper/main.tex#L4641). Argument or source context: [L4638–4642](../paper/main.tex#L4638).

[`LastIterate.Spectral.double_residual`](../LastIterate/Spectral/CenterBridge.lean). Valid for any positive smoothing parameter no larger than twice the old parameter, without a minimizer.

[Proof note](notes/spectral-cut.txt). Valid for any positive smoothing parameter no larger than twice the old parameter, without a minimizer.

<a id="spectral-new-center"></a>
### `spectral:new-center` · proof-ingredient

Testing the new exit envelope at the old proximal point incurs a bounded conditional entry-gap cost.

Statement: [L4643–4644](../paper/main.tex#L4643). Argument or source context: [L4638–4644](../paper/main.tex#L4638).

[`LastIterate.Spectral.shrunk_bridge`](../LastIterate/Spectral/ShrunkGrid.lean). The output cost is at most five times the second radius coefficient in original eta units on the aperture cell.

[Proof note](notes/spectral-cut.txt). The output cost is at most five times the second radius coefficient in original eta units on the aperture cell.

Proof inputs:

- [`spectral:aperture-moments`](#spectral-aperture-moments) — Bivariate entry test (ingredient, [L4639–4644](../paper/main.tex#L4639)): The conditional second moment of the true motion-plus-residual radius pays the comparison test.
- [`spectral:three-residual`](#spectral-three-residual) — Testing at old prox (ingredient, [L4641–4644](../paper/main.tex#L4641)): Compare the old test displacement to the shorter residual before applying the conditional moment bound.

<a id="spectral-one-grid"></a>
### `spectral:one-grid` · proof-ingredient

Apply the unoptimized multi-interval row-and-matrix argument to a single retained interval before choosing R.

Statement: [L4645–4655](../paper/main.tex#L4645). Argument or source context: [L4640–4660](../paper/main.tex#L4640).

[`LastIterate.Spectral.one_window_grid`](../LastIterate/Spectral/OneWindow.lean). The single interval opens on an arbitrary entry-measurable event; only its local radius moments are required.

[Proof note](notes/spectral-cut.txt). The single interval opens on an arbitrary entry-measurable event; only its local radius moments are required.

Proof inputs:

- [`refine:grid`](#refine-grid) — Unoptimized single interval (ingredient, [L4654–4655](../paper/main.tex#L4654)): Instantiate the actual pre-tuning estimate with one entry and a calendar where no second interval can open.
- [`spectral:ratio`](#spectral-ratio) — Choice of integer R (ingredient, [L4656–4660](../paper/main.tex#L4656)): Retain a single entry coefficient and calibrate the actual determinant/count budget by the horizon profile.

<a id="spectral-ratio"></a>
### `spectral:ratio` · proof-ingredient

One-interval numeric calibration of N*, R and the matrix term for T/d at least two.

Statement: [L4656–4660](../paper/main.tex#L4656). Argument or source context: [L4650–4661](../paper/main.tex#L4650).

[`LastIterate.Refinement.grid_calibration`](../LastIterate/Refinement/Calibration.lean). Both N* inequalities, R⁴ bound with constant 18432, and full analytic grid charge with constant 24000.

[Proof note](notes/refinement-matrix.txt). Both N* inequalities, R⁴ bound with constant 18432, and full analytic grid charge with constant 24000.
