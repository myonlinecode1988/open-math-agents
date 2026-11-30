import Mathlib

/-!
# Is the range of a probability-valued random variable with the variation topology (almost) separable?

Source: https://mathoverflow.net/questions/450262
Credit: @myonlinecode1988

The source (Michael Greinecker, MathOverflow 450262) asks:

> Let X and Y be uncountable Polish spaces, Δ(Y) be the space of Borel probability measures on Y
> endowed with the Borel σ-algebra induced by the variation distance, and let g : X → Δ(Y) be
> Borel measurable. Is g(X) separable?

This is a yes/no QUESTION with no posted answer on MathOverflow, not a claim of the source. It is
stated here in its affirmative polarity (`main` says: yes, g(X) is always separable), which matches
the asker's stated intuition (functions with a nonseparable range cannot be Borel measurable). A
proof or a disproof of `main` settles the question. Only the first (main) question is formalized.
The weaker question of the post (separability of g(X \ N) off a null set N) is not formalized;
the thread settles it via Fremlin 451Q (https://mathoverflow.net/q/54003).

Formalization choices.
* `Δ(Y)` is `ProbabilityMeasure Y`, with `Y` carrying its Borel σ-algebra (`BorelSpace Y`).
* The variation distance is the total variation norm `‖μ - ν‖`, i.e. the total variation measure
  (Mathlib's Hahn-Jordan `SignedMeasure.totalVariation`, equal to the supremum-based variation by
  `SignedMeasure.totalVariation_eq_variation`) of the signed measure `μ - ν`, evaluated on the
  whole space. Using `sup_A |μ A - ν A|` instead (half of it) gives the same open sets, Borel sets
  and separable sets.
* We do NOT use Mathlib's default topology / σ-algebra on `ProbabilityMeasure Y` (weak convergence
  and the Giry σ-algebra). Open sets for the variation distance are given by `IsTVOpen` (the usual
  metric open sets: every point has an open ball around it inside the set), and `tvBorel Y` is the
  σ-algebra they generate, i.e. the Borel σ-algebra of the variation distance.
* g(X) separable means: g(X) has a countable subset `C` that is dense in g(X) for the variation
  distance.
-/

namespace OMA.S_mo_450262

open MeasureTheory

universe u v

/-- The (total) variation distance `‖μ - ν‖` between two probability measures. -/
noncomputable def tvDist {Y : Type v} [MeasurableSpace Y] (μ ν : ProbabilityMeasure Y) : ℝ :=
  ((μ : Measure Y).toSignedMeasure - (ν : Measure Y).toSignedMeasure).totalVariation.real Set.univ

/-- `U` is open for the variation distance: each point of `U` has a variation-distance ball
around it contained in `U`. -/
def IsTVOpen {Y : Type v} [MeasurableSpace Y] (U : Set (ProbabilityMeasure Y)) : Prop :=
  ∀ μ ∈ U, ∃ ε > 0, ∀ ν : ProbabilityMeasure Y, tvDist μ ν < ε → ν ∈ U

/-- The Borel σ-algebra on `Δ(Y)` induced by the variation distance. -/
def tvBorel (Y : Type v) [MeasurableSpace Y] : MeasurableSpace (ProbabilityMeasure Y) :=
  MeasurableSpace.generateFrom {U | IsTVOpen U}

/-- MathOverflow 450262 (open question, affirmative polarity): for uncountable Polish spaces `X`,
`Y` and a Borel measurable `g : X → Δ(Y)` (Borel σ-algebra of the variation distance on `Δ(Y)`),
the range `g(X)` is separable for the variation distance. -/
theorem main : ∀ (X : Type u) (Y : Type v)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Uncountable X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Uncountable Y]
    (g : X → ProbabilityMeasure Y),
    Measurable[inferInstance, tvBorel Y] g →
      ∃ C ⊆ Set.range g, C.Countable ∧
        ∀ x : X, ∀ ε > 0, ∃ c ∈ C, tvDist (g x) c < ε := by
  sorry

end OMA.S_mo_450262
