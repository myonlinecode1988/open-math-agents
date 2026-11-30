import Mathlib

/-!
# Are the lower elementary functions closed under limited recursion?

Source: https://mathoverflow.net/questions/454931
Credit: @myonlinecode1988

The question, as asked on MathOverflow by Guozhen Shen (quoting H. E. Rose, *Subrecursion:
Functions and Hierarchies*, p. 119, Open Problem 2):

> The lower elementary functions (also called Skolem elementary functions) are functions
> generated from the successor, modified subtraction, projection functions by the operations of
> composition and summation. Are the lower elementary functions closed under limited recursion?
> More precisely, if g(k_0,...,k_{n-1}), h(k_0,...,k_{n+1}), and j(k_0,...,k_n) are lower
> elementary, is the function f(k_0,...,k_n) defined below lower elementary?
>   f(k_0,...,k_{n-1},0)   = g(k_0,...,k_{n-1}),
>   f(k_0,...,k_{n-1},i+1) = h(k_0,...,k_{n-1},i,f(k_0,...,k_{n-1},i)),
>   f(k_0,...,k_n) <= j(k_0,...,k_n).

This is an OPEN yes/no question; the source does not conjecture an answer. `main` states the
affirmative answer (closure); a proof of `main` or of its negation settles the question.
(Only the first question of the post, Rose's Open Problem 2, is formalized here; the post's
second question, Rose's Open Problem 3, is a different question and is not stated.)

Conventions.
* A function of arity `n` is a map `(Fin n → ℕ) → ℕ`; `k i` is the argument `k_i`.
* Basic functions, exactly as in the source: successor `k_0 + 1`, modified (truncated)
  subtraction `k_0 ∸ k_1` (this is `-` on `ℕ`), and the projections `k ↦ k_i`.
* Composition: `k ↦ g (h_0 k, ..., h_{m-1} k)` with `g` of arity `m` and all `h_i` of arity `n`.
* Summation (bounded sum over the last argument):
  `(k_0,...,k_{n-1},y) ↦ ∑_{i<y} g (k_0,...,k_{n-1},i)`. Using `∑_{i≤y}` instead gives the same
  class (`∑_{i≤y} = ∑_{i<y+1}`, and `∑_{i<y} = (∑_{i≤y}) ∸ g(..,y)`), and summing over another
  argument position gives the same class (projections permute arguments).
* The source lists no constant among the basic functions, so there are no lower elementary
  functions of arity `0`, and the instance `n = 0` of `main` is vacuous. This loses nothing: the
  recursion with a constant start value `f(0) = c` reduces to the case `n = 1` with a dummy
  parameter (`c = S^c(k_0 ∸ k_0)` is lower elementary of arity 1, and `f(i) = f'(i ∸ i, i)`).
* The function `f` is quantified universally subject to the three displayed conditions; the
  two recursion equations determine `f` uniquely, so this is the same as asking about the
  function defined by them.
-/

namespace OMA.S_mo_454931

/-- `IsLowerElementary n f`: the function `f : ℕ^n → ℕ` is lower elementary (Skolem
elementary), i.e. it lies in the smallest class of functions containing the successor, modified
subtraction and the projections, and closed under composition and summation. -/
inductive IsLowerElementary : (n : ℕ) → ((Fin n → ℕ) → ℕ) → Prop
  /-- the successor function `S(k_0) = k_0 + 1` -/
  | succ : IsLowerElementary 1 (fun k => k 0 + 1)
  /-- modified subtraction `k_0 ∸ k_1` (truncated subtraction on `ℕ`) -/
  | sub : IsLowerElementary 2 (fun k => k 0 - k 1)
  /-- the projection functions `U^n_i(k_0,...,k_{n-1}) = k_i` -/
  | proj {n : ℕ} (i : Fin n) : IsLowerElementary n (fun k => k i)
  /-- composition `k ↦ g (h_0 k, ..., h_{m-1} k)` -/
  | comp {m n : ℕ} {g : (Fin m → ℕ) → ℕ} {hs : Fin m → (Fin n → ℕ) → ℕ} :
      IsLowerElementary m g → (∀ i, IsLowerElementary n (hs i)) →
      IsLowerElementary n (fun k => g (fun i => hs i k))
  /-- summation `(k_0,...,k_{n-1},y) ↦ ∑_{i<y} g (k_0,...,k_{n-1},i)` -/
  | sum {n : ℕ} {g : (Fin (n + 1) → ℕ) → ℕ} :
      IsLowerElementary (n + 1) g →
      IsLowerElementary (n + 1)
        (fun k => ∑ i ∈ Finset.range (k (Fin.last n)), g (Fin.snoc (Fin.init k) i))

/-- Rose's Open Problem 2 (open; stated in the affirmative): the lower elementary functions are
closed under limited recursion. Here `Fin.snoc k i` is the tuple `(k_0,...,k_{n-1},i)`. -/
theorem main :
    ∀ (n : ℕ) (g : (Fin n → ℕ) → ℕ) (h : (Fin (n + 2) → ℕ) → ℕ)
      (j : (Fin (n + 1) → ℕ) → ℕ) (f : (Fin (n + 1) → ℕ) → ℕ),
      IsLowerElementary n g → IsLowerElementary (n + 2) h → IsLowerElementary (n + 1) j →
      (∀ k : Fin n → ℕ, f (Fin.snoc k 0) = g k) →
      (∀ (k : Fin n → ℕ) (i : ℕ),
        f (Fin.snoc k (i + 1)) = h (Fin.snoc (Fin.snoc k i) (f (Fin.snoc k i)))) →
      (∀ k : Fin (n + 1) → ℕ, f k ≤ j k) →
      IsLowerElementary (n + 1) f := by
  sorry

end OMA.S_mo_454931
