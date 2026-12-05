module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Yamanouchi Ribbon Tableaux and Littlewood--Richardson Coefficients

This module resolves MathOverflow Question 414606 (posed by eti902 on January 25, 2022) in the
negative for every ribbon length `n ≥ 3` across all five canonical reading-word conventions
(Carre--Leclerc / Lascoux--Leclerc--Thibon tail column reading, head column reading, head row
reading, tail row reading, and increasing content-diagonal reading), while establishing the
Nakayama `n`-abacus core--quotient correspondence, the Stanton--White horizontal-strip bijection
and Schur product expansion for all `n ≥ 1`, and a sharp universal positive regime covering all
empty-`n`-core shapes of weight at most `3n` and all partition contents in
`{(k), (k - 1, 1), (1^k)}` for arbitrary `n ≥ 1` and `k`.

For every `n ≥ 3`, we prove:
1. Weight `4n` is the exact minimum cell count at which the Yamanouchi `n`-ribbon
   Littlewood--Richardson rule fails, attained under column and diagonal readings by
   `minColShape n = (2n - 2, n + 1, n + 1)` at content `(2, 2)` (under-count `0 ≠ 1`) and under
   row and diagonal readings by its conjugate `minRowShape n = (3^(n+1), 1^(n-3))` at `(2, 2)`
   (over-count `2 ≠ 1`).
2. For every `m ≥ 2`, the single three-row rectangle `(mn, mn, mn)` at content `(2m - 1, m + 1)`
   (iterated Littlewood--Richardson multiplicity `m - 1 ≥ 1`) violates all five reading orders
   simultaneously, yielding `0` under both column readings and diagonal reading, `m` under head
   row reading, and `⌊m(m + 7)/6⌋ - 1` (quadratic over-count) under tail row reading.
3. For every `m ≥ 1`, `extinctionShape n m = ((m + 1)n - 2, mn + 1, mn + 1)` at content
   `(2m, m + 1)` has iterated Littlewood--Richardson multiplicity `m` and
   `(m + 3)(m + 2)/2 - 2` semistandard `n`-ribbon tableaux, yet `0` Yamanouchi `n`-ribbon
   tableaux under both column readings and diagonal reading, `m` under head row reading, and
   `⌊m(m + 7)/6⌋` under tail row reading.
4. For every `n ≥ 2`, all five reading orders hold whenever the `n`-quotient is supported on at
   most two single-row runners; for domino tableaux (`n = 2`), row and diagonal readings fail
   already at `(4, 4, 4)` and content `(3, 3)` (`1 ≠ 0`),
   characterizing `n = 1` as the unique ribbon length where row or diagonal Yamanouchi counts
   universally agree with iterated Littlewood--Richardson coefficients.
-/

@[expose] public section

namespace Mathoverflow414606

/-- Two cells `p, q ∈ ℕ × ℕ` are edge-adjacent in the Young diagram grid. -/
def AreAdjCells (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨ (q.1 = p.1 ∧ q.2 + 1 = p.2) ∨
    (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ q.2 = p.2)

/-- An `n`-ribbon is an edge-connected set of `n` cells containing no `2 × 2` square. -/
def IsRibbon (n : ℕ) (R : Finset (ℕ × ℕ)) : Prop :=
  R.card = n ∧
    (∀ i j : ℕ, ¬ ((i, j) ∈ R ∧ (i + 1, j) ∈ R ∧ (i, j + 1) ∈ R ∧ (i + 1, j + 1) ∈ R)) ∧
    ∀ A : Finset (ℕ × ℕ), A ⊆ R → A.Nonempty → (R \ A).Nonempty →
      ∃ p ∈ A, ∃ q ∈ R \ A, AreAdjCells p q

/-- The skew diagram `lam / mu` is an `n`-ribbon. -/
def IsSkewRibbon (n : ℕ) (mu lam : YoungDiagram) : Prop :=
  mu ≤ lam ∧ IsRibbon n (lam.cells \ mu.cells)

/-- The head (northeast-most cell in English notation) of a ribbon `R`. -/
def IsRibbonHead (R : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∈ R ∧ ∀ q ∈ R, p.1 ≤ q.1 ∧ q.2 ≤ p.2

/-- The tail (southwest-most cell in English notation) of a ribbon `R`. -/
def IsRibbonTail (R : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∈ R ∧ ∀ q ∈ R, q.1 ≤ p.1 ∧ p.2 ≤ q.2

/-- A list `tiles` of `n`-ribbons tiles a horizontal `n`-ribbon strip `lam / mu`
(Carre--Leclerc 1995; Lascoux--Leclerc--Thibon 1997): `mu = nu_0 ≤ ... ≤ nu_k = lam` through
successive `n`-ribbon additions whose heads move weakly upward and strictly rightward. -/
def IsHorizRibbonStrip (n : ℕ) (mu lam : YoungDiagram)
    (tiles : List (Finset (ℕ × ℕ))) : Prop :=
  ∃ nu : ℕ → YoungDiagram,
    nu 0 = mu ∧ nu tiles.length = lam ∧
    (∀ s : Fin tiles.length,
      tiles.get s = (nu (s.1 + 1)).cells \ (nu s.1).cells ∧
      IsSkewRibbon n (nu s.1) (nu (s.1 + 1))) ∧
    ∀ s₁ s₂ : Fin tiles.length, s₁ < s₂ →
      ∀ h₁ h₂ : ℕ × ℕ,
        IsRibbonHead (tiles.get s₁) h₁ → IsRibbonHead (tiles.get s₂) h₂ →
          h₂.1 ≤ h₁.1 ∧ h₁.2 < h₂.2

/-- An ordinary horizontal strip `lam / mu` (`1`-ribbon case): `mu ≤ lam` and no column contains
two cells of `lam / mu`, i.e. `lam.rowLen (i + 1) ≤ mu.rowLen i` for every `i : ℕ`. -/
def IsOrdinaryHorizStrip (mu lam : YoungDiagram) : Prop :=
  mu ≤ lam ∧ ∀ i : ℕ, lam.rowLen (i + 1) ≤ mu.rowLen i

/-- Semistandard `n`-ribbon tableaux of shape `lam` and partition content `gamma`: sequences of
horizontal `n`-ribbon strips for each letter `a : ℕ` with `gamma.rowLen a` ribbons, ascending
from `⊥` to `lam`. -/
def RibbonTableau (n : ℕ) (lam gamma : YoungDiagram) : Type :=
  { layers : ℕ → List (Finset (ℕ × ℕ)) //
    ∃ shape : ℕ → YoungDiagram,
      shape 0 = ⊥ ∧
      (∀ a : ℕ, (layers a).length = gamma.rowLen a ∧
        IsHorizRibbonStrip n (shape a) (shape (a + 1)) (layers a)) ∧
      ∃ d : ℕ, (∀ a : ℕ, d ≤ a → gamma.rowLen a = 0) ∧ shape d = lam }

/-- Semistandard `n`-ribbon tableaux of shape `lam` with entries strictly below `N` (arbitrary
weak-composition content in `{0, ..., N - 1}`), used for the Stanton--White generating series. -/
def BoundedRibbonTableau (N n : ℕ) (lam : YoungDiagram) : Type :=
  { layers : Fin N → List (Finset (ℕ × ℕ)) //
    ∃ shape : ℕ → YoungDiagram,
      shape 0 = ⊥ ∧ shape N = lam ∧
      ∀ a : Fin N, IsHorizRibbonStrip n (shape a.1) (shape (a.1 + 1)) (layers a) }

/-- The five canonical single-letter-per-ribbon reading-word conventions in English coordinates
`(row, col)` (for suffix-Yamanouchi evaluation):
* `colTail`: Carre--Leclerc / Lascoux--Leclerc--Thibon column reading (left to right, bottom to
  top, recorded at each ribbon's tail / leftmost cell);
* `colHead`: head column reading (left to right, bottom to top, recorded at each ribbon's head);
* `rowHead`: head row reading (bottom to top, left to right, recorded at each ribbon's head);
* `rowTail`: tail row reading (bottom to top, left to right, recorded at each ribbon's tail);
* `diag`: content-diagonal reading (increasing content `col - row`, tie-broken bottom to top). -/
inductive ReadingMode : Type
  | colTail : ReadingMode
  | colHead : ReadingMode
  | rowHead : ReadingMode
  | rowTail : ReadingMode
  | diag : ReadingMode

/-- Strict ribbon-precedence relation associated to each `mode : ReadingMode`. -/
def ReadingPrecedes (mode : ReadingMode) (R₁ R₂ : Finset (ℕ × ℕ)) : Prop :=
  match mode with
  | .colTail =>
      ∃ t₁ t₂ : ℕ × ℕ, IsRibbonTail R₁ t₁ ∧ IsRibbonTail R₂ t₂ ∧
        (t₁.2 < t₂.2 ∨ (t₁.2 = t₂.2 ∧ t₂.1 < t₁.1))
  | .colHead =>
      ∃ h₁ h₂ : ℕ × ℕ, IsRibbonHead R₁ h₁ ∧ IsRibbonHead R₂ h₂ ∧
        (h₁.2 < h₂.2 ∨ (h₁.2 = h₂.2 ∧ h₂.1 < h₁.1))
  | .rowHead =>
      ∃ h₁ h₂ : ℕ × ℕ, IsRibbonHead R₁ h₁ ∧ IsRibbonHead R₂ h₂ ∧
        (h₂.1 < h₁.1 ∨ (h₁.1 = h₂.1 ∧ h₁.2 < h₂.2))
  | .rowTail =>
      ∃ t₁ t₂ : ℕ × ℕ, IsRibbonTail R₁ t₁ ∧ IsRibbonTail R₂ t₂ ∧
        (t₂.1 < t₁.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2 < t₂.2))
  | .diag =>
      ∃ h₁ h₂ : ℕ × ℕ, IsRibbonHead R₁ h₁ ∧ IsRibbonHead R₂ h₂ ∧
        ((h₁.2 : ℤ) - (h₁.1 : ℤ) < (h₂.2 : ℤ) - (h₂.1 : ℤ) ∨
          ((h₁.2 : ℤ) - (h₁.1 : ℤ) = (h₂.2 : ℤ) - (h₂.1 : ℤ) ∧ h₂.1 < h₁.1))

/-- A word `w : List ℕ` (in `0`-indexed letters `0, 1, 2, ...`) is Yamanouchi if every suffix `s`
of `w` satisfies `s.count (a + 1) ≤ s.count a` for all `a : ℕ`. -/
def IsYamanouchiWord (w : List ℕ) : Prop :=
  ∀ s : List ℕ, s <:+ w → ∀ a : ℕ, s.count (a + 1) ≤ s.count a

/-- A semistandard `n`-ribbon tableau `T` is `mode`-Yamanouchi if ordering all labeled ribbons of
`T` according to `ReadingPrecedes mode` produces a Yamanouchi word. -/
def IsModeYamanouchi (mode : ReadingMode) {n : ℕ} {lam gamma : YoungDiagram}
    (T : RibbonTableau n lam gamma) : Prop :=
  ∃ items : List (ℕ × Finset (ℕ × ℕ)),
    items.Pairwise (fun x y => ReadingPrecedes mode x.2 y.2) ∧
    (∀ (a : ℕ) (R : Finset (ℕ × ℕ)), (a, R) ∈ items ↔ R ∈ T.1 a) ∧
    IsYamanouchiWord (items.map Prod.fst)

/-- Number of `mode`-Yamanouchi semistandard `n`-ribbon tableaux of shape `lam` and content
`gamma`. -/
noncomputable def yamanouchiCard (mode : ReadingMode) (n : ℕ) (lam gamma : YoungDiagram) : ℕ :=
  Nat.card { T : RibbonTableau n lam gamma // IsModeYamanouchi mode T }

/-- Canonical padded abacus bead count `L = (lam.colLen 0 / n + 1) * n`. -/
def abacusLen (n : ℕ) (lam : YoungDiagram) : ℕ :=
  (lam.colLen 0 / n + 1) * n

/-- First-column `beta`-number set of `lam` padded to length `abacusLen n lam`. -/
def betaSet (n : ℕ) (lam : YoungDiagram) : Finset ℕ :=
  (Finset.range (abacusLen n lam)).image
    (fun i => lam.rowLen i + (abacusLen n lam - 1 - i))

/-- Quotient bead positions on runner `r` of the `n`-abacus of `lam`. -/
def runnerQuotSet (n : ℕ) (lam : YoungDiagram) (r : ℕ) : Finset ℕ :=
  ((betaSet n lam).filter (fun b => b % n = r)).image (fun b => b / n)

/-- A partition `lam` has empty `n`-core if it reduces to `⊥` via successive `n`-ribbon removals. -/
def HasEmptyNCore (n : ℕ) (lam : YoungDiagram) : Prop :=
  ∃ (k : ℕ) (nu : ℕ → YoungDiagram),
    nu 0 = ⊥ ∧ nu k = lam ∧ ∀ s : ℕ, s < k → IsSkewRibbon n (nu s) (nu (s + 1))

/-- The tuple `quot : Fin n → YoungDiagram` is the `n`-quotient of `lam`. -/
def IsNQuotient (n : ℕ) (lam : YoungDiagram) (quot : Fin n → YoungDiagram) : Prop :=
  ∀ r : Fin n,
    runnerQuotSet n lam r.1 =
      (Finset.range (runnerQuotSet n lam r.1).card).image
        (fun i => (quot r).rowLen i + ((runnerQuotSet n lam r.1).card - 1 - i)) ∧
    (quot r).colLen 0 ≤ (runnerQuotSet n lam r.1).card

/-- Schur polynomial `s_mu(x_0, ..., x_{N-1}) ∈ ℤ[x_0, x_1, ...]` as the monomial generating
function of semistandard Young tableaux of shape `mu` with entries in `{0, ..., N - 1}`. -/
noncomputable def schurPoly (N : ℕ) (mu : YoungDiagram) : MvPolynomial ℕ ℤ :=
  ∑ᶠ T : { T : SemistandardYoungTableau mu // ∀ i j : ℕ, (i, j) ∈ mu → T i j < N },
    ∏ p ∈ mu.cells, MvPolynomial.X (T.1 p.1 p.2)

/-- Monomial generating function of depth-`N` semistandard `n`-ribbon tableaux of shape `lam`. -/
noncomputable def ribbonGenPoly (N n : ℕ) (lam : YoungDiagram) : MvPolynomial ℕ ℤ :=
  ∑ᶠ T : BoundedRibbonTableau N n lam,
    ∏ a : Fin N, (MvPolynomial.X a.1 : MvPolynomial ℕ ℤ) ^ (T.1 a).length

/-- The coefficient map `c : YoungDiagram → ℕ` gives the Schur-basis expansion of the product
`∏_{r < n} s_{quot r}`, i.e. `c gamma` is the iterated Littlewood--Richardson coefficient
`c_{quot 0, ..., quot (n - 1)}^gamma`. -/
def IsSchurProductExpansion {n : ℕ} (quot : Fin n → YoungDiagram)
    (c : YoungDiagram → ℕ) : Prop :=
  ∀ N : ℕ,
    ∏ r : Fin n, schurPoly N (quot r) =
      ∑ᶠ gamma : YoungDiagram, (c gamma : MvPolynomial ℕ ℤ) * schurPoly N gamma

/-- Universal validity of the `mode`-Yamanouchi `n`-ribbon Littlewood--Richardson rule across all
empty-`n`-core shapes `lam` and all partition contents `gamma`. -/
def UniversalYamanouchiRule (mode : ReadingMode) (n : ℕ) : Prop :=
  ∀ (lam : YoungDiagram) (quot : Fin n → YoungDiagram),
    HasEmptyNCore n lam →
    IsNQuotient n lam quot →
    ∀ c : YoungDiagram → ℕ,
      IsSchurProductExpansion quot c →
      ∀ gamma : YoungDiagram, yamanouchiCard mode n lam gamma = c gamma

/-- Rectangular Young diagram `(c^r)` with `r` rows and `c` columns. -/
def rectDiagram (r c : ℕ) : YoungDiagram :=
  ⟨Finset.range r ×ˢ Finset.range c, fun _ _ hle hmem =>
    Finset.mem_product.2
      ⟨Finset.mem_range.2 (lt_of_le_of_lt hle.1 (Finset.mem_range.1 (Finset.mem_product.1 hmem).1)),
        Finset.mem_range.2
          (lt_of_le_of_lt hle.2 (Finset.mem_range.1 (Finset.mem_product.1 hmem).2))⟩⟩

/-- Two-row Young diagram `(a, b)` (for `b ≤ a`), realized tactic-freely via diagram join. -/
def twoRowDiagram (a b : ℕ) : YoungDiagram :=
  rectDiagram 1 a ⊔ rectDiagram 2 b

/-- Three-row Young diagram `(a, b, c)` (for `c ≤ b ≤ a`), realized tactic-freely via join. -/
def threeRowDiagram (a b c : ℕ) : YoungDiagram :=
  rectDiagram 1 a ⊔ rectDiagram 2 b ⊔ rectDiagram 3 c

/-- Sharp weight-`4n` column/diagonal counterexample family `lam_n = (2n - 2, n + 1, n + 1)`
(`n ≥ 3`), with empty `n`-core and `n`-quotient `(⊥, ..., ⊥, (2), (1), (1))`; at `n = 3` this is
`(4, 4, 4)`. -/
def minColShape (n : ℕ) : YoungDiagram :=
  threeRowDiagram (2 * n - 2) (n + 1) (n + 1)

/-- Sharp weight-`4n` row/diagonal counterexample family `lam_n' = (3^(n+1), 1^(n-3))` (`n ≥ 3`),
conjugate to `minColShape n`, with empty `n`-core and `n`-quotient `((1), (1), (1, 1), ⊥, ..., ⊥)`;
at `n = 3` this is `(3, 3, 3, 3)`. -/
def minRowShape (n : ℕ) : YoungDiagram :=
  (minColShape n).transpose

/-- Unbounded column-extinction family `lam_{n, m} = ((m + 1)n - 2, mn + 1, mn + 1)`
(`n ≥ 3, m ≥ 1`), with empty `n`-core and `n`-quotient `(⊥, ..., ⊥, (m + 1), (m), (m))`; at
content `(2m, m + 1)` the iterated Littlewood--Richardson multiplicity equals `m` while zero
column- or diagonal-Yamanouchi `n`-ribbon tableaux exist. -/
def extinctionShape (n m : ℕ) : YoungDiagram :=
  threeRowDiagram ((m + 1) * n - 2) (m * n + 1) (m * n + 1)
open Finset in
private lemma mem_rectDiagram {r c i j : ℕ} : (i, j) ∈ rectDiagram r c ↔ i < r ∧ j < c := by
  change (i, j) ∈ range r ×ˢ range c ↔ i < r ∧ j < c; simp only [mem_product, mem_range]
private lemma mc1_r {mu : YoungDiagram} {i c : ℕ} (h : ∀ j, (i, j) ∈ mu ↔ j < c) :
    mu.rowLen i = c :=
  le_antisymm (not_lt.1 fun g => lt_irrefl _ ((h _).1 (mu.mem_iff_lt_rowLen.2 g)))
    (by rcases c with _ | c; exacts [zero_le, mu.mem_iff_lt_rowLen.1 ((h c).2 (by omega))])
private lemma rowLen_rectDiagram (r c i : ℕ) :
    (rectDiagram r c).rowLen i = if i < r then c else 0 :=
  mc1_r fun j => by
    split_ifs with h <;> simp only [mem_rectDiagram, h, true_and, false_and, Nat.not_lt_zero]
private lemma transpose_rectDiagram (r c : ℕ) : (rectDiagram r c).transpose = rectDiagram c r :=
  SetLike.ext fun ⟨_, _⟩ => by
    simp only [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_rectDiagram, and_comm]
private lemma colLen_rectDiagram (r c j : ℕ) :
    (rectDiagram r c).colLen j = if j < c then r else 0 := by
  rw [← (rectDiagram r c).rowLen_transpose, transpose_rectDiagram, rowLen_rectDiagram]
open Finset in
private lemma card_rectDiagram (r c : ℕ) : (rectDiagram r c).cells.card = r * c := by
  change (range r ×ˢ range c).card = r * c; rw [card_product, card_range, card_range]
private lemma rectDiagram_zero_right (r : ℕ) : rectDiagram r 0 = ⊥ :=
  SetLike.ext fun ⟨_, _⟩ => by
    simp only [mem_rectDiagram, Nat.not_lt_zero, and_false, YoungDiagram.notMem_bot]
private lemma rectDiagram_zero_left (c : ℕ) : rectDiagram 0 c = ⊥ :=
  SetLike.ext fun ⟨_, _⟩ => by
    simp only [mem_rectDiagram, Nat.not_lt_zero, false_and, YoungDiagram.notMem_bot]
open YoungDiagram in
private lemma mc1_y (mu nu : YoungDiagram) (i : ℕ) :
    (mu ⊔ nu).rowLen i = max (mu.rowLen i) (nu.rowLen i) :=
  mc1_r fun j => by
    change (i, j) ∈ mu.cells ∪ nu.cells ↔ j < max (mu.rowLen i) (nu.rowLen i)
    simp only [Finset.mem_union, mem_cells, mem_iff_lt_rowLen, lt_max_iff]
private lemma mc1_N (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  mc1_r fun _ => by simp only [YoungDiagram.notMem_bot, Nat.not_lt_zero]
private lemma ext_rowLen {mu nu : YoungDiagram} (h : ∀ i : ℕ, mu.rowLen i = nu.rowLen i) :
    mu = nu :=
  SetLike.ext fun ⟨i, _⟩ => by rw [mu.mem_iff_lt_rowLen, nu.mem_iff_lt_rowLen, h i]
private lemma le_iff_rowLen_le {mu nu : YoungDiagram} :
    mu ≤ nu ↔ ∀ i : ℕ, mu.rowLen i ≤ nu.rowLen i :=
  ⟨fun h _ => not_lt.1 fun g => lt_irrefl _ (nu.mem_iff_lt_rowLen.1 (h (mu.mem_iff_lt_rowLen.2 g))),
   fun h ⟨i, _⟩ m => nu.mem_iff_lt_rowLen.2 ((mu.mem_iff_lt_rowLen.1 m).trans_le (h i))⟩
private lemma colLen_zero_le_iff {mu : YoungDiagram} {L : ℕ} :
    mu.colLen 0 ≤ L ↔ ∀ i : ℕ, L ≤ i → mu.rowLen i = 0 :=
  ⟨fun h _ hi => Nat.eq_zero_of_not_pos fun p =>
    not_lt_of_ge (h.trans hi) (mu.mem_iff_lt_colLen.1 (mu.mem_iff_lt_rowLen.2 p)),
   fun h => not_lt.1 fun g => by
    have := mu.mem_iff_lt_rowLen.1 (mu.mem_iff_lt_colLen.2 g)
    rw [h L le_rfl] at this; exact Nat.not_lt_zero 0 this⟩
private lemma mc1_s {L : ℕ} : (⊥ : YoungDiagram).colLen 0 ≤ L :=
  colLen_zero_le_iff.2 fun i _ => mc1_N i
private lemma mc1_z {mu lam : YoungDiagram} (h : mu ≤ lam) : mu.colLen 0 ≤ lam.colLen 0 :=
  colLen_zero_le_iff.2 fun i hi =>
    Nat.le_zero.1 (colLen_zero_le_iff.1 le_rfl i hi ▸ le_iff_rowLen_le.1 h i)
open Finset YoungDiagram in
private lemma cells_card_eq_sum_rowLen (mu : YoungDiagram) {L : ℕ} (hL : mu.colLen 0 ≤ L) :
    mu.cells.card = ∑ i ∈ Finset.range L, mu.rowLen i := by
  rw [show mu.cells = (range L).biUnion mu.row from Finset.ext fun ⟨i, _⟩ => by
      simp only [mem_cells, mem_biUnion, mem_range, mem_row_iff]
      exact ⟨fun m => ⟨i, (mu.mem_iff_lt_colLen.1 (mu.up_left_mem le_rfl zero_le m)).trans_le hL,
        m, rfl⟩, fun ⟨_, _, m, _⟩ => m⟩,
    card_biUnion fun _ _ _ _ h => disjoint_left.2 fun _ a b =>
      h ((mem_row_iff.1 a).2.symm.trans (mem_row_iff.1 b).2)]
  exact sum_congr rfl fun _ _ => mu.rowLen_eq_card.symm
private lemma rowLen_twoRowDiagram {a b : ℕ} (hba : b ≤ a) (i : ℕ) :
    (twoRowDiagram a b).rowLen i = if i = 0 then a else if i = 1 then b else 0 := by
  rw [twoRowDiagram, mc1_y, rowLen_rectDiagram, rowLen_rectDiagram]
  rcases i with _ | _ | _ <;> simp [hba]
private lemma rowLen_threeRowDiagram {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (i : ℕ) :
    (threeRowDiagram a b c).rowLen i =
      if i = 0 then a else if i = 1 then b else if i = 2 then c else 0 := by
  rw [threeRowDiagram, mc1_y, mc1_y, rowLen_rectDiagram, rowLen_rectDiagram, rowLen_rectDiagram]
  rcases i with _ | _ | _ | _ <;> simp [hba, hcb, hcb.trans hba]
private lemma twoRowDiagram_self (a : ℕ) : twoRowDiagram a a = rectDiagram 2 a :=
  ext_rowLen fun i => by
    rw [rowLen_twoRowDiagram le_rfl, rowLen_rectDiagram]; rcases i with _ | _ | _ <;> simp
open Finset in
private lemma card_twoRowDiagram {a b : ℕ} (hba : b ≤ a) : (twoRowDiagram a b).cells.card = a + b :=
  by
  have hc : (twoRowDiagram a b).colLen 0 ≤ 2 := colLen_zero_le_iff.2 fun i hi => by
    rw [rowLen_twoRowDiagram hba]; split_ifs <;> omega
  rw [cells_card_eq_sum_rowLen _ hc, sum_range_succ, sum_range_succ,
    sum_range_zero, rowLen_twoRowDiagram hba, rowLen_twoRowDiagram hba]; simp
private def BoundedSSYT (N : ℕ) (mu : YoungDiagram) : Type :=
  { T : SemistandardYoungTableau mu // ∀ i j : ℕ, (i, j) ∈ mu → T i j < N }
open YoungDiagram in
private instance boundedSSYT_finite (N : ℕ) (lam : YoungDiagram) : Finite (BoundedSSYT N lam) := by
  rcases Nat.eq_zero_or_pos N with rfl | _
  · by_cases h : lam = ⊥
    · subst h
      exact @Finite.of_subsingleton _ ⟨fun a b => Subtype.ext <| SemistandardYoungTableau.ext
        fun _ _ => (a.1.zeros (notMem_bot _)).trans (b.1.zeros (notMem_bot _)).symm⟩
    · have ⟨⟨i, j⟩, hij⟩ : ∃ c, c ∈ lam := by_contra fun a => h <| SetLike.ext fun c =>
        ⟨fun m => (a ⟨c, m⟩).elim, fun m => (notMem_bot c m).elim⟩
      exact @Finite.of_fintype _ (@Fintype.ofIsEmpty _ ⟨fun T => Nat.not_lt_zero _ (T.2 i j hij)⟩)
  · refine Finite.of_injective (fun (T : BoundedSSYT N lam) (p : lam.cells) =>
        (⟨T.1 p.1.1 p.1.2, T.2 p.1.1 p.1.2 ((lam.mem_cells _).1 p.2)⟩ : Fin N))
      fun A B h => Subtype.ext <| SemistandardYoungTableau.ext fun i j => ?_
    by_cases m : (i, j) ∈ lam
    · exact congrArg Fin.val (congrFun h ⟨(i, j), (lam.mem_cells _).2 m⟩)
    · rw [A.1.zeros m, B.1.zeros m]
private lemma ssyt_entry_ge_row {mu : YoungDiagram} (T : SemistandardYoungTableau mu)
    {i j : ℕ} (hij : (i, j) ∈ mu) : i ≤ T i j := by
  induction i with
  | zero => exact zero_le
  | succ k ih =>
    exact (ih (mu.up_left_mem (Nat.le_succ k) le_rfl hij)).trans_lt
      (T.col_strict (Nat.lt_succ_self k) hij)
private noncomputable def diagramWeight (mu : YoungDiagram) : ℕ →₀ ℕ :=
  mu.cells.sum (fun p => Finsupp.single p.1 1)
private noncomputable def ssytWeight {mu : YoungDiagram} (T : SemistandardYoungTableau mu) :
    ℕ →₀ ℕ :=
  mu.cells.sum (fun p => Finsupp.single (T p.1 p.2) 1)
private lemma ssytWeight_apply {mu : YoungDiagram} (T : SemistandardYoungTableau mu) (a : ℕ) :
    ssytWeight T a = (mu.cells.filter (fun p => T p.1 p.2 = a)).card := by
  rw [ssytWeight, Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Finsupp.single_apply, eq_comm]
open Finset YoungDiagram in
private lemma diagramWeight_apply (mu : YoungDiagram) (a : ℕ) : diagramWeight mu a = mu.rowLen a :=
  by
  rw [diagramWeight, Finsupp.finsetSum_apply, mu.rowLen_eq_card,
    show mu.row a = mu.cells.filter (fun p => p.1 = a) from Finset.ext fun _ => by
      simp only [mem_filter, mem_cells, mem_row_iff],
    card_filter]
  exact sum_congr rfl fun _ _ => by simp only [Finsupp.single_apply, eq_comm]
open MvPolynomial in
private lemma prod_X_eq_monomial {mu : YoungDiagram} (T : SemistandardYoungTableau mu) :
    (∏ p ∈ mu.cells, (MvPolynomial.X (T p.1 p.2) : MvPolynomial ℕ ℤ)) =
      MvPolynomial.monomial (ssytWeight T) 1 := by
  unfold ssytWeight
  induction mu.cells using Finset.induction_on with
  | empty => simp
  | @insert _ _ hp ih =>
    have hm : ∀ s t : ℕ →₀ ℕ, (monomial s 1 : MvPolynomial ℕ ℤ) * monomial t 1 =
        monomial (s + t) 1 :=
      fun s t => one_mul (1 : ℤ) ▸ AddMonoidAlgebra.single_mul_single s t (1 : ℤ) 1
    rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, X, hm]
open Finset MvPolynomial in
private lemma coeff_schurPoly (N : ℕ) (mu : YoungDiagram) (w : ℕ →₀ ℕ) :
    MvPolynomial.coeff w (schurPoly N mu) =
      (Nat.card { T : BoundedSSYT N mu // ssytWeight T.1 = w } : ℤ) := by
  classical
  let ft : Fintype (BoundedSSYT N mu) := Fintype.ofFinite _
  rw [show schurPoly N mu = @Finset.sum _ _ _ (@univ _ ft)
    fun T : BoundedSSYT N mu => ∏ p ∈ mu.cells, X (T.1 p.1 p.2) from
    @finsum_eq_sum_of_fintype _ _ _ ft _, coeff_sum]
  simp_rw [prod_X_eq_monomial, coeff_monomial]
  rw [sum_boole]; congr 1; rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by
    simp only [mem_filter, mem_univ, true_and, eq_comm])
private lemma coeff_schurPoly_nonneg (N : ℕ) (mu : YoungDiagram) (w : ℕ →₀ ℕ) :
    0 ≤ MvPolynomial.coeff w (schurPoly N mu) := by
  rw [coeff_schurPoly]; exact Int.natCast_nonneg _
open Finset SemistandardYoungTableau YoungDiagram in
private lemma coeff_schurPoly_self {N : ℕ} {mu : YoungDiagram} (hN : mu.colLen 0 ≤ N) :
    MvPolynomial.coeff (diagramWeight mu) (schurPoly N mu) = 1 := by
  have hu : ∀ T : SemistandardYoungTableau mu, ssytWeight T = diagramWeight mu →
      T = highestWeight mu := fun T hw => by
    have ha : ∀ k i j, i < k → (i, j) ∈ mu → T i j = i := by
      intro k; induction k with
      | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
      | succ a ih =>
        intro i j hi m; rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact ih i j h m
        · have he := eq_of_subset_of_card_le (s := mu.cells.filter fun p => T p.1 p.2 = i)
            (t := mu.row i) (fun ⟨r, c⟩ h => by
              have ⟨m', e⟩ := mem_filter.1 h; rw [mem_cells] at m'; dsimp only at e
              refine mem_row_iff.2 ⟨m', by_contra fun ne => (lt_or_gt_of_ne ne).elim
                (fun l => (ih r c l m' ▸ e : r = i).not_lt l)
                fun g => (e ▸ ssyt_entry_ge_row T m').not_gt g⟩)
            (by rw [← ssytWeight_apply, hw, diagramWeight_apply, mu.rowLen_eq_card])
          have hm : (i, j) ∈ mu.cells.filter fun p => T p.1 p.2 = i :=
            he.symm ▸ mem_row_iff.2 ⟨m, rfl⟩
          exact (mem_filter.1 hm).2
    ext i j; rw [highestWeight_apply]; split_ifs with m
    exacts [ha _ i j (lt_add_one i) m, T.zeros m]
  have h1 : Nat.card { T : BoundedSSYT N mu // ssytWeight T.1 = diagramWeight mu } = 1 :=
    @Nat.card_unique _ ⟨⟨⟨highestWeight mu, fun i j m => by
      rw [highestWeight_apply, if_pos m]
      exact (mu.mem_iff_lt_colLen.1 (mu.up_left_mem le_rfl zero_le m)).trans_le hN⟩, by
      ext a; rw [ssytWeight_apply, diagramWeight_apply, mu.rowLen_eq_card]
      exact congrArg card (Finset.ext fun _ => by
        rw [mem_filter, mem_cells, highestWeight_apply, mem_row_iff]
        exact ⟨fun ⟨h, e⟩ => ⟨h, (if_pos h).symm.trans e⟩, fun ⟨h, e⟩ => ⟨h, (if_pos h).trans e⟩⟩)⟩⟩
      ⟨fun x y => Subtype.ext <| Subtype.ext ((hu _ x.2).trans (hu _ y.2).symm)⟩
  rw [coeff_schurPoly, h1, Nat.cast_one]
open Finset YoungDiagram in
private lemma dominance_of_ssytWeight {mu gamma : YoungDiagram}
    (T : SemistandardYoungTableau mu) (hw : ssytWeight T = diagramWeight gamma) (k : ℕ) :
    ∑ a ∈ Finset.range k, gamma.rowLen a ≤ ∑ a ∈ Finset.range k, mu.rowLen a := by
  have hp : ∀ f : ℕ × ℕ → ℕ, (mu.cells.filter fun p => f p < k).card =
      ∑ a ∈ range k, (mu.cells.filter fun p => f p = a).card := fun f => by
    rw [← card_biUnion fun _ _ _ _ h => disjoint_left.2 fun _ a b =>
      h ((mem_filter.1 a).2.symm.trans (mem_filter.1 b).2)]
    exact congrArg card (Finset.ext fun p => by
      simp only [mem_filter, mem_biUnion, mem_range]
      exact ⟨fun ⟨m, h⟩ => ⟨f p, h, m, rfl⟩, fun ⟨_, h, m, e⟩ => ⟨m, e ▸ h⟩⟩)
  rw [show ∑ a ∈ range k, gamma.rowLen a = (mu.cells.filter fun p => T p.1 p.2 < k).card from
      (sum_congr rfl fun a _ => by rw [← ssytWeight_apply, hw, diagramWeight_apply]).trans (hp
                                     _).symm,
    show ∑ a ∈ range k, mu.rowLen a = (mu.cells.filter fun p => p.1 < k).card from
      (sum_congr rfl fun a _ => mu.rowLen_eq_card.trans (congrArg card (Finset.ext fun _ => by
        simp only [mem_row_iff, mem_filter, mem_cells]))).trans (hp _).symm]
  exact card_le_card fun _ m => mem_filter.2 ⟨(mem_filter.1 m).1,
    (ssyt_entry_ge_row T ((mu.mem_cells _).1 (mem_filter.1 m).1)).trans_lt (mem_filter.1 m).2⟩
open Finset MvPolynomial in
private lemma expansion_finite_support {n : ℕ} {quot : Fin n → YoungDiagram}
    {c : YoungDiagram → ℕ} (hc : IsSchurProductExpansion quot c) : (Function.support c).Finite := by
  classical
  have cl (x : YoungDiagram) : x.colLen 0 ≤ x.cells.card :=
    x.colLen_eq_card ▸ card_le_card fun _ h => (x.mem_cells _).2 (YoungDiagram.mem_col_iff.1 h).1
  have nz {N} {x : YoungDiagram} (h : x.colLen 0 ≤ N) : schurPoly N x ≠ 0 := fun e =>
    one_ne_zero ((coeff_schurPoly_self h).symm.trans (by rw [e]; rfl))
  have ws (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
      (s.sum fun p => Finsupp.single (f p) 1).sum (fun _ e => e) = s.card := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert _ _ p ih => rw [sum_insert p, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ =>
        rfl), ih, Finsupp.sum_single_index rfl, card_insert_of_notMem p, add_comm]
  let M := ∑ r, (quot r).cells.card
  have fn {N} (hN : M ≤ N) : (Function.support fun g => (c g : MvPolynomial ℕ ℤ) * schurPoly N
      g).Finite := by_contra fun hi => prod_ne_zero_iff.2 (fun r _ => nz ((cl _).trans
    ((single_le_sum (fun _ _ => zero_le) (mem_univ r)).trans hN)))
    ((hc N).trans (finsum_of_infinite_support hi))
  have ms {N} {g : YoungDiagram} (cg : c g ≠ 0) (hl : g.colLen 0 ≤ N) :
      (c g : MvPolynomial ℕ ℤ) * schurPoly N g ≠ 0 := fun z => (mul_eq_zero.1 z).elim
    (fun h => cg (Int.natCast_eq_zero.1 ((C_eq_zero (R := ℤ)).1 h))) (nz hl)
  have dg (N) (s : Finset (Fin n)) : ∀ w, coeff w (∏ r ∈ s, schurPoly N (quot r)) ≠ 0 →
      w.sum (fun _ e => e) = ∑ r ∈ s, (quot r).cells.card := by
    induction s using Finset.induction_on with
    | empty => intro w h; rw [prod_empty, coeff_one] at h; split_ifs at h with e
               exacts [e ▸ rfl, (h rfl).elim]
    | @insert r s hr ih =>
      intro w h; rw [prod_insert hr, coeff_mul] at h
      rcases exists_ne_zero_of_sum_ne_zero h with ⟨⟨u, v⟩, uv, ne⟩
      have hu := left_ne_zero_of_mul ne; dsimp only at ne hu; rw [coeff_schurPoly] at hu
      have ⟨⟨T, tw⟩⟩ : Nonempty { T : BoundedSSYT N (quot r) // ssytWeight T.1 = u } :=
        not_isEmpty_iff.1 fun ie => hu (by rw [@Nat.card_of_isEmpty _ ie, Nat.cast_zero])
      rw [← mem_antidiagonal.1 uv, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        sum_insert hr, ← tw, ssytWeight, ws, ih v (right_ne_zero_of_mul ne)]
  refine (fn le_rfl).subset fun g cg => ms cg ((cl g).trans ?_)
  let N := max M (g.colLen 0); have hl : g.colLen 0 ≤ N := le_max_right _ _
  have hf := fn (le_max_left M _ : M ≤ N); have hp := congrArg (coeff (diagramWeight g)) (hc N)
  have cc x : coeff (diagramWeight g) ((c x : MvPolynomial ℕ ℤ) * schurPoly N x) =
      c x * coeff (diagramWeight g) (schurPoly N x) := coeff_C_mul ..
  rw [finsum_eq_sum _ hf, coeff_sum, sum_congr rfl fun x _ => cc x] at hp
  have pos : 0 < coeff (diagramWeight g) (∏ r, schurPoly N (quot r)) := hp.symm ▸ lt_of_lt_of_le
    (by rw [coeff_schurPoly_self hl, mul_one]; exact Int.natCast_pos.2 (Nat.pos_of_ne_zero cg))
    (single_le_sum (fun x _ => Int.mul_nonneg (Int.natCast_nonneg _) (coeff_schurPoly_nonneg N x _))
      (hf.mem_toFinset.2 (ms cg hl)))
  exact ((ws g.cells Prod.fst).symm.trans (dg N univ _ pos.ne')).le

open Finset MvPolynomial in
/-- Uniqueness of Schur-basis expansion coefficients for a product of Schur polynomials. -/
theorem schur_expansion_unique {n : ℕ} {quot : Fin n → YoungDiagram} {c₁ c₂ : YoungDiagram → ℕ}
    (h₁ : IsSchurProductExpansion quot c₁) (h₂ : IsSchurProductExpansion quot c₂) : c₁ = c₂ := by
  classical
  by_contra hne; rcases Function.ne_iff.1 hne with ⟨z, hz⟩
  have fu := (expansion_finite_support h₁).union (expansion_finite_support h₂)
  let S := fu.toFinset; let D := S.filter fun g => c₁ g ≠ c₂ g
  have hD : D.Nonempty := ⟨z, mem_filter.2 ⟨fu.mem_toFinset.2
    (if h : c₁ z = 0 then .inr fun e => hz (h.trans e.symm) else .inl h), hz⟩⟩
  let lt (a b : YoungDiagram) := ∃ k, (∀ i < k, a.rowLen i = b.rowLen i) ∧ a.rowLen k < b.rowLen k
  have tr {a b c} : lt a b → lt b c → lt a c := fun ⟨j, p, l⟩ ⟨k, q, m⟩ =>
    if h : j < k then ⟨j, fun i s => (p i s).trans (q i (s.trans h)), q j h ▸ l⟩
    else if e : j = k then ⟨j, fun i s => (p i s).trans (q i (e ▸ s)), l.trans (e ▸ m)⟩
    else ⟨k, fun i s => (p i (by omega)).trans (q i s), (p k (by omega)).symm ▸ m⟩
  have tot {a b : YoungDiagram} (ne : a ≠ b) : lt a b ∨ lt b a := by
    have ex : ∃ k, a.rowLen k ≠ b.rowLen k := not_forall.1 (mt ext_rowLen ne)
    have p i (h : i < Nat.find ex) := not_not.1 (Nat.find_min ex h)
    exact (lt_or_gt_of_ne (Nat.find_spec ex)).imp (⟨_, p, ·⟩) (⟨_, fun i h => (p i h).symm, ·⟩)
  have ⟨g, gD, gm⟩ : ∃ g ∈ D, ∀ x ∈ D, x ≠ g → lt x g := by
    suffices ∀ A : Finset YoungDiagram, A.Nonempty → ∃ g ∈ A, ∀ x ∈ A, x ≠ g → lt x g from this D hD
    intro A; induction A using Finset.induction_on with
    | empty => exact fun h => (not_nonempty_empty h).elim
    | @insert a s _ ih =>
      intro _; rcases s.eq_empty_or_nonempty with rfl | sn
      · exact ⟨a, mem_singleton_self a, fun _ h n => (n (mem_singleton.1 h)).elim⟩
      · rcases ih sn with ⟨g, gs, gm⟩
        exact if e : a = g then ⟨g, mem_insert_of_mem gs,
            fun x hx n => gm x ((mem_insert.1 hx).resolve_left (e ▸ n)) n⟩
          else (tot e).elim (fun ag => ⟨g, mem_insert_of_mem gs,
              fun x hx n => (mem_insert.1 hx).elim (· ▸ ag) (gm x · n)⟩)
            fun ga => ⟨a, mem_insert_self a s, fun x hx n => (mem_insert.1 hx).elim
              (fun h => (n h).elim) fun xs => if h : x = g then h ▸ ga else tr (gm x xs h) ga⟩
  have ⟨gS, gd⟩ := mem_filter.1 gD; let N := S.sup fun x => x.colLen 0
  have hs (c : YoungDiagram → ℕ) (h : ∀ x, c x ≠ 0 → x ∈ S) :
      (∑ᶠ x, (c x : MvPolynomial ℕ ℤ) * schurPoly N x) = ∑ x ∈ S, C (c x : ℤ) * schurPoly N x :=
    finsum_eq_sum_of_support_subset _ fun x hx => h x fun z => hx (by simp [z])
  have he := congrArg (coeff (diagramWeight g)) ((h₁ N).symm.trans (h₂ N))
  rw [hs c₁ fun _ h => fu.mem_toFinset.2 (.inl h), hs c₂ fun _ h => fu.mem_toFinset.2 (.inr h),
    coeff_sum, coeff_sum, ← sub_eq_zero, ← sum_sub_distrib, sum_eq_single g (fun x hx ne => by
      rw [coeff_C_mul, coeff_C_mul, ← sub_mul]
      refine if hc : c₁ x = c₂ x then by simp [hc] else mul_eq_zero_of_right _ ?_
      rcases gm x (mem_filter.2 ⟨hx, hc⟩) ne with ⟨k, hp, hlt⟩
      rw [coeff_schurPoly, @Nat.card_of_isEmpty _ ⟨fun ⟨T, hw⟩ => by
        have hd := dominance_of_ssytWeight T.1 hw (k + 1)
        have ps : ∑ a ∈ range k, x.rowLen a = ∑ a ∈ range k, g.rowLen a :=
          sum_congr rfl fun a ha => hp a (mem_range.1 ha)
        rw [sum_range_succ, sum_range_succ, ps] at hd; omega⟩, Nat.cast_zero]) fun h => (h gS).elim,
    coeff_C_mul, coeff_C_mul,
    coeff_schurPoly_self (le_sup (f := fun y : YoungDiagram => y.colLen 0) gS), mul_one, mul_one]
    at he
  exact gd (Int.ofNat.inj (sub_eq_zero.1 he))
private def betaFun (lam : YoungDiagram) (L i : ℕ) : ℕ :=
  lam.rowLen i + (L - 1 - i)
private def betaSetAt (lam : YoungDiagram) (L : ℕ) : Finset ℕ :=
  (Finset.range L).image (betaFun lam L)
private lemma colLen_lt_abacusLen {n : ℕ} (hn : 1 ≤ n) (lam : YoungDiagram) :
    lam.colLen 0 < abacusLen n lam := by
  rw [abacusLen, mul_comm]; exact Nat.lt_mul_div_succ _ hn
private lemma betaFun_strictAnti {lam : YoungDiagram} {L i j : ℕ} (hij : i < j) (hj : j < L) :
    betaFun lam L j < betaFun lam L i := by
  have := lam.rowLen_anti i j hij.le; unfold betaFun; omega
open Finset in
private lemma mc1_k {L : ℕ} {f : ℕ → ℕ} (hf : ∀ ⦃i j⦄, i < j → j < L → f j < f i) :
    Set.InjOn f (Finset.range L) ∧
      ∀ i < L, (((Finset.range L).image f).filter (fun x => f i < x)).card = i := by
  have inj : Set.InjOn f (range L) := fun u hu v hv h => by
    rw [mem_coe, mem_range] at hu hv
    exact (lt_trichotomy u v).elim (fun g => ((hf g hv).ne' h).elim)
      fun o => o.elim id fun g => ((hf g hu).ne h).elim
  refine ⟨inj, fun i hi => ?_⟩
  rw [show ((range L).image f).filter (fun x => f i < x) = (range i).image f from
    Finset.ext fun _ => by
      simp only [mem_filter, mem_image, mem_range]
      exact ⟨fun ⟨⟨k, hk, e⟩, g⟩ => ⟨k, not_le.1 fun h => (eq_or_lt_of_le h).elim
        (fun e' => lt_irrefl _ (e' ▸ e ▸ g)) fun h' => (hf h' hk).not_gt (e ▸ g), e⟩,
        fun ⟨k, hk, e⟩ => ⟨⟨k, hk.trans hi, e⟩, e ▸ hf hk hi⟩⟩,
    card_image_of_injOn (inj.mono (coe_subset.2 (range_mono hi.le))),
    card_range]
private lemma mc1_f {mu : YoungDiagram} {L i : ℕ} (h : i < L) :
    betaFun mu L i ∈ betaSetAt mu L := Finset.mem_image_of_mem _ (Finset.mem_range.2 h)
private lemma card_betaSetAt (lam : YoungDiagram) (L : ℕ) : (betaSetAt lam L).card = L := by
  rw [betaSetAt, Finset.card_image_of_injOn (mc1_k fun _ _ => betaFun_strictAnti).1,
    Finset.card_range]
private lemma count_gt_betaFun (lam : YoungDiagram) {L i : ℕ} (hi : i < L) :
    ((betaSetAt lam L).filter (fun x => betaFun lam L i < x)).card = i :=
  (mc1_k fun _ _ => betaFun_strictAnti).2 i hi
open Finset in
private lemma mc1_O {mu : YoungDiagram} {L : ℕ} {f : ℕ → ℕ}
    (hf : ∀ ⦃i j⦄, i < j → j < L → f j < f i) (hm : ∀ i < L, f i ∈ betaSetAt mu L) :
    ∀ i < L, betaFun mu L i = f i := fun i hi => by
  have ⟨inj, cnt⟩ := mc1_k hf
  have img : betaSetAt mu L = (range L).image f := (eq_of_subset_of_card_le
    (fun _ h => by rcases mem_image.1 h with ⟨k, hk, rfl⟩; exact hm k (mem_range.1 hk))
    (by rw [card_betaSetAt, card_image_of_injOn inj, card_range])).symm
  rcases mem_image.1 (hm i hi) with ⟨j, hj, e⟩
  exact (by rw [← count_gt_betaFun mu (mem_range.1 hj), e, img, cnt i hi] : j = i) ▸ e
private lemma mc1_t (L : ℕ) : betaSetAt ⊥ L = Finset.range L :=
  Finset.ext fun x => by
    simp only [betaSetAt, betaFun, mc1_N, zero_add, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨_, _, _⟩ => by omega, fun _ => ⟨L - 1 - x, by omega, by omega⟩⟩
open Finset in
private lemma mc1_l (B : Finset ℕ) :
    ∃! mu : YoungDiagram, betaSetAt mu B.card = B ∧ mu.colLen 0 ≤ B.card := by
  suffices ∀ L (S : Finset ℕ), S.card = L → ∃ u : YoungDiagram, betaSetAt u L = S ∧ u.colLen 0 ≤ L
      by
    rcases this B.card B rfl with ⟨u, hB, hc⟩
    refine ⟨u, ⟨hB, hc⟩, fun v ⟨hBv, hcv⟩ => ext_rowLen fun i => ?_⟩
    by_cases hi : i < B.card
    · have := mc1_O (L := B.card) (mu := v) (f := betaFun u B.card) (fun _ _ =>
        betaFun_strictAnti) (fun k hk => by rw [hBv, ← hB, card_betaSetAt]; exact mc1_f hk) i hi
      unfold betaFun at this; omega
    · rw [colLen_zero_le_iff.1 hcv i (not_lt.1 hi), colLen_zero_le_iff.1 hc i (not_lt.1 hi)]
  intro L; induction L with
  | zero => exact fun S hS => card_eq_zero.1 hS ▸ ⟨⊥, mc1_t 0, mc1_s⟩
  | succ k ih =>
    intro S hS; have ne : S.Nonempty := card_pos.1 (by omega); let x := S.max' ne
    have xm := S.max'_mem ne; let E := S.erase x
    have lt z (h : z ∈ E) : z < x := lt_of_le_of_ne (S.le_max' z (mem_of_mem_erase h))
      (mem_erase.1 h).1
    have ce : E.card = k := by rw [card_erase_of_mem xm, hS]; rfl
    rcases ih E ce with ⟨v, hv, vc⟩
    have : k ≤ x := by simpa only [ce, card_range] using card_le_card fun z h => mem_range.2 (lt z
      h)
    let f : ℕ → ℕ | 0 => x - k | j + 1 => v.rowLen j
    have f0 : f 1 ≤ f 0 := (Nat.eq_zero_or_pos k).elim
      (fun e => by simp only [f, e ▸ colLen_zero_le_iff.1 vc 0, le_rfl, zero_le])
      fun p => by have := lt _ (hv ▸ mc1_f (i := 0) p); simp only [f, betaFun] at this ⊢; omega
    have hz i (h : k + 1 ≤ i) : f i = 0 := by
      cases i; exacts [by omega, colLen_zero_le_iff.1 vc _ (Nat.succ_le_succ_iff.1 h)]
    have mS i j : (i, j) ∈ (range (k + 1)).biUnion (fun r => {r} ×ˢ range (f r)) ↔ j < f i := by
      simp only [mem_biUnion, mem_range, mem_product, mem_singleton]
      exact ⟨fun ⟨_, _, e, h⟩ => e ▸ h, fun h => ⟨i, not_le.1 fun g => by rw [hz i g] at h; omega,
        rfl, h⟩⟩
    let u : YoungDiagram := ⟨_, fun ⟨a, _⟩ ⟨c, _⟩ ⟨h1, h2⟩ hp => (mS c _).2 ((h2.trans_lt
      ((mS a _).1 hp)).trans_le (by
        rcases c with _ | c <;> rcases a with _ | a
        exacts [le_rfl, (v.rowLen_anti 0 a zero_le).trans f0, by omega,
          v.rowLen_anti c a (Nat.succ_le_succ_iff.1 h1)]))⟩
    have rw' i : u.rowLen i = f i := mc1_r (mS i)
    refine ⟨u, ?_, colLen_zero_le_iff.2 fun i h => (rw' i).trans (hz i h)⟩
    rw [← insert_erase xm, show S.erase (S.max' ne) = E from rfl, ← hv]; ext z
    simp only [betaSetAt, mem_image, mem_range, mem_insert, betaFun, rw']
    exact ⟨fun ⟨i, _, e⟩ => by
        rcases i with _ | i <;> dsimp only [f] at e
        exacts [.inl (by omega), .inr ⟨i, by omega, by omega⟩],
      fun h => h.elim (fun _ => ⟨0, by omega, by dsimp only [f]; omega⟩)
        fun ⟨i, _, _⟩ => ⟨i + 1, by omega, by dsimp only [f]; omega⟩⟩
private lemma eq_of_betaSetAt_eq {mu nu : YoungDiagram} {L : ℕ}
    (hB : betaSetAt mu L = betaSetAt nu L) (hm : mu.colLen 0 ≤ L) (hn : nu.colLen 0 ≤ L) :
    mu = nu := by
  have c := card_betaSetAt mu L
  exact (mc1_l (betaSetAt mu L)).unique ⟨by rw [c], c.symm ▸ hm⟩ ⟨by rw [c, hB], c.symm ▸ hn⟩
open Finset in
private lemma mc1_P {B : Finset ℕ} {a b : ℕ} (hb : b ∈ B) (ha : a ∉ B) :
    (insert a (B.erase b)).card = B.card := by
  rw [card_insert_of_notMem fun h => ha (mem_of_mem_erase h), card_erase_add_one hb]
private lemma mc1_Q (L : ℕ) : 2 * ∑ i ∈ Finset.range L, i = L * (L - 1) := by
  induction L with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]; rcases k with _ | k
    · rfl
    · rw [Nat.add_sub_cancel, mul_add (k + 1 + 1), mul_one, add_mul (k + 1) 1 k,
        one_mul]; omega
open Finset in
private lemma mc1_u (lam : YoungDiagram) {L : ℕ} (hL : lam.colLen 0 ≤ L) :
    2 * ∑ b ∈ betaSetAt lam L, b = 2 * lam.cells.card + L * (L - 1) := by
  have hr : ∀ k, ∑ i ∈ range k, (k - 1 - i) = ∑ i ∈ range k, i := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [sum_range_succ', sum_range_succ, Nat.add_sub_cancel, Nat.sub_zero]
      refine congrArg (· + k) ((sum_congr rfl fun i _ => ?_).trans ih); omega
  rw [betaSetAt, sum_image (mc1_k fun _ _ => betaFun_strictAnti).1]
  simp only [betaFun]; rw [sum_add_distrib, ← cells_card_eq_sum_rowLen lam hL,
    hr L, mul_add, mc1_Q]
private lemma ribbonHead_unique {R : Finset (ℕ × ℕ)} {p₁ p₂ : ℕ × ℕ}
    (h₁ : IsRibbonHead R p₁) (h₂ : IsRibbonHead R p₂) : p₁ = p₂ :=
  have := h₁.2 p₂ h₂.1; have := h₂.2 p₁ h₁.1; Prod.ext (by omega) (by omega)
private lemma ribbonTail_unique {R : Finset (ℕ × ℕ)} {p₁ p₂ : ℕ × ℕ}
    (h₁ : IsRibbonTail R p₁) (h₂ : IsRibbonTail R p₂) : p₁ = p₂ :=
  have := h₁.2 p₂ h₂.1; have := h₂.2 p₁ h₁.1; Prod.ext (by omega) (by omega)
private lemma mc1_R {m : ℕ} {R : ℕ → ℕ → Prop} (tr : ∀ {a b c}, R a b → R b c → R a c)
    (st : ∀ s, s + 1 < m → R s (s + 1)) {i j : ℕ} (ij : i < j) (jm : j < m) : R i j := by
  induction j with
  | zero => omega
  | succ j ih =>
    exact (Nat.lt_succ_iff_lt_or_eq.1 ij).elim
      (fun l => tr (ih l (Nat.lt_of_succ_lt jm)) (st j jm)) fun e => by subst e; exact st i jm
private def mc1_b (n L b : ℕ) (mu lam : YoungDiagram) : Prop :=
  b ∈ betaSetAt lam L ∧ n ≤ b ∧ b - n ∉ betaSetAt lam L ∧
    betaSetAt mu L = insert (b - n) ((betaSetAt lam L).erase b)
open Finset in
private lemma mc1_Z {n : ℕ} (hn : 1 ≤ n) {mu lam : YoungDiagram} (h : IsSkewRibbon n mu lam) :
    ∃ (z : ℤ) (c : ℕ → ℕ × ℕ),
      (∀ k < n, c k ∈ lam.cells \ mu.cells ∧ ((c k).2 : ℤ) - (c k).1 = z + k) ∧
      (∀ p ∈ lam.cells \ mu.cells, ∃ k < n, c k = p) ∧
      ∀ k, k + 1 < n → ((c (k + 1)).1 = (c k).1 ∧ (c (k + 1)).2 = (c k).2 + 1) ∨
        ((c k).1 = (c (k + 1)).1 + 1 ∧ (c (k + 1)).2 = (c k).2) := by
  let R := lam.cells \ mu.cells; let g (p : ℕ × ℕ) : ℤ := p.2 - p.1
  have st a (ha : a ∈ R) b (hb : b ∈ R) (e : g a = g b) (ab : a.1 < b.1) : False := by
    simp only [R, mem_sdiff, YoungDiagram.mem_cells] at ha hb
    have h1 := lam.up_left_mem ab (by dsimp only [g] at e; omega : a.2 + 1 ≤ b.2) hb.1
    have mk {u v} (l : (u, v) ∈ lam) (u1 : a.1 ≤ u) (v1 : a.2 ≤ v) : (u, v) ∈ R :=
      mem_sdiff.2 ⟨(lam.mem_cells _).2 l, fun m => ha.2 (mu.up_left_mem u1 v1 ((mu.mem_cells _).1
        m))⟩
    exact h.2.2.1 a.1 a.2 ⟨mk ha.1 le_rfl le_rfl, mk (lam.up_left_mem le_rfl (by omega) h1)
      (by omega) le_rfl, mk (lam.up_left_mem (by omega) le_rfl h1) le_rfl (by omega),
      mk h1 (by omega) (by omega)⟩
  have inj : Set.InjOn g R := fun p hp q hq e => (lt_trichotomy p.1 q.1).elim
    (fun l => (st p hp q hq e l).elim) fun o => o.elim
      (fun h1 => Prod.ext h1 (by dsimp only [g] at e; omega)) fun l => (st q hq p hp e.symm l).elim
  let I := R.image g; have ic : I.card = n := (card_image_of_injOn inj).trans h.2.1
  let z := I.min' (card_pos.1 (ic ▸ hn))
  have cut (m : ℕ) : (∃ p ∈ R, g p = z + m) → m + 1 < n → ∃ p ∈ R, ∃ q ∈ R, AreAdjCells p q ∧
      g p = z + m ∧ g q = z + (m + 1 : ℕ) := fun ⟨w, hw, gw⟩ _ => by
    rcases h.2.2.2 (R.filter (g · ≤ z + m)) (filter_subset _ R) ⟨w, mem_filter.2 ⟨hw, gw.le⟩⟩
      (by_contra fun he => by
        have su := sdiff_eq_empty_iff_subset.1 (not_nonempty_iff_eq_empty.1 he)
        have cl := card_le_card (s := I) (t := (range (m + 1)).image fun t : ℕ => z + t) fun _ y =>
          by
          rcases mem_image.1 y with ⟨p, hp, rfl⟩
          have : 0 ≤ g p - z := sub_nonneg.2 (I.min'_le _ (mem_image_of_mem g hp))
          have := (mem_filter.1 (su hp)).2
          exact mem_image.2 ⟨(g p - z).toNat, mem_range.2 (by omega), by omega⟩
        have gi : Function.Injective fun t : ℕ => z + (t : ℤ) :=
          fun _ _ e => Int.ofNat.inj (add_left_cancel e)
        rw [ic, card_image_of_injective _ gi, card_range] at cl; omega) with ⟨p, pA, q, qA, aj⟩
    have ⟨pR, _⟩ := mem_filter.1 pA; have ⟨qR, nq⟩ := mem_sdiff.1 qA
    have : z + m < g q := not_le.1 (nq <| mem_filter.2 ⟨qR, ·⟩)
    have : g q = g p + 1 ∨ g p = g q + 1 := by
      rcases aj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [g] <;> omega
    exact ⟨p, pR, q, qR, aj, by omega, by omega⟩
  have mI k : k < n → ∃ p ∈ R, g p = z + k := by
    induction k with
    | zero =>
      exact fun _ => by simpa only [I, mem_image, Nat.cast_zero, add_zero] using I.min'_mem _
    | succ m ih =>
      exact fun hk => let ⟨_, _, q, qR, _, _, gq⟩ := cut m (ih (by omega)) hk; ⟨q, qR, gq⟩
  let c k := if hk : k < n then (mI k hk).choose else (0, 0)
  have hc k (hk : k < n) : c k ∈ R ∧ g (c k) = z + k := by
    simp only [c, dif_pos hk]; exact (mI k hk).choose_spec
  have Re : (range n).image c = R := eq_of_subset_of_card_le
    (fun _ x => by rcases mem_image.1 x with ⟨k, hk, rfl⟩; exact (hc k (mem_range.1 hk)).1)
    (by rw [h.2.1, card_image_of_injOn fun u hu v hv e => Int.ofNat.inj (add_left_cancel
      (((hc u (mem_range.1 hu)).2.symm.trans (congrArg g e)).trans (hc v (mem_range.1 hv)).2)),
      card_range])
  refine ⟨z, c, hc, fun p (hp : p ∈ R) => by
      rcases mem_image.1 (Re.symm ▸ hp) with ⟨k, hk, e⟩; exact ⟨k, mem_range.1 hk, e⟩,
    fun k h1 => ?_⟩
  have hk := Nat.lt_of_succ_lt h1; rcases cut k ⟨_, hc k hk⟩ h1 with ⟨p, pR, q, qR, aj, gp, gq⟩
  rw [inj (hc k hk).1 pR ((hc k hk).2.trans gp.symm),
    inj (hc _ h1).1 qR ((hc _ h1).2.trans gq.symm)]
  dsimp only [g] at gp gq; rcases aj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
open Finset in
private lemma mc1_skew_fwd {n L : ℕ} (hn : 1 ≤ n) {mu lam : YoungDiagram} (hL : lam.colLen 0 ≤ L)
    (hr : IsSkewRibbon n mu lam) : mu.colLen 0 ≤ L ∧ ∃ b, mc1_b n L b mu lam := by
  have mR {p} : p ∈ lam.cells \ mu.cells ↔ p ∈ lam ∧ p ∉ mu := by
    simp only [mem_sdiff, YoungDiagram.mem_cells]
  refine ⟨(mc1_z hr.1).trans hL, ?_⟩; rcases mc1_Z hn hr with ⟨_, c, hc, sj, st⟩
  have mo {a b} (ab : a ≤ b) (bn : b < n) : (c b).1 ≤ (c a).1 ∧ (c a).2 ≤ (c b).2 :=
    (eq_or_lt_of_le ab).elim (· ▸ ⟨le_rfl, le_rfl⟩) fun l =>
      mc1_R (R := fun a b => (c b).1 ≤ (c a).1 ∧ (c a).2 ≤ (c b).2)
        (fun u v => ⟨v.1.trans u.1, u.2.trans v.2⟩)
        (fun k hk => by rcases st k hk with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) l bn
  have lr k (hk : k < n) (up : ∀ s, k < s → s < n → (c s).1 < (c k).1) :
      lam.rowLen (c k).1 = (c k).2 + 1 := by
    have ⟨hl, hm⟩ := mR.1 (hc k hk).1; have := lam.mem_iff_lt_rowLen.1 hl; by_contra
    refine hm (mu.up_left_mem le_rfl (Nat.le_succ _) (by_contra fun m' => ?_))
    rcases sj _ (mR.2 ⟨lam.mem_iff_lt_rowLen.2 (by omega), m'⟩) with ⟨s, hs, e⟩
    by_cases sk : s ≤ k
    · have := (mo sk hk).2; rw [e] at this; omega
    · have := up s (not_le.1 sk) hs; rw [e] at this; omega
  have mr k (hk : k < n) (dn : ∀ s < k, (c k).1 < (c s).1) : mu.rowLen (c k).1 = (c k).2 := by
    have ⟨hl, hm⟩ := mR.1 (hc k hk).1; have := mt mu.mem_iff_lt_rowLen.2 hm
    refine (Nat.eq_zero_or_pos (c k).2).elim (by omega) fun _ => ?_
    have := mu.mem_iff_lt_rowLen.1 <| by_contra fun nm => by
      rcases sj _ (mR.2 ⟨lam.up_left_mem le_rfl (Nat.sub_le _ 1) hl, nm⟩) with ⟨s, hs, e⟩
      by_cases sk : s < k
      · have := dn s sk; rw [e] at this; omega
      · have := (mo (not_lt.1 sk) hs).2; rw [e] at this; omega
    omega
  let t := c 0; let d := c (n - 1)
  have tL : t.1 < L := (lam.mem_iff_lt_colLen.1
    (lam.up_left_mem le_rfl zero_le (mR.1 (hc 0 hn).1).1)).trans_le hL
  have dt := (mo zero_le (by omega : n - 1 < n)).1; have dL : d.1 < L := dt.trans_lt tL
  have mid i (i1 : d.1 ≤ i) (i2 : i < t.1) : mu.rowLen i + 1 = lam.rowLen (i + 1) := by
    let S := (range n).filter fun m => i < (c m).1
    have sn : S.Nonempty := ⟨0, mem_filter.2 ⟨mem_range.2 hn, i2⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, S.max' sn = k := ⟨_, rfl⟩
    have ⟨kr, ik⟩ := mem_filter.1 (hk ▸ S.max'_mem sn)
    have k1 : k + 1 < n := lt_of_le_of_ne (mem_range.1 kr) fun _ =>
      i1.not_gt (by change i < (c (n - 1)).1; rwa [show n - 1 = k by omega])
    have ni : (c (k + 1)).1 ≤ i := not_lt.1 fun g =>
      (lt_add_one k).not_ge (hk ▸ S.le_max' _ (mem_filter.2 ⟨mem_range.2 k1, g⟩))
    rcases st k k1 with ⟨e1, _⟩ | ⟨e1, e2⟩; · omega
    have r1 := lr k (by omega) fun s ks hs => by have := (mo (a := k + 1) ks hs).1; omega
    have r2 := mr (k + 1) k1 fun s sk => by have := (mo (by omega : s ≤ k) (by omega)).1; omega
    rw [show (c k).1 = i + 1 by omega] at r1
    rw [show (c (k + 1)).1 = i by omega, e2] at r2; omega
  have out i (_ : i < d.1 ∨ t.1 < i) : mu.rowLen i = lam.rowLen i :=
    le_antisymm (le_iff_rowLen_le.1 hr.1 i) <| not_lt.1 fun g => by
      rcases sj _ (mR.2 ⟨lam.mem_iff_lt_rowLen.2 g, (lt_irrefl _ <| mu.mem_iff_lt_rowLen.1 ·)⟩) with
        ⟨k, hk, e⟩
      have a := (mo (a := k) (b := n - 1) (by omega) (by omega)).1; have b := (mo zero_le hk).1
      rw [e] at a b; change d.1 ≤ i at a; change i ≤ t.1 at b; omega
  let b := betaFun lam L d.1; have bm : b ∈ betaSetAt lam L := mc1_f dL
  have bn : n ≤ b ∧ b - n = betaFun mu L t.1 := by
    have ct := (hc 0 hn).2; have cd := (hc (n - 1) (by omega)).2
    have e : d.2 + 1 + t.1 = t.2 + d.1 + n := by
      change (t.2 : ℤ) - t.1 = _ at ct; change (d.2 : ℤ) - d.1 = _ at cd; omega
    have l1 := lr (n - 1) (by omega) fun _ _ _ => by omega
    have m1 := mr 0 hn fun _ => by omega
    change lam.rowLen d.1 = d.2 + 1 at l1; change mu.rowLen t.1 = t.2 at m1
    simp only [b, betaFun, l1, m1]; omega
  have hs := eq_of_subset_of_card_le (s := betaSetAt mu L)
    (t := insert (b - n) ((betaSetAt lam L).erase b)) (fun _ x => by
      rcases mem_image.1 x with ⟨i, ir, rfl⟩; rw [mem_range] at ir
      by_cases ho : i < d.1 ∨ t.1 < i
      · simp only [betaFun, out i ho]; exact mem_insert_of_mem (mem_erase.2
          ⟨ho.elim (fun l => (betaFun_strictAnti l dL).ne')
            fun g => (betaFun_strictAnti (dt.trans_lt g) ir).ne, mc1_f ir⟩)
      · refine (eq_or_lt_of_le (by omega : i ≤ t.1)).elim
          (fun e => e ▸ bn.2.symm ▸ mem_insert_self _ _) fun l => ?_
        rw [show betaFun mu L i = betaFun lam L (i + 1) by
          have := mid i (by omega) l; unfold betaFun; omega]
        exact mem_insert_of_mem (mem_erase.2 ⟨(betaFun_strictAnti (by omega) (by omega)).ne,
          mc1_f (by omega)⟩))
    ((card_insert_le _ _).trans (by
      rw [card_erase_of_mem bm, card_betaSetAt, card_betaSetAt]; omega))
  refine ⟨b, bm, bn.1, fun m => ?_, hs⟩; have h1 := card_betaSetAt mu L
  rw [hs, insert_eq_of_mem (mem_erase.2 ⟨by omega, m⟩), card_erase_of_mem bm, card_betaSetAt] at h1
  omega
open Finset in
private lemma mc1_A {n L b : ℕ} (_ : 1 ≤ n) {mu lam : YoungDiagram}
    (hL : lam.colLen 0 ≤ L) (hmL : mu.colLen 0 ≤ L) (d : mc1_b n L b mu lam) :
    ∃ a c, a ≤ c ∧ c < L ∧ betaFun lam L a = b ∧ betaFun mu L c = b - n ∧
      mu.rowLen a < lam.rowLen a ∧ mu.rowLen c < lam.rowLen c ∧ mu ≤ lam ∧
      (∀ i, i < a ∨ c < i → mu.rowLen i = lam.rowLen i) ∧
      ∀ i, a ≤ i → i < c → mu.rowLen i + 1 = lam.rowLen (i + 1) := by
  rcases d with ⟨hb, _, nt, hs⟩; rcases mem_image.1 hb with ⟨a, ar, be⟩
  let S := (range L).filter (b - n < betaFun lam L ·)
  have m0 : a ∈ S := mem_filter.2 ⟨ar, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, S.max' ⟨a, m0⟩ = c := ⟨_, rfl⟩
  have ⟨cr, gc⟩ := mem_filter.1 (hc ▸ S.max'_mem ⟨a, m0⟩)
  have ac : a ≤ c := hc ▸ S.le_max' a m0; have cL := mem_range.1 cr
  have gl j (h : j ≤ c) : b - n < betaFun lam L j :=
    (eq_or_lt_of_le h).elim (· ▸ gc) (gc.trans <| betaFun_strictAnti · cL)
  have lg j (h : c < j) (jL : j < L) : betaFun lam L j < b - n := lt_of_le_of_ne
    (not_lt.1 fun g => h.not_ge (hc ▸ S.le_max' j (mem_filter.2 ⟨mem_range.2 jL, g⟩)))
    (nt <| · ▸ mc1_f jL)
  let f i := if i < a then betaFun lam L i else if i < c then betaFun lam L (i + 1)
    else if i = c then b - n else betaFun lam L i
  have mb : ∀ i < L, betaFun mu L i = f i := mc1_O (f := f)
    (fun _ _ => mc1_R (R := fun u v => f v < f u) (fun u v => v.trans u) fun x hx => by
      dsimp only [f]
      by_cases v0 : x + 1 < a
      · simp only [if_pos v0, if_pos (by omega : x < a)]; exact betaFun_strictAnti (lt_add_one x) hx
      · rw [if_neg v0]; by_cases v1 : x + 1 < c
        · rw [if_pos v1]; split_ifs; exacts [betaFun_strictAnti (by omega) (by omega),
            betaFun_strictAnti (by omega) (by omega), by omega, by omega]
        · rw [if_neg v1]; by_cases v2 : x + 1 = c
          · rw [if_pos v2]; split_ifs; exacts [gl _ (by omega), gl _ (by omega), by omega, by omega]
          · rw [if_neg v2]; split_ifs; exacts [by omega, by omega, lg _ (by omega) hx,
              betaFun_strictAnti (lt_add_one x) hx])
    fun i hi => by
      rw [hs]
      have ie {k} (ne : k ≠ a) (kL : k < L) : betaFun lam L k ∈ insert (b - n) (_ : Finset ℕ) :=
        mem_insert_of_mem (mem_erase.2 ⟨fun e => ne ((mc1_k fun _ _ => betaFun_strictAnti).1
          (mem_range.2 kL) ar (e.trans be.symm)), mc1_f kL⟩)
      dsimp only [f]; split_ifs
      exacts [ie (by omega) hi, ie (by omega) (by omega), mem_insert_self _ _, ie (by omega) hi]
  have b1 : betaFun mu L c = b - n := by rw [mb c cL]; dsimp only [f]; split_ifs <;> omega
  have l1 : mu.rowLen c < lam.rowLen c := by unfold betaFun at b1 gc; omega
  have mid i (h1 : a ≤ i) (h2 : i < c) : mu.rowLen i + 1 = lam.rowLen (i + 1) := by
    have := mb i (h2.trans cL); simp only [f, not_lt.2 h1, h2, if_false, if_true, betaFun] at this
    omega
  have out i (_ : i < a ∨ c < i) : mu.rowLen i = lam.rowLen i := if iL : i < L then by
      have := mb i iL; dsimp only [f] at this; split_ifs at this <;> unfold betaFun at this <;>
        omega
    else by rw [colLen_zero_le_iff.1 hmL i (not_lt.1 iL), colLen_zero_le_iff.1 hL i (not_lt.1 iL)]
  have rl i (h1 : a ≤ i) (h2 : i < c) : mu.rowLen i < lam.rowLen i := by
    have := mid i h1 h2; have := lam.rowLen_anti i (i + 1) (Nat.le_succ i); omega
  exact ⟨a, c, ac, cL, be, b1, (eq_or_lt_of_le ac).elim (· ▸ l1) (rl a le_rfl), l1,
    le_iff_rowLen_le.2 fun i => if h : i < a ∨ c < i then (out i h).le else
      (eq_or_lt_of_le (by omega : i ≤ c)).elim (· ▸ l1.le) fun l => (rl i (by omega) l).le,
    out, mid⟩
open Finset YoungDiagram in
private lemma isSkewRibbon_iff_betaDrop {n : ℕ} (hn : 1 ≤ n) {mu lam : YoungDiagram}
    {L : ℕ} (hL : lam.colLen 0 ≤ L) : IsSkewRibbon n mu lam ↔ mu.colLen 0 ≤ L ∧
      ∃ b ∈ betaSetAt lam L, n ≤ b ∧ b - n ∉ betaSetAt lam L ∧
        betaSetAt mu L = insert (b - n) ((betaSetAt lam L).erase b) := by
  refine ⟨mc1_skew_fwd hn hL, fun ⟨hmL, b, d⟩ => ?_⟩
  rcases mc1_A hn hL hmL d with ⟨i₀, i₁, _, _, _, _, hlt₀, _, hle, out, mid⟩
  let R := lam.cells \ mu.cells
  have mR : ∀ {i j}, (i, j) ∈ R ↔ mu.rowLen i ≤ j ∧ j < lam.rowLen i := by
    simp only [R, mem_sdiff, mem_cells, mem_iff_lt_rowLen, not_lt, and_comm, implies_true]
  have s1 := mc1_u lam hL; have s2 := mc1_u mu hmL
  rw [d.2.2.2, sum_insert fun m => d.2.2.1 (mem_of_mem_erase m)] at s2
  have se := add_sum_erase _ id d.1; dsimp only [id] at se
  have sb := cells_subset_iff.2 hle; have := card_le_card sb; have := d.2.1
  refine ⟨hle, (card_sdiff_of_subset sb).trans (by omega), fun i j ⟨h0, _, _, h3⟩ => by
      rw [mR] at h0 h3
      by_cases h1 : i < i₀
      · have := out i (.inl h1); omega
      · by_cases h2 : i < i₁
        · have := mid i (not_lt.1 h1) h2; omega
        · have := out (i + 1) (.inr (by omega)); omega,
    fun A hAR ⟨u, uA⟩ ⟨v, vA⟩ => by_contra fun ct => ?_⟩
  let tj := lam.rowLen i₀ - 1
  have bd : ∀ {i j}, (i, j) ∈ R → i₀ ≤ i ∧ i ≤ i₁ ∧ j ≤ tj := fun {i j} hp => by
    rw [mR] at hp; have a : i₀ ≤ i := not_lt.1 fun g => by have := out i (.inl g); omega
    have := lam.rowLen_anti i₀ i a
    exact ⟨a, not_lt.1 fun g => by have := out i (.inr g); omega, by omega⟩
  have hf : ∀ k, ∀ p ∈ R, k = tj + p.1 - (i₀ + p.2) → (p ∈ A ↔ (i₀, tj) ∈ A) := fun k => by
    induction k with
    | zero =>
      intro ⟨i, j⟩ hp hk; have ⟨_, _, _⟩ := bd hp; dsimp only at hk
      obtain ⟨rfl, rfl⟩ : i = i₀ ∧ j = tj := ⟨by omega, by omega⟩; rfl
    | succ k ih =>
      intro ⟨i, j⟩ hp hk; have ⟨_, _, _⟩ := bd hp; have ⟨_, j2⟩ := mR.1 hp; dsimp only at hk
      have ⟨q, qR, aj, ns, qk⟩ : ∃ q ∈ R, AreAdjCells (i, j) q ∧ AreAdjCells q (i, j) ∧
          k = tj + q.1 - (i₀ + q.2) :=
        if jn : j + 1 < lam.rowLen i then
          have : j + 1 ≤ tj := by have := lam.rowLen_anti i₀ i (by omega); omega
          ⟨(i, j + 1), mR.2 ⟨by omega, jn⟩, .inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), by omega⟩
        else by
          have : i₀ < i := by by_contra; obtain rfl : i = i₀ := (by omega); omega
          have e := Nat.sub_add_cancel (show 1 ≤ i by omega)
          have m' := mid (i - 1) (by omega) (by omega); rw [e] at m'
          exact ⟨(i - 1, j), mR.2 ⟨by omega, j2.trans_le (lam.rowLen_anti _ i (Nat.sub_le i 1))⟩,
            .inr (.inr (.inr ⟨e, rfl⟩)), .inr (.inr (.inl ⟨e, rfl⟩)), by omega⟩
      exact ⟨fun pA => (ih q qR qk).1 (by_contra fun qA => ct ⟨_, pA, q, mem_sdiff.2 ⟨qR, qA⟩, aj⟩),
        fun tA => by_contra fun pA => ct ⟨q, (ih q qR qk).2 tA, _, mem_sdiff.2 ⟨hp, pA⟩, ns⟩⟩
  exact (mem_sdiff.1 vA).2 ((hf _ v (mem_sdiff.1 vA).1 rfl).2 ((hf _ u (hAR uA) rfl).1 uA))
open YoungDiagram in
private lemma skewRibbon_head_tail_of_betaDrop {n : ℕ} (hn : 1 ≤ n) {mu lam : YoungDiagram}
    {L b : ℕ} (hL : lam.colLen 0 ≤ L) (hmL : mu.colLen 0 ≤ L)
    (hb_mem : b ∈ betaSetAt lam L) (hnb : n ≤ b) (hbn_not : b - n ∉ betaSetAt lam L)
    (hset : betaSetAt mu L = insert (b - n) ((betaSetAt lam L).erase b)) :
    ∃ i₀ i₁ : ℕ, i₀ ≤ i₁ ∧ i₁ < L ∧ betaFun lam L i₀ = b ∧ betaFun mu L i₁ = b - n ∧
      0 < lam.rowLen i₀ ∧ IsRibbonHead (lam.cells \ mu.cells) (i₀, lam.rowLen i₀ - 1) ∧
      IsRibbonTail (lam.cells \ mu.cells) (i₁, mu.rowLen i₁) := by
  rcases mc1_A hn hL hmL ⟨hb_mem, hnb, hbn_not, hset⟩ with
    ⟨i₀, i₁, h01, h1, b0, b1, l0, l1, _, out, _⟩
  have mR : ∀ {i j}, (i, j) ∈ lam.cells \ mu.cells ↔ mu.rowLen i ≤ j ∧ j < lam.rowLen i := by
    simp only [Finset.mem_sdiff, mem_cells, mem_iff_lt_rowLen, not_lt, and_comm, implies_true]
  refine ⟨i₀, i₁, h01, h1, b0, b1, Nat.zero_lt_of_lt l0,
    ⟨mR.2 ⟨by omega, by omega⟩, fun ⟨i, j⟩ q => ?_⟩, ⟨mR.2 ⟨le_rfl, l1⟩, fun ⟨i, j⟩ q => ?_⟩⟩
  · rw [mR] at q; have hi : i₀ ≤ i := not_lt.1 fun g => by have := out i (.inl g); omega
    have := lam.rowLen_anti i₀ i hi; exact ⟨hi, by omega⟩
  · rw [mR] at q; have hi : i ≤ i₁ := not_lt.1 fun g => by have := out i (.inr g); omega
    have := mu.rowLen_anti i i₁ hi; exact ⟨hi, by omega⟩
private def runnerQuotAt (n : ℕ) (lam : YoungDiagram) (L r : ℕ) : Finset ℕ :=
  ((betaSetAt lam L).filter (fun b => b % n = r)).image (fun b => b / n)
private lemma mc1_d {n r : ℕ} (hr : r < n) (q : ℕ) : (q * n + r) % n = r ∧ (q * n + r) / n = q :=
  ⟨by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr],
   by rw [mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, add_zero]⟩
private lemma mc1_a {n L r q : ℕ} (hr : r < n) {lam : YoungDiagram} :
    q ∈ runnerQuotAt n lam L r ↔ q * n + r ∈ betaSetAt lam L := by
  simp only [runnerQuotAt, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨b, ⟨hb, m⟩, e⟩ => e ▸ by rwa [mul_comm, ← m, Nat.div_add_mod],
    fun h => ⟨q * n + r, ⟨h, (mc1_d hr q).1⟩, (mc1_d hr q).2⟩⟩
private lemma mc1_i {n r q m : ℕ} (hr : r < n) : q * n + r < m * n ↔ q < m :=
  ⟨fun h => not_le.1 fun g => by have := Nat.mul_le_mul_right n g; omega, fun h => by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega⟩
open Finset in
private lemma betaSetAt_add (lam : YoungDiagram) {L : ℕ} (hL : lam.colLen 0 ≤ L) (d : ℕ) :
    betaSetAt lam (L + d) = (betaSetAt lam L).image (· + d) ∪ Finset.range d :=
  Finset.ext fun x => by
    simp only [betaSetAt, betaFun, mem_image, mem_range, mem_union]
    refine ⟨?_, fun h => h.elim (fun ⟨_, ⟨i, hi, e⟩, e'⟩ => ⟨i, by omega, by omega⟩)
      fun _ => ⟨L + d - 1 - x, by omega, by rw [colLen_zero_le_iff.1 hL _ (by omega)]; omega⟩⟩
    rintro ⟨i, hi, rfl⟩
    by_cases iL : i < L
    · exact .inl ⟨lam.rowLen i + (L - 1 - i), ⟨i, iL, rfl⟩, by omega⟩
    · rw [colLen_zero_le_iff.1 hL i (not_lt.1 iL)]; exact .inr (by omega)
open Finset in
private lemma isNQuotient_iff_at {n : ℕ} (hn : 1 ≤ n) (lam : YoungDiagram)
    (quot : Fin n → YoungDiagram) {m : ℕ} (hL : lam.colLen 0 ≤ m * n) : IsNQuotient n lam quot ↔
      ∀ r : Fin n, runnerQuotAt n lam (m * n) r.1 =
          betaSetAt (quot r) (runnerQuotAt n lam (m * n) r.1).card ∧
        (quot r).colLen 0 ≤ (runnerQuotAt n lam (m * n) r.1).card := by
  let P a (r : Fin n) (mu : YoungDiagram) := runnerQuotAt n lam (a * n) r.1 =
    betaSetAt mu (runnerQuotAt n lam (a * n) r.1).card ∧
    mu.colLen 0 ≤ (runnerQuotAt n lam (a * n) r.1).card
  have sh : ∀ a k, lam.colLen 0 ≤ a * n → ∀ r mu, P a r mu ↔ P (a + k) r mu := fun a k ha r mu => by
    let Q := runnerQuotAt n lam (a * n) r.1
    have ru : runnerQuotAt n lam ((a + k) * n) r.1 = Q.image (· + k) ∪ range k := Finset.ext fun q
        => by
      simp only [Q, add_mul, mc1_a r.2, betaSetAt_add lam ha, mem_union, mem_image, mem_range,
        mc1_i r.2]
      refine or_congr ⟨fun ⟨b, hb, e⟩ => ?_, fun ⟨u, hu, e⟩ =>
        ⟨u * n + r.1, hu, by rw [← e, add_mul, add_right_comm]⟩⟩ Iff.rfl
      have kq : k ≤ q := not_lt.1 fun l => by have := (mc1_i r.2).2 l; omega
      have : (q - k) * n + k * n = q * n := by rw [← add_mul, Nat.sub_add_cancel kq]
      exact ⟨q - k, (show (q - k) * n + r.1 = b by omega) ▸ hb, Nat.sub_add_cancel kq⟩
    have rc : (runnerQuotAt n lam ((a + k) * n) r.1).card = Q.card + k := by
      rw [ru, card_union_of_disjoint (disjoint_left.2 fun _ x y => by
        rcases mem_image.1 x with ⟨_, _, rfl⟩; have := mem_range.1 y; omega),
        card_image_of_injective _ (add_left_injective k), card_range]
    dsimp only [P]; rw [rc, ru]
    refine ⟨fun ⟨hQ, hc⟩ => ⟨by rw [betaSetAt_add mu hc, ← hQ], Nat.le_add_right_of_le hc⟩,
      fun ⟨hk, ck⟩ => ?_⟩
    rcases mc1_l Q with ⟨nu, ⟨hB, hc⟩, _⟩
    exact eq_of_betaSetAt_eq (hk.symm.trans (by rw [betaSetAt_add nu hc, hB])) ck
      (Nat.le_add_right_of_le hc) ▸ ⟨hB.symm, hc⟩
  let m₀ := lam.colLen 0 / n + 1; refine forall_congr' fun r => ?_
  exact if h : m₀ ≤ m then show P m₀ r _ ↔ P m r _ by
      rw [show m = m₀ + (m - m₀) by omega]; exact sh m₀ _ (colLen_lt_abacusLen hn lam).le r _
    else show P m₀ r _ ↔ P m r _ by
      rw [show m₀ = m + (m₀ - m) by omega]; exact (sh m _ hL r _).symm
private lemma mc1_c {n b : ℕ} : b / n * n + b % n = b := by rw [mul_comm, Nat.div_add_mod]
private lemma mc1_v {n b : ℕ} (hn : 1 ≤ n) (nb : n ≤ b) :
    1 ≤ b / n ∧ (b / n - 1) * n + b % n = b - n := by
  have q : 1 ≤ b / n := (Nat.le_div_iff_mul_le hn).2 (by simpa only [one_mul] using nb)
  have := Nat.mul_le_mul_right n q; have := @mc1_c n b; exact ⟨q, by rw [Nat.sub_mul]; omega⟩
private lemma mc1_B {n L b : ℕ} {w : YoungDiagram} (hb : b ∈ betaSetAt w L) (nb : n ≤ b)
    (nt : b - n ∉ betaSetAt w L) : ∃ u, u.colLen 0 ≤ L ∧ mc1_b n L b u w := by
  rcases mc1_l (insert (b - n) ((betaSetAt w L).erase b)) with ⟨u, ⟨hB, hc⟩, _⟩
  rw [mc1_P hb nt, card_betaSetAt] at hB hc; exact ⟨u, hc, hb, nb, nt, hB⟩
private lemma mc1_S {k L : ℕ} {nu : ℕ → YoungDiagram} (hL : (nu k).colLen 0 ≤ L)
    (st : ∀ s < k, nu s ≤ nu (s + 1)) : ∀ s ≤ k, (nu s).colLen 0 ≤ L := fun s hs => by
  induction e : k - s generalizing s with
  | zero => exact (by omega : s = k) ▸ hL
  | succ _ ih => exact (mc1_z (st s (by omega))).trans (ih (s + 1) (by omega) (by omega))
open Finset in
private lemma mc1_C {n L b r : ℕ} (hr : r < n) {mu lam : YoungDiagram} (nb : n ≤ b)
    (hs : betaSetAt mu L = insert (b - n) ((betaSetAt lam L).erase b)) :
    runnerQuotAt n mu L r = if b % n = r then insert (b / n - 1) ((runnerQuotAt n lam L r).erase
      (b / n)) else runnerQuotAt n lam L r := Finset.ext fun q => by
  have hp := Nat.zero_lt_of_lt hr; have bn := (mc1_v hp nb).2; have ⟨mq, dq⟩ := mc1_d hr q
  split_ifs with br <;> simp only [mc1_a hr, hs, mem_insert, mem_erase]
  · have eq u : q * n + r = u * n + r ↔ q = u :=
      ⟨fun e => by rw [← dq, e, (mc1_d hr u).2], (· ▸ rfl)⟩
    rw [← bn, br, eq, ne_eq, ne_eq, show q * n + r = b ↔ q = b / n by
      have eb : b = b / n * n + r := br ▸ (@mc1_c n b).symm
      exact ⟨fun h => (eq _).1 (h.trans eb), fun h => (eq _).2 h ▸ eb.symm⟩]
  · refine ⟨fun h => h.elim (fun e => (br ?_).elim) And.right, fun h => .inr ⟨(br <| · ▸ mq), h⟩⟩
    simpa only [(mc1_d (Nat.mod_lt b hp) _).1, mq] using congrArg (· % n) (bn.trans e.symm)
private lemma mc1_D {n L r : ℕ} (hn : 1 ≤ n) (hr : r < n) {mu lam : YoungDiagram}
    (hL : lam.colLen 0 ≤ L) (h : IsSkewRibbon n mu lam) :
    (runnerQuotAt n mu L r).card = (runnerQuotAt n lam L r).card := by
  rcases (isSkewRibbon_iff_betaDrop hn hL).1 h with ⟨_, b, hb, nb, nt, hs⟩
  rw [mc1_C hr nb hs]; split_ifs with br; swap; · rfl
  exact mc1_P ((mc1_a hr).2 (by rwa [← br, mc1_c]))
    fun m => nt (by have := (mc1_a hr).1 m; rwa [← br, (mc1_v hn nb).2] at this)
private lemma runnerQuotAt_bot {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {r : ℕ} (hr : r < n) :
    runnerQuotAt n ⊥ (m * n) r = Finset.range m :=
  let _ := hn; Finset.ext fun _ => by
    simp only [mc1_a hr, mc1_t, Finset.mem_range, mc1_i hr]
private lemma mc1_T {n k L r : ℕ} (hn : 1 ≤ n) (hr : r < n) {nu : ℕ → YoungDiagram}
    (hc : ∀ s ≤ k, (nu s).colLen 0 ≤ L) (st : ∀ s < k, IsSkewRibbon n (nu s) (nu (s + 1))) :
    (runnerQuotAt n (nu k) L r).card = (runnerQuotAt n (nu 0) L r).card := by
  induction k with
  | zero => rfl
  | succ s ih =>
    exact (mc1_D hn hr (hc _ le_rfl) (st s (lt_add_one s))).symm.trans
      (ih (fun t ht => hc t (by omega)) fun t ht => st t (by omega))
open Finset in
private lemma hasEmptyNCore_iff_runners_at {n : ℕ} (hn : 1 ≤ n) (lam : YoungDiagram)
    {m : ℕ} (hL : lam.colLen 0 ≤ m * n) :
    HasEmptyNCore n lam ↔ ∀ r : ℕ, r < n → (runnerQuotAt n lam (m * n) r).card = m := by
  refine ⟨fun ⟨k, nu, h0, hk, st⟩ r hr => by
    rw [← hk, mc1_T hn hr (mc1_S (hk.symm ▸ hL) fun s h => (st s h).1) st, h0,
      runnerQuotAt_bot hn m hr, card_range], ?_⟩
  suffices ∀ c (u : YoungDiagram), u.cells.card = c → u.colLen 0 ≤ m * n →
      (∀ r < n, (runnerQuotAt n u (m * n) r).card = m) → HasEmptyNCore n u from this _ lam rfl hL
  intro c; induction c using Nat.strong_induction_on with | h _ ih =>
  intro u rfl mL mb; by_cases bt : u = ⊥
  · exact bt ▸ ⟨0, fun _ => ⊥, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · have ⟨b, hb, nb, nt⟩ : ∃ b ∈ betaSetAt u (m * n), n ≤ b ∧ b - n ∉ betaSetAt u (m * n) :=
      by_contra fun ha => bt <| eq_of_betaSetAt_eq ((eq_of_subset_of_card_le (fun b hb => by
        have hr := Nat.mod_lt b hn
        have dn q : q * n + b % n ∈ betaSetAt u (m * n) → ∀ j ≤ q, j * n + b % n ∈ betaSetAt u (m *
            n) := by
          induction q with
          | zero => exact fun h _ j0 => Nat.eq_zero_of_le_zero j0 ▸ h
          | succ q iq =>
            exact fun h j hj => (eq_or_lt_of_le hj).elim (· ▸ h) fun l => iq
              (by_contra fun nm => ha ⟨_, h, by rw [Nat.succ_mul]; omega,
                by rwa [Nat.succ_mul, add_right_comm, Nat.add_sub_cancel]⟩) j (by omega)
        have cc := card_le_card (s := range (b / n + 1)) (t := runnerQuotAt n u (m * n) (b % n))
          fun j hj => (mc1_a hr).2 (dn _ ((@mc1_c n b).symm ▸ hb) j
            (by have := mem_range.1 hj; omega))
        rw [card_range, mb _ hr] at cc; exact mem_range.2 (@mc1_c n b ▸ (mc1_i hr).2 cc))
        (by rw [card_range, card_betaSetAt])).trans (mc1_t _).symm) mL mc1_s
    rcases mc1_B hb nb nt with ⟨v, vc, d⟩
    have rb := (isSkewRibbon_iff_betaDrop hn mL).2 ⟨vc, b, d⟩
    have sl := YoungDiagram.cells_subset_iff.2 rb.1; have c1 := rb.2.1
    rw [card_sdiff_of_subset sl] at c1; have := card_le_card sl
    rcases ih _ (by omega) v rfl vc fun r hr => (mc1_D hn hr mL rb).trans (mb r hr) with
      ⟨k, nu, h0, hk, st⟩
    exact ⟨k + 1, fun s => if s ≤ k then nu s else u, by simp only [zero_le, if_true, h0],
      if_neg (by omega), fun s hs => (Nat.lt_succ_iff_lt_or_eq.1 hs).elim
        (fun l => by simp only [if_pos l.le, if_pos (by omega : s + 1 ≤ k)]; exact st s l)
        fun e => by subst e; simp only [if_pos le_rfl, if_neg (by omega : ¬s + 1 ≤ s), hk]; exact
          rb⟩
private lemma mc1_E {n : ℕ} (r : Fin n) : Function.Injective fun q => q * n + r.1 :=
  fun _ _ e => by simpa only [(mc1_d r.2 _).2] using congrArg (· / n) e
open Finset in
private lemma mc1_U {n : ℕ} {f : Fin n → Finset ℕ} :
    ∀ r₁ ∈ (Finset.univ : Finset (Fin n)), ∀ r₂ ∈ (Finset.univ : Finset (Fin n)), r₁ ≠ r₂ →
      Disjoint ((f r₁).image fun q => q * n + r₁.1) ((f r₂).image fun q => q * n + r₂.1) :=
  fun r₁ _ r₂ _ ne => disjoint_left.2 fun _ a b => by
    rcases mem_image.1 a with ⟨q₁, _, rfl⟩; rcases mem_image.1 b with ⟨q₂, _, e⟩
    exact ne (Fin.ext (by simpa only [(mc1_d r₂.2 q₂).1, (mc1_d r₁.2 q₁).1] using
      (congrArg (· % n) e).symm))

open Finset in
/-- Nakayama abacus runner-balance criterion, unique `n`-quotient, and size formula. -/
theorem nakayama_abacus_core_quotient {n : ℕ} (hn : 1 ≤ n) (lam : YoungDiagram) :
    (HasEmptyNCore n lam ↔ ∀ r : ℕ, r < n → (runnerQuotSet n lam r).card = abacusLen n lam / n) ∧
    (∃! quot : Fin n → YoungDiagram, IsNQuotient n lam quot) ∧ (∀ quot : Fin n → YoungDiagram,
      HasEmptyNCore n lam → IsNQuotient n lam quot →
      lam.cells.card = n * ∑ r : Fin n, (quot r).cells.card) := by
  let m := lam.colLen 0 / n + 1; have hm : lam.colLen 0 ≤ m * n := (colLen_lt_abacusLen hn lam).le
  refine ⟨Nat.mul_div_cancel m hn ▸ hasEmptyNCore_iff_runners_at hn lam hm,
    let ex r := mc1_l (runnerQuotSet n lam (r : Fin n).1)
    ⟨fun r => (ex r).choose, fun r => ⟨(ex r).choose_spec.1.1.symm, (ex r).choose_spec.1.2⟩,
      fun q hq => funext fun r => (ex r).choose_spec.2 (q r) ⟨(hq r).1.symm, (hq r).2⟩⟩,
    fun quot hc hq => ?_⟩
  have bl := (hasEmptyNCore_iff_runners_at hn lam hm).1 hc
  have qm := (isNQuotient_iff_at hn lam quot hm).1 hq; have hs := mc1_u lam hm
  rw [show betaSetAt lam (m * n) = univ.biUnion fun r : Fin n =>
    (runnerQuotAt n lam (m * n) r.1).image (· * n + r.1) from Finset.ext fun b => by
      simp only [mem_biUnion, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨⟨_, Nat.mod_lt b hn⟩, b / n, (mc1_a (Nat.mod_lt b hn)).2
        (mc1_c.symm ▸ h), mc1_c⟩, fun ⟨r, _, q, e⟩ => e ▸ (mc1_a r.2).1 q⟩,
    sum_biUnion mc1_U, mul_sum] at hs
  have ht (r : Fin n) : 2 * ∑ x ∈ (runnerQuotAt n lam (m * n) r.1).image (· * n + r.1), x =
      2 * n * (quot r).cells.card + (n * (m * (m - 1)) + m * (2 * r.1)) := by
    have qr := qm r; rw [bl r.1 r.2] at qr
    rw [sum_image fun _ _ _ _ e => mc1_E r e, sum_add_distrib, ← sum_mul, sum_const, smul_eq_mul,
      qr.1, card_betaSetAt, mul_add, ← mul_assoc, mul_comm _ n, mc1_u _ qr.2, mul_add,
      ← mul_assoc, mul_comm n 2, ← mul_assoc 2 m, mul_comm 2 m, mul_assoc m 2, add_assoc]
  simp_rw [ht, sum_add_distrib, ← mul_sum, sum_const, card_fin, smul_eq_mul] at hs
  rw [Fin.sum_univ_eq_sum_range (·) n, mc1_Q, show n * (m * (n * (m - 1))) + m * (n * (n - 1)) =
      m * n * (m * n - 1) by
    rw [show n * (m * (n * (m - 1))) + m * (n * (n - 1)) = m * n * (n * (m - 1) + (n - 1)) by
      rw [mul_add, mul_assoc m n (n - 1), mul_comm m n, mul_assoc n m]]
    refine congrArg (m * n * ·) ?_
    have : n ≤ m * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
    rw [mul_comm n, Nat.sub_mul, one_mul]; omega, mul_assoc 2 n] at hs; omega
open Finset in
private lemma betaSetAt_transpose (lam : YoungDiagram) {A B : ℕ}
    (hA : lam.colLen 0 ≤ A) (hB : lam.rowLen 0 ≤ B) : betaSetAt lam.transpose B =
      (Finset.range (A + B)) \ ((betaSetAt lam A).image (fun b => A + B - 1 - b)) := by
  have lA : ∀ b ∈ betaSetAt lam A, b < A + B := fun _ h => by
    rcases mem_image.1 h with ⟨i, hi, rfl⟩; have := mem_range.1 hi
    have := lam.rowLen_anti 0 i zero_le; unfold betaFun; omega
  refine eq_of_subset_of_card_le (fun _ hx => by
    rcases mem_image.1 hx with ⟨j, hj, rfl⟩; rw [mem_range] at hj
    have := lam.colLen_anti 0 j zero_le
    refine mem_sdiff.2 ⟨by rw [mem_range, betaFun, lam.rowLen_transpose]; omega, fun h2 => ?_⟩
    rcases mem_image.1 h2 with ⟨_, hb, e⟩; have bl := lA _ hb
    rcases mem_image.1 hb with ⟨i, hi, rfl⟩; rw [mem_range] at hi
    simp only [betaFun, lam.rowLen_transpose] at e bl
    by_cases m : (i, j) ∈ lam
    · have := lam.mem_iff_lt_rowLen.1 m; have := lam.mem_iff_lt_colLen.1 m; omega
    · have := mt lam.mem_iff_lt_rowLen.2 m; have := mt lam.mem_iff_lt_colLen.2 m; omega) ?_
  rw [card_sdiff_of_subset fun _ h => by
      rcases mem_image.1 h with ⟨b, hb, rfl⟩; have := lA b hb; exact mem_range.2 (by omega),
    card_range, card_image_of_injOn fun a ha b hb _ => by have := lA a ha; have := lA b hb; omega,
    card_betaSetAt, card_betaSetAt]; omega
private def mc1_g (n m : ℕ) (x : YoungDiagram) (r : Fin n) (Q : YoungDiagram) : Prop :=
  runnerQuotAt n x (m * n) r.1 = betaSetAt Q m ∧ Q.colLen 0 ≤ m
private lemma mc1_m {n m : ℕ} (hn : 1 ≤ n) {x : YoungDiagram} {q : Fin n → YoungDiagram}
    (hx : x.colLen 0 ≤ m * n) (c : HasEmptyNCore n x) (hq : IsNQuotient n x q) (r : Fin n) :
    mc1_g n m x r (q r) := by
  have h := (isNQuotient_iff_at hn x q hx).1 hq r
  rwa [(hasEmptyNCore_iff_runners_at hn x hx).1 c r.1 r.2] at h
private lemma mc1_F {n m : ℕ} (hn : 1 ≤ n) {x : YoungDiagram} {q : Fin n → YoungDiagram}
    (hx : x.colLen 0 ≤ m * n) (h : ∀ r, mc1_g n m x r (q r)) :
    HasEmptyNCore n x ∧ IsNQuotient n x q :=
  ⟨(hasEmptyNCore_iff_runners_at hn x hx).2 fun r hr => (h ⟨r, hr⟩).1.symm ▸ card_betaSetAt _ m,
   (isNQuotient_iff_at hn x q hx).2 fun r => by rw [(h r).1, card_betaSetAt]; exact ⟨rfl, (h r).2⟩⟩
private lemma mc1_V {n m : ℕ} (hn : 1 ≤ n) {u v : YoungDiagram} {q : Fin n → YoungDiagram}
    (hu : u.colLen 0 ≤ m * n) (hv : v.colLen 0 ≤ m * n)
    (a : ∀ r, mc1_g n m u r (q r)) (b : ∀ r, mc1_g n m v r (q r)) : u = v :=
  eq_of_betaSetAt_eq (Finset.ext fun x => by
    have hr := Nat.mod_lt x hn; have e1 := (a ⟨_, hr⟩).1; have e2 := (b ⟨_, hr⟩).1
    dsimp only at e1 e2; rw [← @mc1_c n x, ← mc1_a hr, ← mc1_a hr, e1, e2]) hu hv

open Finset in
/-- Empty-`n`-core bijection with `n`-quotients and conjugate quotient reversal under transpose. -/
theorem empty_core_quotient_bijection {n : ℕ} (hn : 1 ≤ n) : (∀ quot : Fin n → YoungDiagram,
      ∃! lam : YoungDiagram, HasEmptyNCore n lam ∧ IsNQuotient n lam quot) ∧
    (∀ (lam : YoungDiagram) (quot : Fin n → YoungDiagram),
      HasEmptyNCore n lam → IsNQuotient n lam quot → HasEmptyNCore n lam.transpose ∧
      IsNQuotient n lam.transpose (fun r : Fin n => (quot ⟨n - 1 - r.1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn Nat.one_pos)⟩).transpose)) := by
  refine ⟨fun quot => ?_, fun lam quot hc hq => ?_⟩
  · let m := univ.sup fun r : Fin n => (quot r).colLen 0
    rcases mc1_l (univ.biUnion fun r : Fin n =>
      (betaSetAt (quot r) m).image (· * n + r.1)) with ⟨lam, ⟨lB, lc⟩, _⟩
    rw [card_biUnion mc1_U, sum_congr rfl fun r _ =>
      (card_image_of_injective _ (mc1_E r)).trans (card_betaSetAt _ m),
      sum_const, card_fin, smul_eq_mul, mul_comm] at lB lc
    have h := mc1_F hn lc (q := quot) fun r => ⟨Finset.ext fun q => by
      simp only [mc1_a r.2, lB, mem_biUnion, mem_univ, true_and, mem_image]
      refine ⟨fun ⟨s, q', hq', e⟩ => ?_, (⟨r, q, ·, rfl⟩)⟩
      obtain rfl : s = r := Fin.ext (by
        simpa only [(mc1_d s.2 q').1, (mc1_d r.2 q).1] using congrArg (· % n) e)
      exact mc1_E s e ▸ hq', le_sup (f := fun s => (quot s).colLen 0) (mem_univ r)⟩
    refine ⟨lam, h, fun nu ⟨cn, qn⟩ => ?_⟩
    have lM : lam.colLen 0 ≤ (lam.colLen 0 + nu.colLen 0) * n :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hn)
    have nM : nu.colLen 0 ≤ (lam.colLen 0 + nu.colLen 0) * n :=
      (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hn)
    exact mc1_V hn nM lM (mc1_m hn nM cn qn) (mc1_m hn lM h.1 h.2)
  · let k := lam.colLen 0 + lam.rowLen 0 + 1
    have hA : lam.colLen 0 ≤ k * n := (by omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k hn)
    have hB : lam.rowLen 0 ≤ k * n := (by omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k hn)
    let rv (r : Fin n) : Fin n := ⟨n - 1 - r.1, by have := r.2; omega⟩
    have lb : ∀ b ∈ betaSetAt lam (k * n), b < (k + k) * n := fun _ hb => by
      rcases mem_image.1 hb with ⟨i, hi, rfl⟩; rw [add_mul k k]
      exact Nat.add_lt_add_of_le_of_lt ((lam.rowLen_anti 0 i zero_le).trans hB)
        ((Nat.sub_le _ i).trans_lt (Nat.sub_lt (zero_le.trans_lt (mem_range.1 hi)) Nat.one_pos))
    have ky : ∀ (r : Fin n) {q}, q < k + k →
        (k + k - 1 - q) * n + (rv r).1 + (q * n + r.1) + 1 = (k + k) * n := fun r {q} _ => by
      have h1 : (k + k - 1 - q + q + 1) * n = (k + k) * n := by congr 1; omega
      rw [add_mul, add_mul, one_mul] at h1; have := r.2; dsimp only [rv]; omega
    refine mc1_F hn (lam.colLen_transpose 0 ▸ hB) fun r => ?_
    have qr := mc1_m hn hA hc hq (rv r)
    have rw' : (quot (rv r)).rowLen 0 ≤ k := by
      have := (mc1_i (rv r).2).1 (lb _ ((mc1_a (rv r).2).1
        (qr.1.symm ▸ mc1_f (Nat.succ_pos _)))); unfold betaFun at this; omega
    refine ⟨?_, (quot (rv r)).colLen_transpose 0 ▸ rw'⟩
    rw [betaSetAt_transpose _ qr.2 rw', ← qr.1]; refine Finset.ext fun q => ?_
    simp only [mc1_a r.2, betaSetAt_transpose lam hA hB, mem_sdiff, mem_range,
      mem_image, ← add_mul, mc1_i r.2, mc1_a (rv r).2]
    exact and_congr_right fun ql => not_congr ⟨fun ⟨b, hb, _⟩ => by
        have := ky r ql; have := lb b hb
        exact ⟨k + k - 1 - q, (show (k + k - 1 - q) * n + (rv r).1 = b by omega) ▸ hb, by omega⟩,
      fun ⟨q', hq', _⟩ => by
        have := (mc1_i (rv r).2).1 (lb _ hq'); have := ky r ql
        rw [show q' = k + k - 1 - q by omega] at hq'; exact ⟨_, hq', by omega⟩⟩
private lemma mc1_G {mu lam : YoungDiagram} {m : ℕ} (hL : lam.colLen 0 ≤ m) :
    IsOrdinaryHorizStrip mu lam ↔ mu.colLen 0 ≤ m ∧ (∀ i < m, betaFun mu m i ≤ betaFun lam m i) ∧
      (∀ i, i + 1 < m → betaFun lam m (i + 1) < betaFun mu m i) :=
  ⟨fun ⟨hl, hi⟩ => ⟨(mc1_z hl).trans hL,
    fun i _ => by have := le_iff_rowLen_le.1 hl i; unfold betaFun; omega,
    fun i _ => by have := hi i; unfold betaFun; omega⟩,
   fun ⟨hm, hl, hi⟩ => ⟨le_iff_rowLen_le.2 fun i =>
      if h : i < m then by have := hl i h; unfold betaFun at this; omega
      else by rw [colLen_zero_le_iff.1 hm i (not_lt.1 h)]; exact zero_le,
    fun i => if h : i + 1 < m then by have := hi i h; unfold betaFun at this; omega
      else by rw [colLen_zero_le_iff.1 hL _ (not_lt.1 h)]; exact zero_le⟩⟩
open Finset in
private lemma beta_step_iff_head_order {n : ℕ} (hn : 1 ≤ n) {nu₀ nu₁ nu₂ : YoungDiagram}
    {L b₁ b₂ : ℕ} (hL₀ : nu₀.colLen 0 ≤ L) (hL₁ : nu₁.colLen 0 ≤ L) (hL₂ : nu₂.colLen 0 ≤ L)
    (hb₁ : b₁ ∈ betaSetAt nu₁ L) (hnb₁ : n ≤ b₁) (hnot₁ : b₁ - n ∉ betaSetAt nu₁ L)
    (hset₁ : betaSetAt nu₀ L = insert (b₁ - n) ((betaSetAt nu₁ L).erase b₁))
    (hb₂ : b₂ ∈ betaSetAt nu₂ L) (hnb₂ : n ≤ b₂) (hnot₂ : b₂ - n ∉ betaSetAt nu₂ L)
    (hset₂ : betaSetAt nu₁ L = insert (b₂ - n) ((betaSetAt nu₂ L).erase b₂)) {h₁ h₂ : ℕ × ℕ}
    (hh₁ : IsRibbonHead (nu₁.cells \ nu₀.cells) h₁)
    (hh₂ : IsRibbonHead (nu₂.cells \ nu₁.cells) h₂) : (h₂.1 ≤ h₁.1 ∧ h₁.2 < h₂.2) ↔ b₁ < b₂ := by
  rcases skewRibbon_head_tail_of_betaDrop hn hL₁ hL₀ hb₁ hnb₁ hnot₁ hset₁ with
    ⟨i₁, _, a1, l1, bi1, _, _, d1, _⟩
  rcases skewRibbon_head_tail_of_betaDrop hn hL₂ hL₁ hb₂ hnb₂ hnot₂ hset₂ with
    ⟨i₂, _, a2, l2, bi2, _, _, d2, _⟩
  obtain rfl := ribbonHead_unique hh₁ d1; obtain rfl := ribbonHead_unique hh₂ d2
  refine ⟨fun ⟨_, _⟩ => by simp only [← bi1, ← bi2, betaFun]; omega, fun lt => ?_⟩
  have fe : (betaSetAt nu₂ L).filter (b₂ < ·) = (betaSetAt nu₁ L).filter (b₂ < ·) :=
    Finset.ext fun _ => by simp only [hset₂, mem_filter, mem_insert, mem_erase]; exact
      ⟨fun ⟨h, g⟩ => ⟨.inr ⟨g.ne', h⟩, g⟩, fun ⟨h, g⟩ => ⟨h.elim (by omega) And.right, g⟩⟩
  have sb : (betaSetAt nu₁ L).filter (b₂ < ·) ⊆ (betaSetAt nu₁ L).filter (b₁ < ·) :=
    fun _ h => mem_filter.2 ⟨(mem_filter.1 h).1, lt.trans (mem_filter.1 h).2⟩
  have c1 := bi1 ▸ count_gt_betaFun nu₁ (a1.trans_lt l1)
  have c2 := fe ▸ bi2 ▸ count_gt_betaFun nu₂ (a2.trans_lt l2)
  have : i₂ ≤ i₁ := c2 ▸ c1 ▸ card_le_card sb
  have : i₁ - i₂ ≤ b₂ - b₁ - 1 := by
    rw [← c1, ← c2, ← card_sdiff_of_subset sb, ← Nat.card_Ioo b₁ b₂]
    exact card_le_card fun _ h => by
      simp only [mem_sdiff, mem_filter, mem_Ioo] at h ⊢
      refine ⟨h.1.2, lt_of_le_of_ne (not_lt.1 (h.2 ⟨h.1.1, ·⟩)) fun e => ?_⟩
      have m := e ▸ h.1.1; rw [hset₂, mem_insert, mem_erase] at m
      rcases m with _ | ⟨_, _⟩ <;> omega
  simp only [betaFun] at bi1 bi2; omega
open Finset in
private lemma mc1_H {n L : ℕ} (hn : 1 ≤ n) {bs : List ℕ} {nu : ℕ → YoungDiagram} {k : ℕ}
    (hk : k < bs.length) (pw : bs.Pairwise (· < ·))
    (sp : ∀ s (hs : s < bs.length), mc1_b n L bs[s] (nu s) (nu (s + 1))) :
    bs[k] ∈ betaSetAt (nu (k + 1)) L \ betaSetAt (nu 0) L ∧
      ∀ x ∈ betaSetAt (nu (k + 1)) L \ betaSetAt (nu 0) L, x ≤ bs[k] := by
  have hi : ∀ s (hs : s ≤ k), ∀ x ≥ bs[k],
      x ∈ betaSetAt (nu s) L ↔ x ∈ betaSetAt (nu (s + 1)) L ∧ x ≠ bs[s]'(lt_of_le_of_lt hs hk) :=
    fun s hs x hx => by
      have : bs[s]'(lt_of_le_of_lt hs hk) ≤ bs[k] := (eq_or_lt_of_le hs).elim
        (fun e => by simp only [e, le_rfl])
        fun l => (List.pairwise_iff_getElem.1 pw s k (l.trans hk) hk l).le
      have sp' := sp s (lt_of_le_of_lt hs hk); have := sp'.2.1
      rw [sp'.2.2.2, mem_insert, mem_erase,
        or_iff_right (show x ≠ bs[s]'(lt_of_le_of_lt hs hk) - n by omega), and_comm]
  have iv : ∀ s ≤ k, ∀ x ≥ bs[k], x ∈ betaSetAt (nu 0) L ↔ x ∈ betaSetAt (nu s) L := fun s => by
    induction s with
    | zero => exact fun _ _ _ => Iff.rfl
    | succ s ih =>
      exact fun hs x hx => (ih (Nat.le_of_succ_le hs) x hx).trans ((hi s (Nat.le_of_succ_le hs)
        x hx).trans (and_iff_left (ne_of_gt ((List.pairwise_iff_getElem.1 pw s k
          (lt_of_lt_of_le hs hk.le) hk hs).trans_le hx))))
  exact ⟨mem_sdiff.2 ⟨(sp k hk).1, fun m => ((hi k le_rfl _ le_rfl).1 ((iv k le_rfl _ le_rfl).1
      m)).2
      rfl⟩, fun x hx => not_lt.1 fun g => (mem_sdiff.1 hx).2 ((iv k le_rfl x g.le).2
      ((hi k le_rfl x g.le).2 ⟨(mem_sdiff.1 hx).1, g.ne'⟩))⟩
open Finset in
private lemma horizRibbonStrip_iff_inc_betas {n : ℕ} (hn : 1 ≤ n) {mu lam : YoungDiagram}
    {L : ℕ} (hL : lam.colLen 0 ≤ L) (tiles : List (Finset (ℕ × ℕ))) :
    IsHorizRibbonStrip n mu lam tiles ↔ ∃ (nu : ℕ → YoungDiagram) (bs : List ℕ),
        ∃ hlen : bs.length = tiles.length, bs.Pairwise (· < ·) ∧ nu 0 = mu ∧ nu bs.length = lam ∧
        (∀ s ≤ bs.length, (nu s).colLen 0 ≤ L) ∧ ∀ (s : ℕ) (hs : s < bs.length),
          tiles[s]'(hlen ▸ hs) = (nu (s + 1)).cells \ (nu s).cells ∧
          bs[s] ∈ betaSetAt (nu (s + 1)) L ∧ n ≤ bs[s] ∧ bs[s] - n ∉ betaSetAt (nu (s + 1)) L ∧
          betaSetAt (nu s) L = insert (bs[s] - n) ((betaSetAt (nu (s + 1)) L).erase bs[s]) := by
  have hd {u v : YoungDiagram} {b} (hl : v.colLen 0 ≤ L) (hm : u.colLen 0 ≤ L) (d : mc1_b n L b u
      v) : ∃ p, IsRibbonHead (v.cells \ u.cells) p :=
    let ⟨_, _, _, _, _, _, _, p, _⟩ := skewRibbon_head_tail_of_betaDrop hn hl hm d.1 d.2.1 d.2.2.1
      d.2.2.2; ⟨_, p⟩
  have bo {u v w : YoungDiagram} {a b p q} (c0 : u.colLen 0 ≤ L) (c1 : v.colLen 0 ≤ L)
      (c2 : w.colLen 0 ≤ L) (a : mc1_b n L a u v) (b : mc1_b n L b v w) :=
    beta_step_iff_head_order hn c0 c1 c2 a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2
      (h₁ := p) (h₂ := q)
  refine ⟨fun ⟨nu, h0, hk, hr, ho⟩ => ?_, fun ⟨nu, bs, hl, pw, h0, hk, hc, sp⟩ => ?_⟩
  · have hc := mc1_S (hk.symm ▸ hL) fun s h => (hr ⟨s, h⟩).2.1
    let ex (s : Fin tiles.length) := ((isSkewRibbon_iff_betaDrop hn (hc _ s.2)).1 (hr s).2).2
    let bs := List.ofFn fun s => (ex s).choose; have hl : bs.length = _ := List.length_ofFn
    have sp s (hs : s < tiles.length) : mc1_b n L (bs[s]'(hl ▸ hs)) (nu s) (nu (s + 1)) := by
      dsimp only [bs]; rw [List.getElem_ofFn]; exact (ex ⟨s, hs⟩).choose_spec
    have b1 s (hs : s + 1 < bs.length) : bs[s]'(by omega) < bs[s + 1] := by
      have s1 : s + 1 < tiles.length := hl ▸ hs; have s0 : s < tiles.length := by omega
      rcases hd (hc _ s0) (hc _ s0.le) (sp s s0) with ⟨_, d1⟩
      rcases hd (hc _ s1) (hc _ s0) (sp (s + 1) s1) with ⟨_, d2⟩
      exact (bo (hc _ s0.le) (hc _ s0) (hc _ s1) (sp s s0) (sp (s + 1) s1) d1 d2).1 (ho ⟨s, s0⟩
        ⟨s + 1, s1⟩ (lt_add_one s) _ _ ((hr ⟨s, s0⟩).1.symm ▸ d1) ((hr ⟨s + 1, s1⟩).1.symm ▸ d2))
    exact ⟨nu, bs, hl, List.pairwise_iff_getElem.2 fun i j _ hj ij => by
        induction j with
        | zero => omega
        | succ j ih =>
          exact (Nat.lt_succ_iff_lt_or_eq.1 ij).elim
            (fun l => (ih (by omega) l).trans (b1 j hj)) fun e => by subst e; exact b1 i hj,
      h0, hl.symm ▸ hk, fun s h => hc s (hl ▸ h), fun s h => ⟨(hr ⟨s, hl ▸ h⟩).1, sp s (hl ▸ h)⟩⟩
  · have hr (s : Fin tiles.length) : tiles.get s = (nu (s.1 + 1)).cells \ (nu s.1).cells ∧
        IsSkewRibbon n (nu s.1) (nu (s.1 + 1)) :=
      have h := hl.symm ▸ s.2
      ⟨(sp s.1 h).1, (isSkewRibbon_iff_betaDrop hn (hc _ h)).2 ⟨hc _ h.le, _, (sp s.1 h).2⟩⟩
    have st s (hs : s + 1 < bs.length) {p q} (d1 : IsRibbonHead ((nu (s + 1)).cells \ (nu s).cells)
        p) (d2 : IsRibbonHead ((nu (s + 2)).cells \ (nu (s + 1)).cells) q) :=
      (bo (hc _ (by omega)) (hc _ (by omega)) (hc _ hs) (sp s (by omega)).2 (sp (s + 1) hs).2 d1
        d2).2 (List.pairwise_iff_getElem.1 pw s (s + 1) (by omega) hs (lt_add_one s))
    refine ⟨nu, h0, hl ▸ hk, hr, fun ⟨i, hi⟩ ⟨j, hj⟩ ij p q d1 d2 => ?_⟩
    change i < j at ij; rw [(hr ⟨i, hi⟩).1] at d1; rw [(hr ⟨j, hj⟩).1] at d2
    induction j generalizing q with
    | zero => omega
    | succ j ih =>
      refine (Nat.lt_succ_iff_lt_or_eq.1 ij).elim (fun l => ?_) fun e => by
        subst e; exact st i (hl.symm ▸ hj) d1 d2
      rcases hd (hc _ (by omega)) (hc _ (by omega)) (sp j (by omega)).2 with ⟨_, dm⟩
      have u := ih _ (Nat.lt_of_succ_lt hj) dm l; have v := st j (hl.symm ▸ hj) dm d2
      exact ⟨v.1.trans u.1, u.2.trans v.2⟩
private lemma mc1_W {n : ℕ} {mu lam : YoungDiagram} (h : IsSkewRibbon n mu lam) :
    lam.cells.card = mu.cells.card + n := by
  have s := YoungDiagram.cells_subset_iff.2 h.1; have c := h.2.1
  rw [Finset.card_sdiff_of_subset s] at c; have := Finset.card_le_card s; omega
private lemma mc1_X {Q' Q : YoungDiagram} {m q : ℕ} (cQ' : Q'.colLen 0 ≤ m) (cQ : Q.colLen 0 ≤ m)
    (d : mc1_b 1 m q Q' Q) : Q.cells.card = Q'.cells.card + 1 ∧
      ∃ j < m, betaFun Q m j = q ∧ betaFun Q' m j = q - 1 ∧
        ∀ i < m, i ≠ j → betaFun Q' m i = betaFun Q m i := by
  rcases mc1_A le_rfl cQ cQ' d with ⟨j, i₁, h01, h1, b0, b1, _, l1, _, out, _⟩
  obtain rfl : j = i₁ := le_antisymm h01 (not_lt.1 fun g => by
    have h2 := betaFun_strictAnti g h1 (lam := Q); rw [b0] at h2
    have := d.2.1; unfold betaFun at b1 h2; omega)
  exact ⟨mc1_W ((isSkewRibbon_iff_betaDrop le_rfl cQ).2 ⟨cQ', q, d⟩), j, h1, b0, b1,
    fun i _ ne => by simp only [betaFun, out i (lt_or_gt_of_ne ne)]⟩
private lemma mc1_I {n L : ℕ} (hn : 1 ≤ n) (bs : List ℕ) (nu : ℕ → YoungDiagram)
    (hc : ∀ s ≤ bs.length, (nu s).colLen 0 ≤ L)
    (sp : ∀ s (hs : s < bs.length), mc1_b n L bs[s] (nu s) (nu (s + 1))) :
    (nu bs.length).cells.card = (nu 0).cells.card + bs.length * n := by
  suffices ∀ s ≤ bs.length, (nu s).cells.card = (nu 0).cells.card + s * n from this _ le_rfl
  intro s; induction s with
  | zero => intro _; simp
  | succ s ih => intro hs; rw [mc1_W ((isSkewRibbon_iff_betaDrop hn (hc _ hs)).2
      ⟨hc s (Nat.le_of_succ_le hs), _, sp s hs⟩), ih (Nat.le_of_succ_le hs), Nat.succ_mul,
        add_assoc]

/-- Uniqueness and top-boundary property of horizontal `n`-ribbon strip tilings of `lam / mu`. -/
theorem horiz_ribbon_strip_unique_and_top_boundary {n : ℕ} (hn : 1 ≤ n) (mu lam : YoungDiagram) :
    (∀ tiles₁ tiles₂ : List (Finset (ℕ × ℕ)),
      IsHorizRibbonStrip n mu lam tiles₁ → IsHorizRibbonStrip n mu lam tiles₂ → tiles₁ = tiles₂) ∧
    (∀ tiles : List (Finset (ℕ × ℕ)), IsHorizRibbonStrip n mu lam tiles →
      ∀ R ∈ tiles, ∀ h : ℕ × ℕ, IsRibbonHead R h → h.1 = 0 ∨ (h.1 - 1, h.2) ∈ mu) := by
  refine ⟨fun t₁ t₂ h₁ h₂ => ?_, fun tiles ⟨nu, h0, _, hr, ho⟩ R hR h hh => ?_⟩
  · rcases (horizRibbonStrip_iff_inc_betas hn le_rfl t₁).1 h₁ with ⟨u₁, b₁, l1, p1, z1, k1, c1, s1⟩
    rcases (horizRibbonStrip_iff_inc_betas hn le_rfl t₂).1 h₂ with ⟨u₂, b₂, l2, p2, z2, k2, c2, s2⟩
    have le : b₁.length = b₂.length := Nat.eq_of_mul_eq_mul_right hn (by
      have a := mc1_I hn b₁ u₁ c1 fun s h => (s1 s h).2
      have b := mc1_I hn b₂ u₂ c2 fun s h => (s2 s h).2; rw [z1, k1] at a; rw [z2, k2] at b
      omega)
    have ue : ∀ k ≤ b₁.length, u₁ k = u₂ k → ∀ s ≤ k, u₁ s = u₂ s := fun k => by
      induction k with
      | zero => exact fun _ _ _ hs => Nat.eq_zero_of_le_zero hs ▸ z1.trans z2.symm
      | succ k ih =>
        intro hk ek; have ⟨m1, x1⟩ := mc1_H hn hk p1 fun s h => (s1 s h).2
        have ⟨m2, x2⟩ := mc1_H hn (le ▸ hk) p2 fun s h => (s2 s h).2
        rw [ek, z1, ← z2] at m1 x1; have k0 := Nat.le_of_succ_le hk
        have uk := eq_of_betaSetAt_eq (by rw [(s1 k hk).2.2.2.2, (s2 k (le ▸ hk)).2.2.2.2, ek,
          le_antisymm (x2 _ m1) (x1 _ m2)]) (c1 k k0) (c2 k (le ▸ k0))
        exact fun s hs => (eq_or_lt_of_le hs).elim (· ▸ ek) fun l => ih k0 uk s (Nat.le_of_lt_succ
          l)
    have hu := ue _ le_rfl (k1.trans (le.symm ▸ k2).symm)
    exact List.ext_getElem (l1.symm.trans (le.trans l2)) fun s g1 _ => by
      have s' := l1.symm ▸ g1; rw [(s1 s s').1, (s2 s (le ▸ s')).1, hu s s'.le, hu (s + 1) s']
  · rcases List.mem_iff_get.1 hR with ⟨⟨s, hs⟩, rfl⟩
    have md : ∀ {t p}, p ∈ nu (t + 1) → p ∉ nu t → p ∈ (nu (t + 1)).cells \ (nu t).cells :=
      fun a b => Finset.mem_sdiff.2 ⟨((nu _).mem_cells _).2 a, b ∘ ((nu _).mem_cells _).1⟩
    refine (Nat.eq_zero_or_pos h.1).imp id fun _ => ?_
    suffices ∀ t ≤ s, (h.1 - 1, h.2) ∈ nu t → (h.1 - 1, h.2) ∈ mu from this s le_rfl <|
      by_contra fun nm => by
        have := (hh.2 _ ((hr ⟨s, hs⟩).1.symm ▸ md ((nu _).up_left_mem (Nat.sub_le _ 1) le_rfl
          (((nu _).mem_cells _).1 (Finset.mem_sdiff.1 ((hr ⟨s, hs⟩).1 ▸ hh.1)).1)) nm)).1; omega
    intro t; induction t with
    | zero => exact fun _ m => h0 ▸ m
    | succ t ih =>
      exact fun ht m => ih (Nat.le_of_succ_le ht) <| by_contra fun nm => by
        let ix : Fin tiles.length := ⟨t, Nat.lt_of_succ_lt (ht.trans_lt hs)⟩
        rcases (isSkewRibbon_iff_betaDrop hn le_rfl).1 (hr ix).2 with ⟨m', _, d⟩
        rcases skewRibbon_head_tail_of_betaDrop hn le_rfl m' d.1 d.2.1 d.2.2.1 d.2.2.2 with
          ⟨_, _, _, _, _, _, _, d', _⟩
        have d'' := (hr ix).1.symm ▸ d'
        have := (d''.2 _ ((hr ix).1.symm ▸ md m nm)).2; have := (ho ix ⟨s, hs⟩ ht _ h d'' hh).2
        omega
private lemma mc1_swF {n m : ℕ} (hn : 1 ≤ n) (bs : List ℕ) (nu : ℕ → YoungDiagram)
    (hpw : bs.Pairwise (· < ·)) (hc : ∀ s ≤ bs.length, (nu s).colLen 0 ≤ m * n)
    (sp : ∀ (s : ℕ) (hs : s < bs.length), mc1_b n (m * n) bs[s] (nu s) (nu (s + 1)))
    (r : Fin n) {Q₀ Qk : YoungDiagram} (h0 : mc1_g n m (nu 0) r Q₀)
    (hk : mc1_g n m (nu bs.length) r Qk) : IsOrdinaryHorizStrip Q₀ Qk := by
  have inv : ∀ s ≤ bs.length, ∃ Q, mc1_g n m (nu s) r Q ∧ (∀ i < m, betaFun Q₀ m i ≤ betaFun Q m i)
      ∧
      (∀ i, i + 1 < m → betaFun Q m (i + 1) < betaFun Q₀ m i) ∧
      (∀ i < m, betaFun Q₀ m i < betaFun Q m i →
        ∀ (t : ℕ) (ht : t < bs.length), s ≤ t → betaFun Q m i * n + r.1 < bs[t]) := by
    intro s; induction s with
    | zero => exact fun _ => ⟨Q₀, h0, fun _ _ => le_rfl,
        fun _ h => betaFun_strictAnti (Nat.lt_succ_self _) h, fun _ _ h => (lt_irrefl _ h).elim⟩
    | succ s ih =>
      intro hs; rcases ih (Nat.le_of_succ_le hs) with ⟨Q, ⟨hQ, cQ⟩, hl, hi, bd⟩
      have p := sp s hs; have rr := mc1_C r.2 p.2.1 p.2.2.2
      by_cases md : bs[s] % n = r.1
      · rw [if_pos md, hQ] at rr; let q := bs[s] / n
        have be : q * n + r.1 = bs[s] := md ▸ mc1_c
        have ⟨q1, bne⟩ := mc1_v hn p.2.1; rw [md] at bne
        rcases mc1_l (runnerQuotAt n (nu (s + 1)) (m * n) r.1) with ⟨Q', ⟨hQ', cQ'⟩, _⟩
        rw [← mc1_D hn r.2 (hc _ hs) ((isSkewRibbon_iff_betaDrop hn (hc _ hs)).2
          ⟨hc s (by omega), _, p⟩), hQ, card_betaSetAt] at hQ' cQ'
        rcases (mc1_X cQ cQ' ⟨hQ' ▸ (mc1_a r.2).2 (be.symm ▸ p.1), q1,
          fun hm => p.2.2.1 (bne ▸ (mc1_a r.2).1 (hQ' ▸ hm)), by rw [rr, hQ']⟩).2 with
          ⟨j, jm, bj, bj', bo⟩
        refine ⟨Q', ⟨hQ'.symm, cQ'⟩, fun i im => if e : i = j then (hl i im).trans
            (by rw [e, bj, bj']; omega) else bo i im e ▸ hl i im,
          fun i i1 => if e : i + 1 = j then by
            have qi : q < betaFun Q m i := by
              change bs[s] / n < _; rw [bo i (by omega) (by omega), ← bj]
              exact betaFun_strictAnti (by omega) jm
            exact le_antisymm (hl i (by omega)) (not_lt.1 fun g => by
              have := bd i (by omega) g s hs le_rfl
              have := Nat.mul_le_mul_right n qi.le; omega) ▸ e.symm ▸ bj.symm ▸ qi
            else bo _ i1 e ▸ hi i i1,
          fun i im g t ht st => if e : i = j then by
              rw [e, bj, be]; exact List.pairwise_iff_getElem.1 hpw s t hs ht st
            else by rw [← bo i im e] at g ⊢; exact bd i im g t ht (by omega)⟩
      · exact ⟨Q, ⟨(if_neg md ▸ rr).symm.trans hQ, cQ⟩, hl, hi,
          fun i im g t ht st => bd i im g t ht (by omega)⟩
  rcases inv bs.length le_rfl with ⟨Q, ⟨hQ, cQ⟩, hl, hi, _⟩
  obtain rfl := eq_of_betaSetAt_eq (hk.1.symm.trans hQ) hk.2 cQ; exact (mc1_G hk.2).2 ⟨h0.2, hl, hi⟩
open Finset YoungDiagram in
private lemma mc1_swB {n m : ℕ} (hn : 1 ≤ n) {mu : YoungDiagram} (hmL : mu.colLen 0 ≤ m * n)
    {qM : Fin n → YoungDiagram} (hqM : ∀ r, mc1_g n m mu r (qM r)) :
    ∀ k (w : YoungDiagram) (qw : Fin n → YoungDiagram), w.colLen 0 ≤ m * n →
      (∀ r, mc1_g n m w r (qw r)) → (∀ r, IsOrdinaryHorizStrip (qM r) (qw r)) →
      ∑ r, ((qw r).cells.card - (qM r).cells.card) = k →
      ∃ (nu : ℕ → YoungDiagram) (bs : List ℕ), ∃ hl : bs.length = k, bs.Pairwise (· < ·) ∧
        nu 0 = mu ∧ nu k = w ∧ (∀ s ≤ k, (nu s).colLen 0 ≤ m * n) ∧
        ∀ s (hs : s < k), mc1_b n (m * n) (bs[s]'(hl ▸ hs)) (nu s) (nu (s + 1)) := fun k => by
  induction k with
  | zero =>
    intro w qw wL hqw hhs sm
    have qe r : qM r = qw r := YoungDiagram.ext <| eq_of_subset_of_card_le
      (cells_subset_iff.2 (hhs r).1) (by
        have := sum_eq_zero_iff.1 sm r (mem_univ r)
        have := card_le_card (cells_subset_iff.2 (hhs r).1); omega)
    exact ⟨fun _ => mu, [], rfl, .nil, rfl, mc1_V hn hmL wL hqM fun r => (qe r).symm ▸ hqw r,
      fun _ _ => hmL, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro w qw wL hqw hhs sm; let D := betaSetAt w (m * n) \ betaSetAt mu (m * n)
    have hD : D.Nonempty := by_contra fun he => by
      have B := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 (not_nonempty_iff_eq_empty.1
        he)) (by rw [card_betaSetAt, card_betaSetAt])
      have qe r : qM r = qw r := eq_of_betaSetAt_eq
        (by rw [← (hqM r).1, ← (hqw r).1, runnerQuotAt, runnerQuotAt, B]) (hqM r).2 (hqw r).2
      simp only [← qe, Nat.sub_self, sum_const_zero] at sm; omega
    let b := D.max' hD; have ⟨bw, bm⟩ := mem_sdiff.1 (D.max'_mem hD)
    let u : Fin n := ⟨b % n, Nat.mod_lt b hn⟩; let q := b / n
    have qi : q ∈ betaSetAt (qw u) m := (hqw u).1 ▸ (mc1_a u.2).2 (mc1_c.symm ▸ bw)
    rcases mem_image.1 qi with ⟨a, ir, qa⟩; have ⟨_, l0, t0⟩ := (mc1_G (hqw u).2).1 (hhs u)
    have lt0 : betaFun (qM u) m a < q := lt_of_le_of_ne (qa ▸ l0 a (mem_range.1 ir)) fun e =>
      bm (by
        change b ∈ _; rw [← @mc1_c n b]
        exact (mc1_a u.2).1 ((hqM u).1.symm ▸ (e ▸ mc1_f (mem_range.1 ir) : q ∈ _)))
    have q1 : 1 ≤ q := Nat.one_le_of_lt lt0
    have nb : n ≤ b := by
      rw [← @mc1_c n b]; exact (one_mul n ▸ Nat.mul_le_mul_right n q1).trans (Nat.le_add_right _ _)
    have qn : q - 1 ∉ betaSetAt (qw u) m := fun hm => by
      rcases mem_image.1 hm with ⟨j, hj, _⟩; rw [mem_range] at hj ir
      rcases lt_trichotomy j a with l | rfl | l
      · have := betaFun_strictAnti l ir (lam := qw u); omega
      · omega
      · have := t0 a (by omega)
        have : betaFun (qw u) m j ≤ betaFun (qw u) m (a + 1) :=
          (eq_or_lt_of_le (Nat.succ_le_of_lt l)).elim (· ▸ le_rfl)
            fun g => (betaFun_strictAnti g hj).le
        omega
    have bn : b - n ∉ betaSetAt w (m * n) := fun hm =>
      qn ((hqw u).1 ▸ (mc1_a u.2).2 ((mc1_v hn nb).2.symm ▸ hm))
    rcases mc1_B bw nb bn with ⟨w', wc, dw⟩
    rcases mc1_B qi q1 qn with ⟨qr, qc, dq⟩
    rcases mc1_X qc (hqw u).2 dq with ⟨cd, j, jm, bj, bj', bo⟩
    obtain rfl : j = a := (mc1_k fun _ _ => betaFun_strictAnti).1 (mem_range.2 jm) ir
      (bj.trans qa.symm)
    have sr : IsOrdinaryHorizStrip (qM u) qr := (mc1_G qc).2 ⟨(hqM u).2,
      fun i im => if e : i = j then by rw [e, bj']; omega else (bo i im e).symm ▸ l0 i im,
      fun i i1 => if e : i + 1 = j then by have := t0 i i1; rw [e, qa] at this; rw [e, bj']; omega
        else (bo _ i1 e).symm ▸ t0 i i1⟩
    let qw' r := if r = u then qr else qw r; have := card_le_card (cells_subset_iff.2 sr.1)
    rcases ih w' qw' wc (fun r => by
        have rr := mc1_C r.2 nb dw.2.2.2; dsimp only [qw']; split_ifs with h
        · subst h; exact ⟨by rw [rr, if_pos rfl, (hqw u).1, dq.2.2.2], qc⟩
        · exact ⟨by rw [rr, if_neg fun e => h (Fin.ext e.symm), (hqw r).1], (hqw r).2⟩)
      (fun r => by dsimp only [qw']; split_ifs with h; exacts [h ▸ sr, hhs r]) (by
        rw [← add_sum_erase _ _ (mem_univ u)] at sm ⊢
        rw [sum_congr rfl fun r h =>
          congrArg (fun x : YoungDiagram => x.cells.card - _) (if_neg (mem_erase.1 h).1)]
        have : qw' u = qr := if_pos rfl; rw [this]; omega) with ⟨nu, bs, hl, pw, h0, hk, hc, sp⟩
    refine ⟨fun s => if s ≤ k then nu s else w, bs ++ [b], by simp [hl], List.pairwise_append.2
      ⟨pw, List.pairwise_singleton _ b, fun x hx _ hy => List.mem_singleton.1 hy ▸ by
        rcases List.getElem_of_mem hx with ⟨t, ht, rfl⟩
        have t1 : bs.length - 1 < bs.length := by omega
        have le1 : bs[t] ≤ bs[bs.length - 1] := (eq_or_lt_of_le (by omega : t ≤ _)).elim
          (fun e => by simp only [e, le_rfl]) fun l => (List.pairwise_iff_getElem.1 pw t _ ht t1
            l).le
        have ⟨mw, mm⟩ := mem_sdiff.1 (mc1_H hn t1 pw fun s hs => sp s (hl ▸ hs)).1
        rw [show bs.length - 1 + 1 = k by omega, hk, dw.2.2.2, mem_insert, mem_erase] at mw
        exact mw.elim (by omega) fun ⟨ne, mw⟩ =>
          le1.trans_lt (lt_of_le_of_ne (D.le_max' _ (mem_sdiff.2 ⟨mw, h0 ▸ mm⟩)) ne)⟩,
      by simp only [zero_le, if_true, h0], if_neg (by omega),
      fun s _ => by dsimp only; split_ifs with h; exacts [hc s h, wL], fun s hs =>
      (Nat.lt_succ_iff_lt_or_eq.1 hs).elim (fun l => by
        simp only [List.getElem_append_left (hl.symm ▸ l), if_pos l.le, if_pos (by omega : s + 1 ≤
          k)]; exact sp s l) fun e => by
        subst e hl; simp only [List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_singleton, if_pos le_rfl, if_neg (show ¬bs.length + 1 ≤ bs.length by omega),
          hk]; exact dw⟩

open Finset in
/-- Stanton--White equivalence between horizontal `n`-ribbon strips and quotient horiz strips. -/
theorem stanton_white_horiz_strip_iff {n : ℕ} (hn : 1 ≤ n)
    (mu lam : YoungDiagram) (quotMu quotLam : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hqMu : IsNQuotient n mu quotMu)
    (hqLam : IsNQuotient n lam quotLam) (g : ℕ) : (∃ tiles : List (Finset (ℕ × ℕ)),
      IsHorizRibbonStrip n mu lam tiles ∧ tiles.length = g) ↔ HasEmptyNCore n mu ∧
      (∀ r : Fin n, IsOrdinaryHorizStrip (quotMu r) (quotLam r)) ∧
      ∑ r : Fin n, ((quotLam r).cells.card - (quotMu r).cells.card) = g := by
  let m := lam.colLen 0 + mu.colLen 0
  have hL : lam.colLen 0 ≤ m * n := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right m hn)
  have mL : mu.colLen 0 ≤ m * n := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right m hn)
  have qL := mc1_m hn hL hcore hqLam; refine ⟨fun ⟨t, st, e⟩ => ?_, fun ⟨cM, hs, e⟩ => ?_⟩
  · rcases (horizRibbonStrip_iff_inc_betas hn hL t).1 st with ⟨nu, bs, hl, pw, h0, hk, hc, sp⟩
    have cM := (hasEmptyNCore_iff_runners_at hn mu mL).2 fun r hr => by
      have rc := mc1_T hn hr hc fun s h =>
        (isSkewRibbon_iff_betaDrop hn (hc _ h)).2 ⟨hc s h.le, _, (sp s h).2⟩
      rw [h0, hk] at rc; exact rc.symm.trans ((hasEmptyNCore_iff_runners_at hn lam hL).1 hcore r hr)
    have hs := fun r => mc1_swF hn bs nu pw hc (fun s h => (sp s h).2) r
      (h0.symm ▸ mc1_m hn mL cM hqMu r) (hk.symm ▸ qL r)
    refine ⟨cM, hs, e ▸ hl ▸ Nat.eq_of_mul_eq_mul_left hn ?_⟩
    have ad : ∑ r, ((quotLam r).cells.card - (quotMu r).cells.card) + ∑ r, (quotMu r).cells.card =
        ∑ r, (quotLam r).cells.card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun r _ =>
        Nat.sub_add_cancel (card_le_card (YoungDiagram.cells_subset_iff.2 (hs r).1))
    have := congrArg (n * ·) ad
    have cd := mc1_I hn bs nu hc fun s h => (sp s h).2; rw [h0, hk] at cd
    rw [mul_add, ← (nakayama_abacus_core_quotient hn mu).2.2 _ cM hqMu,
      ← (nakayama_abacus_core_quotient hn lam).2.2 _ hcore hqLam, cd, mul_comm _ n] at this; omega
  · rcases mc1_swB hn mL (mc1_m hn mL cM hqMu) _ lam quotLam hL qL hs e with
      ⟨nu, bs, hl, pw, h0, hk, hc, sp⟩
    exact ⟨List.ofFn fun s : Fin bs.length => (nu (s.1 + 1)).cells \ (nu s.1).cells,
      (horizRibbonStrip_iff_inc_betas hn hL _).2 ⟨nu, bs, List.length_ofFn.symm, pw, h0,
        hl.symm ▸ hk, fun s h => hc s (hl ▸ h), fun s h => ⟨List.getElem_ofFn .., sp s (hl ▸ h)⟩⟩,
      List.length_ofFn.trans hl⟩
private def BoundedSSYTChain (N : ℕ) (mu : YoungDiagram) : Type :=
  { sh : ℕ → YoungDiagram //
    sh 0 = ⊥ ∧ sh N = mu ∧
    (∀ s : ℕ, N ≤ s → sh s = mu) ∧
    ∀ a : Fin N, IsOrdinaryHorizStrip (sh a.1) (sh (a.1 + 1)) }
private lemma mc1_o {N : ℕ} {mu : YoungDiagram} (C : BoundedSSYTChain N mu)
    {u v : ℕ} (h : u ≤ v) : C.1 u ≤ C.1 v := by
  induction v with
  | zero => obtain rfl : u = 0 := by omega
            exact le_rfl
  | succ v ih =>
    rcases eq_or_lt_of_le h with rfl | l
    · exact le_rfl
    · refine (ih (Nat.le_of_lt_succ l)).trans ?_
      by_cases hv : v < N
      · exact (C.2.2.2.2 ⟨v, hv⟩).1
      · rw [C.2.2.2.1 v (not_lt.1 hv), C.2.2.2.1 (v + 1) (by omega)]
private noncomputable def mc1_h {N : ℕ} {mu : YoungDiagram} (C : BoundedSSYTChain N mu)
    (i j : ℕ) : ℕ :=
  if h : (i, j) ∈ mu then Nat.find (⟨N, C.2.2.1.symm ▸ h⟩ : ∃ s, (i, j) ∈ C.1 s) - 1 else 0
private lemma mc1_j {N : ℕ} {mu : YoungDiagram} (C : BoundedSSYTChain N mu) {i j : ℕ}
    (h : (i, j) ∈ mu) :
    mc1_h C i j < N ∧ (i, j) ∈ C.1 (mc1_h C i j + 1) ∧ (i, j) ∉ C.1 (mc1_h C i j) := by
  let ex : ∃ s, (i, j) ∈ C.1 s := ⟨N, C.2.2.1.symm ▸ h⟩
  have hm := Nat.find_spec ex
  have hp : 1 ≤ Nat.find ex := Nat.one_le_iff_ne_zero.2 fun e =>
    YoungDiagram.notMem_bot _ (C.2.1 ▸ e ▸ hm)
  have := Nat.find_min' ex (C.2.2.1.symm ▸ h)
  have ee : mc1_h C i j = Nat.find ex - 1 := dif_pos h
  rw [ee, Nat.sub_add_cancel hp]; exact ⟨by omega, hm, Nat.find_min ex (by omega)⟩
open Finset YoungDiagram in
private noncomputable def boundedSSYTEquivChain (N : ℕ) (mu : YoungDiagram) :
    BoundedSSYT N mu ≃ BoundedSSYTChain N mu where
  toFun T :=
    let sb : ℕ → YoungDiagram := fun s =>
      ⟨mu.cells.filter fun p => T.1 p.1 p.2 < s, fun _ _ h p => by
        simp only [mem_coe, mem_filter, mem_cells] at p ⊢
        exact ⟨mu.up_left_mem h.1 h.2 p.1, ((T.1.row_weak_of_le h.2
          (mu.up_left_mem h.1 le_rfl p.1)).trans (T.1.col_weak h.1 p.1)).trans_lt p.2⟩⟩
    have tp : ∀ s, N ≤ s → sb s = mu := fun _ hs => SetLike.ext fun ⟨i, j⟩ =>
      ⟨fun h => (mu.mem_cells _).1 (mem_filter.1 h).1,
        fun h => mem_filter.2 ⟨(mu.mem_cells _).2 h, (T.2 i j h).trans_le hs⟩⟩
    ⟨sb, SetLike.ext fun p => ⟨fun h => (Nat.not_lt_zero _ (mem_filter.1 h).2).elim,
        fun h => (notMem_bot p h).elim⟩, tp N le_rfl, tp,
      fun a => ⟨fun _ h => mem_filter.2 ⟨(mem_filter.1 h).1, Nat.lt_succ_of_lt (mem_filter.1 h).2⟩,
        fun i => not_lt.1 fun g => by
          have ⟨m, l⟩ := mem_filter.1 ((sb (a.1 + 1)).mem_iff_lt_rowLen.2 g); rw [mem_cells] at m
          exact lt_irrefl _ ((sb a.1).mem_iff_lt_rowLen.1 (mem_filter.2 ⟨(mu.mem_cells _).2
            (mu.up_left_mem (Nat.le_succ i) le_rfl m), (T.1.col_strict (Nat.lt_succ_self i)
              m).trans_le (Nat.lt_succ_iff.1 l)⟩))⟩⟩
  invFun C := ⟨⟨mc1_h C, fun hj h2 => not_lt.1 fun g =>
      (mc1_j C (mu.up_left_mem le_rfl hj.le h2)).2.2 (mc1_o C g
        ((C.1 _).up_left_mem le_rfl hj.le (mc1_j C h2).2.1)),
    fun {i₁ i₂ j} hi h2 => by
      induction i₂ with
      | zero => omega
      | succ u ih =>
        have s1 := mc1_j C h2; have u0 := mu.up_left_mem (Nat.le_succ u) le_rfl h2
        have st : mc1_h C u j < mc1_h C (u + 1) j := not_le.1 fun g => (mc1_j C u0).2.2
          (mc1_o C g ((C.1 _).mem_iff_lt_rowLen.2
            (((C.1 _).mem_iff_lt_rowLen.1 s1.2.1).trans_le ((C.2.2.2.2 ⟨_, s1.1⟩).2 u))))
        exact (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (fun l => (ih l u0).trans st) (· ▸ st),
    fun h => dif_neg h⟩, fun _ _ h => (mc1_j C h).1⟩
  left_inv T := Subtype.ext <| SemistandardYoungTableau.ext fun i j => by
    change mc1_h _ i j = T.1 i j; unfold mc1_h; split_ifs with h
    · rw [show T.1 i j = T.1 i j + 1 - 1 from rfl]
      refine congrArg (· - 1) ((Nat.find_eq_iff _).2 ⟨?_, fun _ s m => ?_⟩)
      · change (i, j) ∈ mu.cells.filter _; exact mem_filter.2 ⟨(mu.mem_cells _).2 h, lt_add_one _⟩
      · change (i, j) ∈ mu.cells.filter _ at m
        exact (mem_filter.1 m).2.not_ge (Nat.le_of_lt_succ s)
    · exact (T.1.zeros h).symm
  right_inv C := Subtype.ext <| funext fun s => YoungDiagram.ext <| Finset.ext fun ⟨i, j⟩ => by
    dsimp only; rw [mem_filter, mem_cells, mem_cells]
    exact ⟨fun ⟨h, l⟩ => mc1_o C (Nat.succ_le_of_lt l) (mc1_j C h).2.1, fun cs =>
      have h : (i, j) ∈ mu := if hs : s ≤ N then C.2.2.1 ▸ mc1_o C hs cs
        else C.2.2.2.1 s (not_le.1 hs).le ▸ cs
      ⟨h, not_le.1 fun g => (mc1_j C h).2.2 (mc1_o C g cs)⟩⟩
open Finset in
private lemma horizRibbonStrip_shape_eq {n : ℕ} (hn : 1 ≤ n) {mu₁ mu₂ lam : YoungDiagram}
    {tiles : List (Finset (ℕ × ℕ))} (h₁ : IsHorizRibbonStrip n mu₁ lam tiles)
    (h₂ : IsHorizRibbonStrip n mu₂ lam tiles) : mu₁ = mu₂ := by
  have _ := hn
  have ch : ∀ {mu}, IsHorizRibbonStrip n mu lam tiles →
      mu.cells ⊆ lam.cells ∧ lam.cells \ mu.cells = tiles.foldl (· ∪ ·) ∅ := by
    rintro mu ⟨nu, rfl, rfl, hr, _⟩
    suffices ∀ s ≤ tiles.length, (nu 0).cells ⊆ (nu s).cells ∧
        (nu s).cells \ (nu 0).cells = (tiles.take s).foldl (· ∪ ·) ∅ by
      simpa only [List.take_length] using this _ le_rfl
    intro s; induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs; have ⟨s0, e⟩ := ih (Nat.le_of_succ_le hs)
      have s1 := YoungDiagram.cells_subset_iff.2 (hr ⟨s, hs⟩).2.1
      rw [List.take_succ_eq_append_getElem hs, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← e, show tiles[s] = _ from (hr ⟨s, hs⟩).1]
      exact ⟨s0.trans s1, Finset.ext fun p => by simp only [mem_sdiff, mem_union]; exact
        ⟨fun ⟨a, b⟩ => if c : p ∈ (nu s).cells then .inl ⟨c, b⟩ else .inr ⟨a, c⟩,
          fun h => h.elim (fun ⟨c, b⟩ => ⟨s1 c, b⟩) fun ⟨a, c⟩ => ⟨a, c ∘ (s0 ·)⟩⟩⟩
  have ⟨s1, e1⟩ := ch h₁; have ⟨s2, e2⟩ := ch h₂; have hm := Finset.ext_iff.1 (e1.trans e2.symm)
  exact YoungDiagram.ext <| Finset.ext fun p =>
    ⟨fun h => by_contra fun n => (mem_sdiff.1 ((hm p).2 (mem_sdiff.2 ⟨s1 h, n⟩))).2 h,
     fun h => by_contra fun n => (mem_sdiff.1 ((hm p).1 (mem_sdiff.2 ⟨s2 h, n⟩))).2 h⟩
private noncomputable def mc1_q {n : ℕ} (h : 1 ≤ n) (x : YoungDiagram) :=
  (nakayama_abacus_core_quotient h x).2.1.choose
private lemma mc1_n {n : ℕ} (h : 1 ≤ n) (x : YoungDiagram) : IsNQuotient n x (mc1_q h x) :=
  (nakayama_abacus_core_quotient h x).2.1.choose_spec.1
private lemma mc1_J {n : ℕ} (h : 1 ≤ n) {x : YoungDiagram} {q : Fin n → YoungDiagram}
    (hq : IsNQuotient n x q) : mc1_q h x = q :=
  ((nakayama_abacus_core_quotient h x).2.1.choose_spec.2 q hq).symm
private noncomputable def mc1_e {n : ℕ} (h : 1 ≤ n) (q : Fin n → YoungDiagram) :=
  ((empty_core_quotient_bijection h).1 q).choose
private lemma mc1_p {n : ℕ} (h : 1 ≤ n) (q : Fin n → YoungDiagram) :
    HasEmptyNCore n (mc1_e h q) ∧ IsNQuotient n (mc1_e h q) q :=
  ((empty_core_quotient_bijection h).1 q).choose_spec.1
private lemma mc1_w {n : ℕ} (h : 1 ≤ n) {x : YoungDiagram} {q : Fin n → YoungDiagram}
    (c : HasEmptyNCore n x) (hq : IsNQuotient n x q) : mc1_e h q = x :=
  (((empty_core_quotient_bijection h).1 q).choose_spec.2 x ⟨c, hq⟩).symm
private lemma mc1_Y {n : ℕ} (hn : 1 ≤ n) : IsNQuotient n ⊥ (fun _ => ⊥) :=
  (mc1_F hn (m := 0) mc1_s fun r =>
    ⟨by rw [runnerQuotAt_bot hn 0 r.2, mc1_t], mc1_s⟩).2
private lemma mc1_K {n N : ℕ} (hn : 1 ≤ n) {sh : ℕ → YoungDiagram} {ly : Fin N → List _}
    (hc : HasEmptyNCore n (sh N)) (st : ∀ a : Fin N, IsHorizRibbonStrip n (sh a.1) (sh (a.1 + 1))
      (ly a))
    (s : ℕ) (hs : s ≤ N) : HasEmptyNCore n (sh s) := by
  induction e : N - s generalizing s with
  | zero => exact (show s = N by omega) ▸ hc
  | succ _ ih =>
    exact ((stanton_white_horiz_strip_iff hn _ _ _ _ (ih (s + 1) (by omega) (by omega))
      (mc1_n hn _) (mc1_n hn _) _).1 ⟨_, st ⟨s, by omega⟩, rfl⟩).1
private noncomputable def mc1_L {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {lam : YoungDiagram}
    {quot : Fin n → YoungDiagram} (hc : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot)
    (T : BoundedRibbonTableau N n lam) (r : Fin n) : BoundedSSYTChain N (quot r) :=
  ⟨fun s => if s ≤ N then mc1_q hn (T.2.choose s) r else quot r, by
    have ⟨h0, hN, st⟩ := T.2.choose_spec; have eN := congrFun (mc1_J hn (hN.symm ▸ hq)) r
    have b0 : IsNQuotient n (T.2.choose 0) fun _ => ⊥ := by rw [h0]; exact mc1_Y hn
    exact ⟨(if_pos zero_le).trans (congrFun (mc1_J hn b0) r),
      (if_pos le_rfl).trans eN, fun _ h => (eq_or_lt_of_le h).elim (· ▸ (if_pos le_rfl).trans eN)
        fun g => if_neg (not_le.2 g), fun a => by
      simp only [if_pos a.2.le, if_pos (Nat.succ_le_of_lt a.2)]
      exact ((stanton_white_horiz_strip_iff hn _ _ _ _ (mc1_K hn (hN.symm ▸ hc) st _ a.2)
        (mc1_n hn _) (mc1_n hn _) _).1 ⟨_, st a, rfl⟩).2.1 r⟩⟩
private lemma mc1_x {n N : ℕ} (hn : 1 ≤ n) {q : Fin n → YoungDiagram}
    (F : ∀ r, BoundedSSYTChain N (q r)) (a : Fin N) :
    ∃ t, IsHorizRibbonStrip n (mc1_e hn fun r => (F r).1 a.1) (mc1_e hn fun r => (F r).1 (a.1 + 1))
      t :=
  ⟨_, ((stanton_white_horiz_strip_iff hn _ _ _ _ (mc1_p hn _).1 (mc1_p hn _).2 (mc1_p hn _).2
    _).2
    ⟨(mc1_p hn _).1, fun r => (F r).2.2.2.2 a, rfl⟩).choose_spec.1⟩
private noncomputable def mc1_M {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {lam : YoungDiagram}
    {q : Fin n → YoungDiagram} (hc : HasEmptyNCore n lam) (hq : IsNQuotient n lam q)
    (F : ∀ r, BoundedSSYTChain N (q r)) : BoundedRibbonTableau N n lam :=
  ⟨fun a => (mc1_x hn F a).choose, fun s => mc1_e hn fun r => (F r).1 s,
    mc1_w hn ⟨0, fun _ => ⊥, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
      ((funext fun r => (F r).2.1 : (fun r => (F r).1 0) = _).symm ▸ mc1_Y hn),
    mc1_w hn hc ((funext fun r => (F r).2.2.1 : (fun r => (F r).1 N) = _).symm ▸ hq),
    fun a => (mc1_x hn F a).choose_spec⟩
private noncomputable def stantonWhiteBoundedEquiv {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    {lam : YoungDiagram} {quot : Fin n → YoungDiagram}
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot) :
    BoundedRibbonTableau N n lam ≃ (∀ r : Fin n, BoundedSSYT N (quot r)) :=
  (Equiv.mk (mc1_L hn N hcore hq) (mc1_M hn N hcore hq)
    (fun T => Subtype.ext <| funext fun a => by
      let G := mc1_L hn N hcore hq T; have ⟨_, hN, st⟩ := T.2.choose_spec
      have se : ∀ s ≤ N, mc1_e hn (fun r => (G r).1 s) = T.2.choose s := fun s hs => mc1_w hn
        (mc1_K hn (hN.symm ▸ hcore) st s hs) (by
          change IsNQuotient n _ fun r => if s ≤ N then _ else _
          simp only [if_pos hs]; exact mc1_n hn _)
      have h2 : IsHorizRibbonStrip n _ _ ((mc1_M hn N hcore hq G).1 a) := (mc1_x hn G a).choose_spec
      rw [se _ a.2.le, se _ a.2] at h2
      exact (horiz_ribbon_strip_unique_and_top_boundary hn _ _).1 _ _ h2 (st a))
    (fun F => funext fun r => Subtype.ext <| funext fun s => by
      let T' := mc1_M hn N hcore hq F
      change (if s ≤ N then _ else quot r) = (F r).1 s; split_ifs with hs
      · have sp := T'.2.choose_spec
        have se : ∀ t ≤ N, T'.2.choose t = mc1_e hn fun r => (F r).1 t := fun t ht => by
          induction e : N - t generalizing t with
          | zero =>
            obtain rfl : t = N := by omega
            exact sp.2.1.trans (mc1_w hn hcore
              (by rwa [show (fun r => (F r).1 t) = quot from funext fun r => (F r).2.2.1])).symm
          | succ _ ih =>
            have l : t < N := by omega
            have h2 : IsHorizRibbonStrip n _ _ (T'.1 ⟨t, l⟩) := (mc1_x hn F ⟨t, l⟩).choose_spec
            rw [← ih (t + 1) l (by omega)] at h2
            exact horizRibbonStrip_shape_eq hn (sp.2.2 ⟨t, l⟩) h2
        exact congrFun (mc1_J hn (se s hs ▸ (mc1_p hn _).2)) r
      · exact ((F r).2.2.2.1 s (not_le.1 hs).le).symm)).trans
    (Equiv.piCongrRight fun r => (boundedSSYTEquivChain N (quot r)).symm)

open Finset MvPolynomial in
/-- Stanton--White factorization `ribbonGenPoly N n lam = ∏ r, schurPoly N (quot r)`. -/
theorem stanton_white_schur_product {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot) :
    ribbonGenPoly N n lam = ∏ r : Fin n, schurPoly N (quot r) := by
  classical
  have qa (T : BoundedRibbonTableau N n lam) {s} (hs : s ≤ N) : IsNQuotient n (T.2.choose s)
      fun r => (boundedSSYTEquivChain N (quot r) (stantonWhiteBoundedEquiv hn N hcore hq T r)).1 s
      := (show (fun r => _) = mc1_q hn (T.2.choose s) from funext fun r =>
        ((congrArg (·.1 s) ((boundedSSYTEquivChain N (quot r)).apply_symm_apply
          (mc1_L hn N hcore hq T r))).trans (if_pos hs))).symm ▸ mc1_n hn _
  generalize stantonWhiteBoundedEquiv hn N hcore hq = e at qa
  let fr r := Fintype.ofFinite (BoundedSSYT N (quot r))
  have := Finite.of_equiv _ e.symm; let fl := Fintype.ofFinite (BoundedRibbonTableau N n lam)
  rw [show ribbonGenPoly N n lam = _ from @finsum_eq_sum_of_fintype _ _ _ fl _]
  simp_rw [show ∀ r, schurPoly N (quot r) = _ from fun r => @finsum_eq_sum_of_fintype _ _ _ (fr r)
    _]
  have ps {α : Type} [Fintype α] {κ : Fin n → Type} [∀ r, Fintype (κ r)] (q : α ≃ ∀ r, κ r)
      (g : α → MvPolynomial ℕ ℤ) (f : ∀ r, κ r → MvPolynomial ℕ ℤ)
      (h : ∀ x, g x = ∏ r, f r (q x r)) : ∑ x, g x = ∏ r, ∑ y, f r y :=
    (Fintype.sum_equiv q _ _ h).trans (Fintype.prod_sum f).symm
  refine @ps _ fl _ fr e _ _ fun T => ?_
  have ⟨_, hN, st⟩ := T.2.choose_spec
  let F r (a : ℕ) := (quot r).cells.filter fun p => (e T r).1 p.1 p.2 = a
  have hl (a : Fin N) : (T.1 a).length = ∑ r, (F r a.1).card := by
    rw [← ((stanton_white_horiz_strip_iff hn _ _ _ _ (mc1_K hn (hN.symm ▸ hcore) st _ a.2)
      (qa T a.2.le) (qa T a.2) _).1 ⟨_, st a, rfl⟩).2.2]
    refine sum_congr rfl fun r _ => ?_
    let G k := (quot r).cells.filter fun p => (e T r).1 p.1 p.2 < k
    change (G (a.1 + 1)).card - (G a.1).card = _
    rw [← card_sdiff_of_subset fun _ h => mem_filter.2 ⟨(mem_filter.1 h).1, by
      have := (mem_filter.1 h).2; omega⟩]
    exact congrArg card (Finset.ext fun _ => by simp only [F, mem_sdiff, mem_filter]; exact
      ⟨fun ⟨⟨m, l⟩, g⟩ => ⟨m, le_antisymm (Nat.le_of_lt_succ l) (not_lt.1 (g ⟨m, ·⟩))⟩,
        fun ⟨m, w⟩ => ⟨⟨m, w ▸ lt_add_one _⟩, fun ⟨_, l⟩ => lt_irrefl _ (w ▸ l)⟩⟩)
  rw [prod_congr rfl fun a _ => by rw [hl a, ← prod_pow_eq_pow_sum], prod_comm]
  refine (prod_congr rfl fun r _ => ?_).symm
  rw [show (quot r).cells = univ.biUnion fun a : Fin N => F r a.1 from Finset.ext fun p => by
      simp only [F, mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨fun m => ⟨⟨_, (e T r).2 _ _ (((quot r).mem_cells _).1 m)⟩, m, rfl⟩, fun ⟨_, m, _⟩ =>
        m⟩, prod_biUnion fun _ _ _ _ h => disjoint_left.2 fun _ a b =>
      h (Fin.ext ((mem_filter.1 a).2.symm.trans (mem_filter.1 b).2))]
  exact prod_congr rfl fun _ _ => (prod_congr rfl fun _ h =>
    congrArg X (mem_filter.1 h).2).trans (prod_const _)
private lemma readingPrecedes_irrefl (mode : ReadingMode) (R : Finset (ℕ × ℕ)) :
    ¬ ReadingPrecedes mode R R := by
  cases mode <;> rintro ⟨_, _, g₁, g₂, _⟩
  · cases ribbonTail_unique g₁ g₂; omega
  · cases ribbonHead_unique g₁ g₂; omega
  · cases ribbonHead_unique g₁ g₂; omega
  · cases ribbonTail_unique g₁ g₂; omega
  · cases ribbonHead_unique g₁ g₂; omega

private lemma readingPrecedes_trans (mode : ReadingMode) {R₁ R₂ R₃ : Finset (ℕ × ℕ)}
    (h₁₂ : ReadingPrecedes mode R₁ R₂) (h₂₃ : ReadingPrecedes mode R₂ R₃) :
    ReadingPrecedes mode R₁ R₃ := by
  cases mode <;> rcases h₁₂ with ⟨_, _, a₁, a₂, _⟩ <;> rcases h₂₃ with ⟨_, _, b₂, b₃, _⟩
  · cases ribbonTail_unique a₂ b₂; exact ⟨_, _, a₁, b₃, by omega⟩
  · cases ribbonHead_unique a₂ b₂; exact ⟨_, _, a₁, b₃, by omega⟩
  · cases ribbonHead_unique a₂ b₂; exact ⟨_, _, a₁, b₃, by omega⟩
  · cases ribbonTail_unique a₂ b₂; exact ⟨_, _, a₁, b₃, by omega⟩
  · cases ribbonHead_unique a₂ b₂; exact ⟨_, _, a₁, b₃, by omega⟩

private lemma readingPrecedes_total (mode : ReadingMode) {R₁ R₂ : Finset (ℕ × ℕ)}
    (hdisj : Disjoint R₁ R₂) {h₁ t₁ h₂ t₂ : ℕ × ℕ}
    (hh₁ : IsRibbonHead R₁ h₁) (ht₁ : IsRibbonTail R₁ t₁)
    (hh₂ : IsRibbonHead R₂ h₂) (ht₂ : IsRibbonTail R₂ t₂) :
    ReadingPrecedes mode R₁ R₂ ∨ ReadingPrecedes mode R₂ R₁ := by
  have hh : h₁.1 ≠ h₂.1 ∨ h₁.2 ≠ h₂.2 := by
    by_contra hc
    exact Finset.disjoint_left.1 hdisj hh₁.1 ((Prod.ext (by omega) (by omega) : h₁ = h₂) ▸ hh₂.1)
  have ht : t₁.1 ≠ t₂.1 ∨ t₁.2 ≠ t₂.2 := by
    by_contra hc
    exact Finset.disjoint_left.1 hdisj ht₁.1 ((Prod.ext (by omega) (by omega) : t₁ = t₂) ▸ ht₂.1)
  cases mode
  · exact (Classical.em (t₁.2 < t₂.2 ∨ t₁.2 = t₂.2 ∧ t₂.1 < t₁.1)).imp
      (⟨t₁, t₂, ht₁, ht₂, ·⟩) fun _ => ⟨t₂, t₁, ht₂, ht₁, by omega⟩
  · exact (Classical.em (h₁.2 < h₂.2 ∨ h₁.2 = h₂.2 ∧ h₂.1 < h₁.1)).imp
      (⟨h₁, h₂, hh₁, hh₂, ·⟩) fun _ => ⟨h₂, h₁, hh₂, hh₁, by omega⟩
  · exact (Classical.em (h₂.1 < h₁.1 ∨ h₁.1 = h₂.1 ∧ h₁.2 < h₂.2)).imp
      (⟨h₁, h₂, hh₁, hh₂, ·⟩) fun _ => ⟨h₂, h₁, hh₂, hh₁, by omega⟩
  · exact (Classical.em (t₂.1 < t₁.1 ∨ t₁.1 = t₂.1 ∧ t₁.2 < t₂.2)).imp
      (⟨t₁, t₂, ht₁, ht₂, ·⟩) fun _ => ⟨t₂, t₁, ht₂, ht₁, by omega⟩
  · exact (Classical.em ((h₁.2 : ℤ) - h₁.1 < h₂.2 - h₂.1 ∨
        (h₁.2 : ℤ) - h₁.1 = h₂.2 - h₂.1 ∧ h₂.1 < h₁.1)).imp
      (⟨h₁, h₂, hh₁, hh₂, ·⟩) fun _ => ⟨h₂, h₁, hh₂, hh₁, by omega⟩

private lemma mc2_chain_mono {α : Type*} [Preorder α] {f : ℕ → α} {K : ℕ}
    (hf : ∀ s < K, f s ≤ f (s + 1)) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) : f u ≤ f v := by
  induction v with
  | zero => cases Nat.eq_zero_of_le_zero huv; exact le_rfl
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hv)).trans (hf v hv)

private lemma mc2_pairwise_of_succ {α : Type*} {r : α → α → Prop}
    (htr : ∀ {a b c}, r a b → r b c → r a c) {l : List α}
    (hs : ∀ (i : ℕ) (hi : i + 1 < l.length), r (l[i]'(Nat.lt_of_succ_lt hi)) l[i + 1]) :
    l.Pairwise r := by
  refine List.pairwise_iff_getElem.2 fun i j _ hj hij => ?_
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact hs i hj
    · exact htr (ih (Nat.lt_of_succ_lt hj) hlt) (hs j hj)

private lemma mc2_strip_empty {n : ℕ} (mu : YoungDiagram) : IsHorizRibbonStrip n mu mu [] :=
  ⟨fun _ => mu, rfl, rfl, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩

private lemma mc2_strip_nil_eq {n : ℕ} {mu lam : YoungDiagram}
    (h : IsHorizRibbonStrip n mu lam []) : mu = lam := by
  rcases h with ⟨_, h0, hk, _, _⟩; exact h0.symm.trans hk

private lemma mc2_skewRibbon_ht {n : ℕ} (hn : 1 ≤ n) {mu lam : YoungDiagram}
    (h : IsSkewRibbon n mu lam) :
    (∃ p, IsRibbonHead (lam.cells \ mu.cells) p) ∧
      ∃ q, IsRibbonTail (lam.cells \ mu.cells) q := by
  rcases (isSkewRibbon_iff_betaDrop hn (Nat.le_succ (lam.colLen 0))).1 h with
    ⟨hm, b, hb, hnb, hnot, hset⟩
  rcases skewRibbon_head_tail_of_betaDrop hn (Nat.le_succ _) hm hb hnb hnot hset with
    ⟨_, _, _, _, _, _, _, hh, ht⟩
  exact ⟨⟨_, hh⟩, ⟨_, ht⟩⟩

private lemma mc2_strip_props {n : ℕ} {mu lam : YoungDiagram} {ts : List (Finset (ℕ × ℕ))}
    (h : IsHorizRibbonStrip n mu lam ts) :
    mu ≤ lam ∧ (∀ R ∈ ts, R ⊆ lam.cells \ mu.cells) ∧ ts.Pairwise Disjoint ∧
      lam.cells.card = mu.cells.card + ts.length * n := by
  rcases h with ⟨nu, h0, hk, hrib, _⟩
  have hm : ∀ {u v}, u ≤ v → v ≤ ts.length → nu u ≤ nu v :=
    mc2_chain_mono fun s hs => (hrib ⟨s, hs⟩).2.1
  refine ⟨h0 ▸ hk ▸ hm (Nat.zero_le _) le_rfl, ?_, ?_, ?_⟩
  · intro R hR p hp
    rcases List.mem_iff_get.1 hR with ⟨s, rfl⟩
    rw [(hrib s).1, Finset.mem_sdiff] at hp
    exact Finset.mem_sdiff.2 ⟨hk ▸ YoungDiagram.cells_subset_iff.2 (hm s.2 le_rfl) hp.1,
      fun hpm => hp.2 (YoungDiagram.cells_subset_iff.2
        (hm (Nat.zero_le _) (le_of_lt s.2)) (h0.symm ▸ hpm))⟩
  · refine List.pairwise_iff_getElem.2 fun i j hi hj hij =>
      Finset.disjoint_left.2 fun p h1 h2 => ?_
    have g1 : ts[i] = (nu (i + 1)).cells \ (nu i).cells := (hrib ⟨i, hi⟩).1
    have g2 : ts[j] = (nu (j + 1)).cells \ (nu j).cells := (hrib ⟨j, hj⟩).1
    rw [g1, Finset.mem_sdiff] at h1; rw [g2, Finset.mem_sdiff] at h2
    exact h2.2 (YoungDiagram.cells_subset_iff.2 (hm hij (le_of_lt hj)) h1.1)
  · have hstep : ∀ t ≤ ts.length, (nu t).cells.card = (nu 0).cells.card + t * n := fun t => by
      induction t with
      | zero => intro _; simp only [Nat.zero_mul, add_zero]
      | succ t ih =>
        intro ht
        have hsub := YoungDiagram.cells_subset_iff.2 (hrib ⟨t, ht⟩).2.1
        have hsc := (hrib ⟨t, ht⟩).2.2.1
        rw [Finset.card_sdiff_of_subset hsub] at hsc
        have hle := Finset.card_le_card hsub; dsimp only at hsc hle
        have hih := ih (le_of_lt ht); rw [Nat.succ_mul]; omega
    simpa only [h0, hk] using hstep ts.length le_rfl

private lemma mc2_tab_unpack {n N : ℕ} {lam gamma : YoungDiagram}
    (T : RibbonTableau n lam gamma) (hN : gamma.colLen 0 ≤ N) :
    ∃ sh : ℕ → YoungDiagram, sh 0 = ⊥ ∧ (∀ s, N ≤ s → sh s = lam) ∧
      (∀ u v, u ≤ v → sh u ≤ sh v) ∧ (∀ s, sh s ≤ lam) ∧ (∀ a, N ≤ a → T.1 a = []) ∧
      ∀ a, (T.1 a).length = gamma.rowLen a ∧
        IsHorizRibbonStrip n (sh a) (sh (a + 1)) (T.1 a) := by
  rcases T.2 with ⟨sh, h0, hlay, d, hd0, hshd⟩
  have hc : ∀ u, (∀ a, u ≤ a → gamma.rowLen a = 0) → ∀ v, u ≤ v → sh v = sh u := by
    intro u hu v huv
    induction v with
    | zero => cases Nat.eq_zero_of_le_zero huv; rfl
    | succ v ih =>
      rcases eq_or_lt_of_le huv with rfl | hlt
      · rfl
      · have hnil := List.eq_nil_of_length_eq_zero
          ((hlay v).1.trans (hu v (Nat.le_of_lt_succ hlt)))
        exact (mc2_strip_nil_eq (hnil ▸ (hlay v).2)).symm.trans (ih (Nat.le_of_lt_succ hlt))
  have hN0 := colLen_zero_le_iff.1 hN
  have hshN : sh N = lam := (le_total N d).elim
    (fun h => (hc N hN0 d h).symm.trans hshd) fun h => (hc d hd0 N h).trans hshd
  have hge : ∀ s, N ≤ s → sh s = lam := fun s hs => (hc N hN0 s hs).trans hshN
  have hmo : ∀ u v, u ≤ v → sh u ≤ sh v := fun u v huv =>
    mc2_chain_mono (K := v) (fun s _ => (mc2_strip_props (hlay s).2).1) huv le_rfl
  exact ⟨sh, h0, hge, hmo, fun s => (le_total s N).elim (fun h => hshN ▸ hmo s N h)
    fun h => le_of_eq (hge s h),
    fun a ha => List.eq_nil_of_length_eq_zero ((hlay a).1.trans (hN0 a ha)), hlay⟩

private lemma exists_unique_reading_list (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    {lam gamma : YoungDiagram} (T : RibbonTableau n lam gamma) :
    ∃! items : List (ℕ × Finset (ℕ × ℕ)),
      items.Pairwise (fun x y => ReadingPrecedes mode x.2 y.2) ∧
      (∀ (a : ℕ) (R : Finset (ℕ × ℕ)), (a, R) ∈ items ↔ R ∈ T.1 a) := by
  rcases mc2_tab_unpack T le_rfl with ⟨_, _, _, hmo, _, hnil, hlay⟩
  let raw : List (ℕ × Finset (ℕ × ℕ)) :=
    (List.range (gamma.colLen 0)).flatMap fun a => (T.1 a).map (a, ·)
  have hrm : ∀ a R, (a, R) ∈ raw ↔ R ∈ T.1 a := fun a R => by
    simp only [raw, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    refine ⟨fun ⟨_, _, _, hR, rfl, rfl⟩ => hR, fun hR => ⟨a, ?_, R, hR, rfl, rfl⟩⟩
    by_contra hge; exact List.not_mem_nil (hnil a (not_lt.1 hge) ▸ hR)
  have hrpw : raw.Pairwise fun x y => Disjoint x.2 y.2 := by
    refine List.pairwise_flatMap.2
      ⟨fun a _ => List.pairwise_map.2 (mc2_strip_props (hlay a).2).2.2.1, ?_⟩
    refine List.nodup_range.imp_of_mem fun {a₁ a₂} _ _ hne x hx y hy => ?_
    rcases List.mem_map.1 hx with ⟨R₁, hR₁, rfl⟩
    rcases List.mem_map.1 hy with ⟨R₂, hR₂, rfl⟩
    have dl : ∀ {u v} (_ : u < v) {A B}, A ∈ T.1 u → B ∈ T.1 v → Disjoint A B :=
      fun {u v} h {A B} hA hB => Finset.disjoint_left.2 fun _ p1 p2 =>
        (Finset.mem_sdiff.1 ((mc2_strip_props (hlay v).2).2.1 B hB p2)).2
          (YoungDiagram.cells_subset_iff.2 (hmo (u + 1) v (Nat.succ_le_of_lt h))
            (Finset.mem_sdiff.1 ((mc2_strip_props (hlay u).2).2.1 A hA p1)).1)
    exact (lt_or_gt_of_ne hne).elim (fun h => dl h hR₁ hR₂) fun h => (dl h hR₂ hR₁).symm
  have hht : ∀ x ∈ raw, (∃ h, IsRibbonHead x.2 h) ∧ ∃ t, IsRibbonTail x.2 t := fun x hx => by
    rcases (hlay x.1).2 with ⟨_, _, _, hrib, _⟩
    rcases List.mem_iff_get.1 ((hrm x.1 x.2).1 hx) with ⟨s, he⟩
    simpa only [← he, (hrib s).1] using mc2_skewRibbon_ht hn (hrib s).2
  have hsort : ∀ l : List (ℕ × Finset (ℕ × ℕ)),
      l.Pairwise (fun x y => Disjoint x.2 y.2) →
      (∀ x ∈ l, (∃ h, IsRibbonHead x.2 h) ∧ ∃ t, IsRibbonTail x.2 t) →
      ∃ sl : List (ℕ × Finset (ℕ × ℕ)),
        sl.Perm l ∧ sl.Pairwise fun x y => ReadingPrecedes mode x.2 y.2 := by
    intro l; induction l with
    | nil => exact fun _ _ => ⟨[], List.Perm.nil, List.Pairwise.nil⟩
    | cons x rs ih =>
      intro hpw ht
      have ⟨hdx, hpw'⟩ := List.pairwise_cons.1 hpw
      rcases ih hpw' (fun y hy => ht y (List.mem_cons_of_mem x hy)) with ⟨sr, hp, hsp⟩
      rcases ht x List.mem_cons_self with ⟨⟨_, hhx⟩, ⟨_, htx⟩⟩
      have hins : ∀ s : List (ℕ × Finset (ℕ × ℕ)),
          s.Pairwise (fun a b => ReadingPrecedes mode a.2 b.2) →
          (∀ y ∈ s, Disjoint x.2 y.2 ∧ (∃ h, IsRibbonHead y.2 h) ∧ ∃ t, IsRibbonTail y.2 t) →
          ∃ s' : List (ℕ × Finset (ℕ × ℕ)),
            s'.Perm (x :: s) ∧ s'.Pairwise fun a b => ReadingPrecedes mode a.2 b.2 := by
        intro s; induction s with
        | nil => exact fun _ _ => ⟨[x], List.Perm.refl _, List.pairwise_singleton _ x⟩
        | cons y t iht =>
          intro hst hall
          have ⟨hyt, htp⟩ := List.pairwise_cons.1 hst
          rcases hall y List.mem_cons_self with ⟨hdxy, ⟨_, hhy⟩, ⟨_, hty⟩⟩
          rcases readingPrecedes_total mode hdxy hhx htx hhy hty with hxy | hyx
          · exact ⟨x :: y :: t, List.Perm.refl _, List.pairwise_cons.2 ⟨fun z hz =>
              (List.mem_cons.1 hz).elim (fun e => e ▸ hxy)
                fun h => readingPrecedes_trans mode hxy (hyt z h), hst⟩⟩
          · rcases iht htp (fun z hz => hall z (List.mem_cons_of_mem y hz)) with ⟨t', hpt, hpwt⟩
            exact ⟨y :: t', (hpt.cons y).trans (List.Perm.swap x y t),
              List.pairwise_cons.2 ⟨fun z hz =>
                (List.mem_cons.1 (hpt.subset hz)).elim (fun e => e ▸ hyx) (hyt z), hpwt⟩⟩
      rcases hins sr hsp (fun y hy =>
        ⟨hdx y (hp.subset hy), ht y (List.mem_cons_of_mem x (hp.subset hy))⟩) with ⟨sl, h1, h2⟩
      exact ⟨sl, h1.trans (hp.cons x), h2⟩
  rcases hsort raw hrpw hht with ⟨items, hp, hpw⟩
  refine ⟨items, ⟨hpw, fun a R => hp.mem_iff.trans (hrm a R)⟩, fun it' ⟨hpw', hm'⟩ => ?_⟩
  have nd : ∀ {l : List (ℕ × Finset (ℕ × ℕ))},
      l.Pairwise (fun x y => ReadingPrecedes mode x.2 y.2) → l.Nodup :=
    fun h => h.imp fun h1 => by rintro rfl; exact readingPrecedes_irrefl mode _ h1
  exact ((List.perm_ext_iff_of_nodup (nd hpw') (nd hpw)).2 fun ⟨a, R⟩ =>
    (hm' a R).trans (hp.mem_iff.trans (hrm a R)).symm).eq_of_pairwise
      (fun x _ _ _ h1 h2 =>
        (readingPrecedes_irrefl mode x.2 (readingPrecedes_trans mode h1 h2)).elim) hpw' hpw

private lemma mc2_filter_gt_split (B : Finset ℕ) {u v : ℕ} (huv : u ≤ v) :
    (B.filter (u < ·)).card =
      (B.filter (v < ·)).card + (B.filter fun x => u < x ∧ x ≤ v).card := by
  have hsub : B.filter (v < ·) ⊆ B.filter (u < ·) :=
    fun _ hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
      lt_of_le_of_lt huv (Finset.mem_filter.1 hx).2⟩
  have hsd : B.filter (u < ·) \ B.filter (v < ·) = B.filter fun x => u < x ∧ x ≤ v := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, not_lt.1 fun g => h3 ⟨h1, g⟩⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun g => not_lt_of_ge h3 g.2⟩⟩
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsd, add_comm] at hc; exact hc.symm

private lemma mc2_filter_gt_erase {B : Finset ℕ} {b : ℕ} (hb : b ∈ B) (u : ℕ) :
    (B.filter (u < ·)).card = ((B.erase b).filter (u < ·)).card + if u < b then 1 else 0 := by
  conv_lhs => rw [← Finset.insert_erase hb]
  rw [Finset.filter_insert]
  by_cases h : u < b
  · rw [if_pos h, if_pos h]
    exact Finset.card_insert_of_notMem fun hm =>
      (Finset.mem_erase.1 (Finset.mem_filter.1 hm).1).1 rfl
  · rw [if_neg h, if_neg h, add_zero]

private lemma mc2_beta_step_precedes (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    {nu₀ nu₁ nu₂ : YoungDiagram} {L b₁ b₂ : ℕ}
    (hL₀ : nu₀.colLen 0 ≤ L) (hL₁ : nu₁.colLen 0 ≤ L) (hL₂ : nu₂.colLen 0 ≤ L)
    (hb₁ : b₁ ∈ betaSetAt nu₁ L) (hnb₁ : n ≤ b₁) (hnot₁ : b₁ - n ∉ betaSetAt nu₁ L)
    (hset₁ : betaSetAt nu₀ L = insert (b₁ - n) ((betaSetAt nu₁ L).erase b₁))
    (hb₂ : b₂ ∈ betaSetAt nu₂ L) (hnb₂ : n ≤ b₂) (hnot₂ : b₂ - n ∉ betaSetAt nu₂ L)
    (hset₂ : betaSetAt nu₁ L = insert (b₂ - n) ((betaSetAt nu₂ L).erase b₂)) :
    ReadingPrecedes mode (nu₁.cells \ nu₀.cells) (nu₂.cells \ nu₁.cells) ↔ b₁ < b₂ := by
  have hne : b₁ ≠ b₂ := fun e => by
    rw [e, hset₂, Finset.mem_insert, Finset.mem_erase] at hb₁; omega
  rcases skewRibbon_head_tail_of_betaDrop hn hL₁ hL₀ hb₁ hnb₁ hnot₁ hset₁ with
    ⟨i₁, j₁, hi₁j₁, hj₁L, hbi₁, hbj₁, _, hh₁, ht₁⟩
  rcases skewRibbon_head_tail_of_betaDrop hn hL₂ hL₁ hb₂ hnb₂ hnot₂ hset₂ with
    ⟨i₂, j₂, hi₂j₂, hj₂L, hbi₂, hbj₂, _, hh₂, ht₂⟩
  let B₁ := (betaSetAt nu₁ L).erase b₁
  have dj₁ : (B₁.filter (b₁ - n < ·)).card = j₁ := by
    have c := count_gt_betaFun nu₀ hj₁L
    rwa [hbj₁, hset₁, Finset.filter_insert, if_neg (lt_irrefl _)] at c
  have dj₂ : (B₁.filter (b₂ - n < ·)).card + (if b₂ - n < b₁ then 1 else 0) = j₂ := by
    have c := count_gt_betaFun nu₁ hj₂L
    rwa [hbj₂, mc2_filter_gt_erase hb₁] at c
  have hfwd : b₁ < b₂ → ReadingPrecedes mode (nu₁.cells \ nu₀.cells) (nu₂.cells \ nu₁.cells) := by
    intro hlt
    have ⟨hhr, hhc⟩ := (beta_step_iff_head_order hn hL₀ hL₁ hL₂
      hb₁ hnb₁ hnot₁ hset₁ hb₂ hnb₂ hnot₂ hset₂ hh₁ hh₂).2 hlt
    have hsp := mc2_filter_gt_split B₁ (show b₁ - n ≤ b₂ - n by omega)
    have htail : j₂ ≤ j₁ ∧ nu₀.rowLen j₁ < nu₁.rowLen j₂ := by
      by_cases hbb : b₂ - n < b₁
      · rw [if_pos hbb] at dj₂
        have hpos : 1 ≤ (B₁.filter fun x => b₁ - n < x ∧ x ≤ b₂ - n).card :=
          Finset.card_pos.2 ⟨b₂ - n, Finset.mem_filter.2 ⟨Finset.mem_erase.2
            ⟨by omega, hset₂ ▸ Finset.mem_insert_self _ _⟩, by omega, le_rfl⟩⟩
        have hle : (B₁.filter fun x => b₁ - n < x ∧ x ≤ b₂ - n).card ≤ b₂ - n - (b₁ - n) := by
          rw [← Nat.card_Ioc (b₁ - n) (b₂ - n)]
          exact Finset.card_le_card fun _ hx => Finset.mem_Ioc.2 (Finset.mem_filter.1 hx).2
        unfold betaFun at hbj₁ hbj₂; omega
      · rw [if_neg hbb] at dj₂
        have hmem : b₁ ∈ Finset.Ioc (b₁ - n) (b₂ - n) := Finset.mem_Ioc.2 ⟨by omega, by omega⟩
        have hle := Finset.card_le_card (s := B₁.filter fun x => b₁ - n < x ∧ x ≤ b₂ - n)
          (t := (Finset.Ioc (b₁ - n) (b₂ - n)).erase b₁) fun _ hx => Finset.mem_erase.2
            ⟨(Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).1,
              Finset.mem_Ioc.2 (Finset.mem_filter.1 hx).2⟩
        rw [Finset.card_erase_of_mem hmem, Nat.card_Ioc] at hle
        unfold betaFun at hbj₁ hbj₂; omega
    dsimp only at hhr hhc
    cases mode
    · exact ⟨_, _, ht₁, ht₂, Or.inl htail.2⟩
    · exact ⟨_, _, hh₁, hh₂, Or.inl hhc⟩
    · exact ⟨_, _, hh₁, hh₂, by omega⟩
    · exact ⟨_, _, ht₁, ht₂, by omega⟩
    · exact ⟨_, _, hh₁, hh₂, Or.inl (by omega)⟩
  refine ⟨fun h => (lt_or_gt_of_ne hne).resolve_right fun hgt => ?_, hfwd⟩
  refine readingPrecedes_irrefl mode _ (readingPrecedes_trans mode h ?_)
  have hb₁2 : b₁ ∈ betaSetAt nu₂ L := by
    rw [hset₂, Finset.mem_insert, Finset.mem_erase] at hb₁
    exact (hb₁.resolve_left (by omega)).2
  let B₂ := (betaSetAt nu₂ L).erase b₁
  have c1 : (B₂.filter (b₁ < ·)).card = i₁ := by
    have c := count_gt_betaFun nu₁ (lt_of_le_of_lt hi₁j₁ hj₁L)
    rw [hbi₁] at c; rw [← c, hset₂, Finset.filter_insert, if_neg (by omega)]
    congr 1; ext x; simp only [B₂, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨_, h2⟩, h3⟩ => ⟨⟨by omega, h2⟩, h3⟩⟩
  have c2 : (B₂.filter (b₂ < ·)).card + 1 = i₂ := by
    have c := count_gt_betaFun nu₂ (lt_of_le_of_lt hi₂j₂ hj₂L)
    rwa [hbi₂, mc2_filter_gt_erase hb₁2, if_pos hgt] at c
  have sh := mc2_filter_gt_split B₂ (le_of_lt hgt)
  have lh : (B₂.filter fun x => b₂ < x ∧ x ≤ b₁).card ≤ b₁ - b₂ - 1 := by
    rw [← Nat.card_Ioo b₂ b₁]
    exact Finset.card_le_card fun _ hx => by
      rcases Finset.mem_filter.1 hx with ⟨h1, h2, _⟩
      have := (Finset.mem_erase.1 h1).1; exact Finset.mem_Ioo.2 ⟨h2, by omega⟩
  rw [if_pos (by omega)] at dj₂
  have st := mc2_filter_gt_split B₁ (show b₂ - n ≤ b₁ - n by omega)
  have lt' : (B₁.filter fun x => b₂ - n < x ∧ x ≤ b₁ - n).card ≤ b₁ - n - (b₂ - n) - 1 := by
    rw [← Nat.card_Ioo (b₂ - n) (b₁ - n)]
    exact Finset.card_le_card fun x hx => by
      rcases Finset.mem_filter.1 hx with ⟨h1, h2, _⟩
      have : x ≠ b₁ - n := fun e => hnot₁ (e ▸ (Finset.mem_erase.1 h1).2)
      exact Finset.mem_Ioo.2 ⟨h2, by omega⟩
  have ho : i₁ < i₂ ∧ nu₂.rowLen i₂ - 1 ≤ nu₁.rowLen i₁ - 1 := by
    unfold betaFun at hbi₁ hbi₂; omega
  have to' : j₁ < j₂ ∧ nu₁.rowLen j₂ ≤ nu₀.rowLen j₁ := by
    unfold betaFun at hbj₁ hbj₂; omega
  cases mode
  · exact ⟨_, _, ht₂, ht₁, by omega⟩
  · exact ⟨_, _, hh₂, hh₁, by omega⟩
  · exact ⟨_, _, hh₂, hh₁, Or.inl ho.1⟩
  · exact ⟨_, _, ht₂, ht₁, Or.inl to'.1⟩
  · exact ⟨_, _, hh₂, hh₁, Or.inl (by omega)⟩

private lemma mc2_core_bot (n : ℕ) : HasEmptyNCore n ⊥ :=
  ⟨0, fun _ => ⊥, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

private lemma mc2_core_step {n : ℕ} {mu lam : YoungDiagram} {ts : List (Finset (ℕ × ℕ))}
    (hc : HasEmptyNCore n mu) (hs : IsHorizRibbonStrip n mu lam ts) : HasEmptyNCore n lam := by
  rcases hc with ⟨k₁, u₁, u10, u1k, us1⟩
  rcases hs with ⟨u₂, u20, u2k, us2, _⟩
  refine ⟨k₁ + ts.length, fun t => if t ≤ k₁ then u₁ t else u₂ (t - k₁),
    by simp only [Nat.zero_le, ↓reduceIte, u10], ?_, fun t ht => ?_⟩
  · by_cases h0 : ts.length = 0
    · simp only [h0, add_zero, le_rfl, ↓reduceIte, u1k, ← u20, ← u2k]
    · simp only [show ¬ k₁ + ts.length ≤ k₁ by omega, ↓reduceIte, add_tsub_cancel_left, u2k]
  · by_cases htk : t < k₁
    · simp only [if_pos (le_of_lt htk), if_pos (Nat.succ_le_of_lt htk)]; exact us1 t htk
    · rcases eq_or_lt_of_le (not_lt.1 htk) with rfl | hgt
      · dsimp only
        rw [if_pos le_rfl, if_neg (by omega), show k₁ + 1 - k₁ = 1 by omega, u1k, ← u20]
        exact (us2 ⟨0, by omega⟩).2
      · simp only [if_neg (show ¬ t ≤ k₁ by omega), if_neg (show ¬ t + 1 ≤ k₁ by omega),
          show t + 1 - k₁ = t - k₁ + 1 by omega]
        exact (us2 ⟨t - k₁, by omega⟩).2

private def mc2_tabEquivBounded {n N : ℕ} {lam gamma : YoungDiagram} (hN : gamma.colLen 0 ≤ N) :
    { T : BoundedRibbonTableau N n lam // ∀ a : Fin N, (T.1 a).length = gamma.rowLen a.1 } ≃
      RibbonTableau n lam gamma where
  toFun := fun ⟨T, hl⟩ =>
    ⟨fun a => if ha : a < N then T.1 ⟨a, ha⟩ else [], by
      rcases T.2 with ⟨sh, h0, hNsh, hst⟩
      refine ⟨fun s => if s < N then sh s else lam, ?_, fun a => ?_,
        N, colLen_zero_le_iff.1 hN, if_neg (lt_irrefl N)⟩
      · dsimp only; split_ifs with hp
        · exact h0
        · cases Nat.eq_zero_of_not_pos hp; exact hNsh.symm.trans h0
      · dsimp only; by_cases ha : a < N
        · rw [dif_pos ha, if_pos ha]
          refine ⟨hl ⟨a, ha⟩, ?_⟩
          split_ifs with h1
          · exact hst ⟨a, ha⟩
          · cases (show a + 1 = N by omega); exact hNsh ▸ hst ⟨a, ha⟩
        · simp only [dif_neg ha, if_neg ha, if_neg (show ¬ a + 1 < N by omega), List.length_nil,
            colLen_zero_le_iff.1 hN a (not_lt.1 ha), true_and]
          exact mc2_strip_empty lam⟩
  invFun T :=
    ⟨⟨fun a => T.1 a.1, by
      rcases mc2_tab_unpack T hN with ⟨sh, h0, hge, _, _, _, hlay⟩
      exact ⟨sh, h0, hge N le_rfl, fun a => (hlay a.1).2⟩⟩,
      fun a => by rcases T.2 with ⟨_, _, hlay, _⟩; exact (hlay a.1).1⟩
  left_inv := fun ⟨_, _⟩ => Subtype.ext (Subtype.ext (funext fun a => dif_pos a.2))
  right_inv T := Subtype.ext (funext fun a => by
    by_cases ha : a < N
    · exact dif_pos ha
    · rcases mc2_tab_unpack T hN with ⟨_, _, _, _, _, hnil, _⟩
      exact (dif_neg ha).trans (hnil a (not_lt.1 ha)).symm)

private lemma mc2_boundedTab_empty {n N : ℕ} {lam : YoungDiagram} (hnc : ¬ HasEmptyNCore n lam) :
    IsEmpty (BoundedRibbonTableau N n lam) :=
  ⟨fun T => hnc <| by
    rcases T.2 with ⟨sh, h0, hN, hst⟩
    have up : ∀ s ≤ N, HasEmptyNCore n (sh s) := fun s => by
      induction s with
      | zero => exact fun _ => h0 ▸ mc2_core_bot n
      | succ s ih => exact fun hs => mc2_core_step (ih (le_of_lt hs)) (hst ⟨s, hs⟩)
    exact hN ▸ up N le_rfl⟩

private lemma mc2_ribbonTableau_finite {n : ℕ} (hn : 1 ≤ n) (lam gamma : YoungDiagram) :
    Finite (RibbonTableau n lam gamma) := by
  let N := gamma.colLen 0
  have : Finite (BoundedRibbonTableau N n lam) := by
    by_cases hc : HasEmptyNCore n lam
    · rcases (nakayama_abacus_core_quotient hn lam).2.1 with ⟨q, hq, _⟩
      exact Finite.of_equiv _ (stantonWhiteBoundedEquiv hn N hc hq).symm
    · have _ := mc2_boundedTab_empty (N := N) hc; exact Finite.of_subsingleton
  exact Finite.of_equiv _ (mc2_tabEquivBounded (n := n) (lam := lam) (le_refl N))

private lemma mc2_coeff_ribbonGenPoly {n : ℕ} (hn : 1 ≤ n) {N : ℕ}
    (lam gamma : YoungDiagram) (hN : gamma.colLen 0 ≤ N) :
    MvPolynomial.coeff (diagramWeight gamma) (ribbonGenPoly N n lam) =
      (Nat.card (RibbonTableau n lam gamma) : ℤ) := by
  classical
  let e := mc2_tabEquivBounded (n := n) (lam := lam) hN
  by_cases hcore : HasEmptyNCore n lam
  · rcases (nakayama_abacus_core_quotient hn lam).2.1 with ⟨q, hq, _⟩
    have : Finite (BoundedRibbonTableau N n lam) :=
      Finite.of_equiv _ (stantonWhiteBoundedEquiv hn N hcore hq).symm
    let ft := Fintype.ofFinite (BoundedRibbonTableau N n lam)
    unfold ribbonGenPoly
    rw [@finsum_eq_sum_of_fintype _ _ _ ft, MvPolynomial.coeff_sum]
    have hmon : ∀ T : BoundedRibbonTableau N n lam,
        (∏ a : Fin N, (MvPolynomial.X a.1 : MvPolynomial ℕ ℤ) ^ (T.1 a).length) =
          MvPolynomial.monomial
            (Finset.univ.sum fun a : Fin N => Finsupp.single a.1 (T.1 a).length) 1 := fun T => by
      have : ∀ S : Finset (Fin N),
          (∏ a ∈ S, (MvPolynomial.X a.1 : MvPolynomial ℕ ℤ) ^ (T.1 a).length) =
            MvPolynomial.monomial (S.sum fun a => Finsupp.single a.1 (T.1 a).length) 1 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rfl
        | @insert _ _ ha ih =>
          have hm : ∀ s t : ℕ →₀ ℕ, (MvPolynomial.monomial s 1 : MvPolynomial ℕ ℤ) *
              MvPolynomial.monomial t 1 = MvPolynomial.monomial (s + t) 1 :=
            fun s t => one_mul (1 : ℤ) ▸ AddMonoidAlgebra.single_mul_single s t (1 : ℤ) 1
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial, hm]
      exact this Finset.univ
    have hcond : ∀ T : BoundedRibbonTableau N n lam,
        (Finset.univ.sum (fun a : Fin N => Finsupp.single a.1 (T.1 a).length) =
          diagramWeight gamma) ↔ ∀ a : Fin N, (T.1 a).length = gamma.rowLen a.1 := fun T => by
      simp only [Finsupp.ext_iff, Finsupp.finsetSum_apply, diagramWeight_apply]
      have hv : ∀ k : ℕ, (∑ a : Fin N, Finsupp.single a.1 (T.1 a).length k) =
          if hk : k < N then (T.1 ⟨k, hk⟩).length else 0 := fun k => by
        split_ifs with hk
        · rw [Finset.sum_eq_single ⟨k, hk⟩
            (fun b _ hb => Finsupp.single_eq_of_ne' fun h => hb (Fin.ext h))
            (fun h => (h (Finset.mem_univ _)).elim), Finsupp.single_eq_same]
        · exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne' fun h => hk (h ▸ b.2)
      simp_rw [hv]
      exact ⟨fun h a => by simpa only [dif_pos a.2] using h a.1, fun h k => by
        split_ifs with hk
        · exact h ⟨k, hk⟩
        · exact (colLen_zero_le_iff.1 hN k (not_lt.1 hk)).symm⟩
    simp_rw [hmon, MvPolynomial.coeff_monomial, hcond]
    let _ := ft; classical
    rw [Finset.sum_boole, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · have heB := mc2_boundedTab_empty (N := N) hcore
    have heR : IsEmpty (RibbonTableau n lam gamma) := ⟨fun T => heB.false (e.symm T).1⟩
    unfold ribbonGenPoly
    rw [@finsum_of_isEmpty _ _ _ heB, @Nat.card_of_isEmpty _ heR, Nat.cast_zero]; rfl

private lemma mc2_kostka_sum {n : ℕ} (hn : 1 ≤ n) {lam : YoungDiagram}
    {quot : Fin n → YoungDiagram} {c : YoungDiagram → ℕ}
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot)
    (hc : IsSchurProductExpansion quot c) (gamma : YoungDiagram) :
    (Nat.card (RibbonTableau n lam gamma) : ℤ) =
      ∑ᶠ nu : YoungDiagram, (c nu : ℤ) *
        MvPolynomial.coeff (diagramWeight gamma) (schurPoly (gamma.colLen 0) nu) := by
  let N := gamma.colLen 0
  have hf := expansion_finite_support hc
  rw [← mc2_coeff_ribbonGenPoly hn lam gamma (le_refl N),
    stanton_white_schur_product hn N lam quot hcore hq, hc N,
    finsum_eq_sum_of_support_subset _ (s := hf.toFinset) fun _ h =>
      hf.mem_toFinset.2 fun hz => h (by simp only [hz, Nat.cast_zero, zero_mul]),
    finsum_eq_sum_of_support_subset _ (s := hf.toFinset) fun _ h =>
      hf.mem_toFinset.2 fun hz => h (by simp only [hz, Nat.cast_zero, zero_mul]),
    MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun nu _ => ?_
  rw [show (c nu : MvPolynomial ℕ ℤ) = MvPolynomial.C (c nu : ℤ) from rfl,
    MvPolynomial.coeff_C_mul]

private lemma mc2_bot_rowLen (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
  by_contra h
  exact YoungDiagram.notMem_bot (i, 0)
    ((⊥ : YoungDiagram).mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))

private lemma mc2_bot_quot {n : ℕ} (hn : 1 ≤ n) : IsNQuotient n ⊥ (fun _ : Fin n => ⊥) := by
  have hc0 : (⊥ : YoungDiagram).colLen 0 ≤ 1 := colLen_zero_le_iff.2 fun i _ => mc2_bot_rowLen i
  refine (isNQuotient_iff_at hn ⊥ _ (m := 1) (le_trans hc0 (by omega))).2 fun r => ?_
  rw [runnerQuotAt_bot hn 1 r.2, Finset.card_range]
  refine ⟨?_, hc0⟩
  ext x
  simp only [betaSetAt, betaFun, Finset.mem_range, Finset.mem_image, mc2_bot_rowLen, zero_add]
  exact ⟨fun h => ⟨0, Nat.zero_lt_one, by omega⟩, fun ⟨_, _, _⟩ => by omega⟩

private lemma mc2_ohs_bot (mu : YoungDiagram) : IsOrdinaryHorizStrip ⊥ mu ↔ mu.colLen 0 ≤ 1 := by
  simp only [IsOrdinaryHorizStrip, bot_le, true_and, mc2_bot_rowLen, Nat.le_zero,
    colLen_zero_le_iff]
  exact ⟨fun h i hi => by cases i with | zero => omega | succ i => exact h i,
    fun h i => h (i + 1) (Nat.le_add_left 1 i)⟩

private lemma mc2_one_core_quot (lam : YoungDiagram) {quot : Fin 1 → YoungDiagram}
    (hq : IsNQuotient 1 lam quot) : HasEmptyNCore 1 lam ∧ quot 0 = lam := by
  have hr : runnerQuotAt 1 lam (lam.colLen 0 * 1) 0 = betaSetAt lam (lam.colLen 0) := by
    ext x
    simp only [runnerQuotAt, Nat.mul_one, Finset.mem_image, Finset.mem_filter, Nat.mod_one,
      and_true, Nat.div_one, exists_eq_right]
  have hL : lam.colLen 0 ≤ lam.colLen 0 * 1 := by rw [Nat.mul_one]
  refine ⟨(hasEmptyNCore_iff_runners_at le_rfl lam hL).2 fun r hlt => ?_, ?_⟩
  · cases Nat.lt_one_iff.1 hlt; rw [hr, card_betaSetAt]
  · have h1 := (isNQuotient_iff_at le_rfl lam quot hL).1 hq 0
    rw [Fin.val_zero, hr, card_betaSetAt] at h1
    exact (eq_of_betaSetAt_eq h1.1 le_rfl h1.2).symm

private lemma mc2_one_strip_mem {mu lam : YoungDiagram} {ts : List (Finset (ℕ × ℕ))}
    (h : IsHorizRibbonStrip 1 mu lam ts) (R : Finset (ℕ × ℕ)) :
    R ∈ ts ↔ ∃ p ∈ lam.cells \ mu.cells, R = {p} := by
  have hsp := mc2_strip_props h
  rcases h with ⟨nu, h0, hk, hrib, _⟩
  refine ⟨fun hR => ?_, fun ⟨p, hp, hRp⟩ => ?_⟩
  · rcases List.mem_iff_get.1 hR with ⟨s, rfl⟩
    rcases Finset.card_eq_one.1 (hrib s).2.2.1 with ⟨p, hp⟩
    refine ⟨p, hsp.2.1 _ (List.get_mem ts s) ?_, (hrib s).1.trans hp⟩
    rw [(hrib s).1, hp]; exact Finset.mem_singleton_self p
  · subst hRp
    have ⟨hp1, hp0⟩ := Finset.mem_sdiff.1 hp
    rw [← hk] at hp1; rw [← h0] at hp0
    have find : ∀ t ≤ ts.length, p ∈ (nu t).cells → ∃ s : Fin ts.length, ts.get s = {p} := by
      intro t; induction t with
      | zero => exact fun _ h => (hp0 h).elim
      | succ t ih =>
        intro ht hpt
        by_cases hpt0 : p ∈ (nu t).cells
        · exact ih (le_of_lt ht) hpt0
        · rcases Finset.card_eq_one.1 (hrib ⟨t, ht⟩).2.2.1 with ⟨q, hq⟩
          have hpq := Finset.mem_singleton.1 (hq ▸ Finset.mem_sdiff.2 ⟨hpt, hpt0⟩)
          exact ⟨⟨t, ht⟩, ((hrib ⟨t, ht⟩).1.trans hq).trans (by rw [hpq])⟩
    rcases find ts.length le_rfl hp1 with ⟨s, hs⟩
    exact hs ▸ List.get_mem ts s

private lemma mc2_singleton_ht (p : ℕ × ℕ) : IsRibbonHead {p} p ∧ IsRibbonTail {p} p :=
  ⟨⟨Finset.mem_singleton_self p, fun _ h => by
      rw [Finset.mem_singleton.1 h]; exact ⟨le_rfl, le_rfl⟩⟩,
    ⟨Finset.mem_singleton_self p, fun _ h => by
      rw [Finset.mem_singleton.1 h]; exact ⟨le_rfl, le_rfl⟩⟩⟩

private lemma mc2_one_yam_eq (mode : ReadingMode) {lam gamma : YoungDiagram}
    (T : RibbonTableau 1 lam gamma) (hy : IsModeYamanouchi mode T) : gamma = lam := by
  rcases hy with ⟨items, hpw, hmem, hyam⟩
  rcases mc2_tab_unpack T le_rfl with ⟨sh, h0, hge, _, hsub, _, hlay⟩
  have hrow : ∀ a p, p ∈ (sh (a + 1)).cells \ (sh a).cells → p.1 = a := by
    intro a; induction a using Nat.strong_induction_on with
    | h a ih =>
      rintro ⟨i, j⟩ hp
      have htop := (horiz_ribbon_strip_unique_and_top_boundary le_rfl (sh a) (sh (a + 1))).2
        (T.1 a) (hlay a).2 {(i, j)} ((mc2_one_strip_mem (hlay a).2 _).2 ⟨(i, j), hp, rfl⟩)
        (i, j) (mc2_singleton_ht (i, j)).1
      have hile : i ≤ a := by
        rcases htop with hi0 | hup
        · omega
        · have find : ∀ t ≤ a, (i - 1, j) ∈ sh t → i - 1 < t := by
            intro t; induction t with
            | zero => exact fun _ h => (YoungDiagram.notMem_bot _ (h0 ▸ h)).elim
            | succ t iht =>
              intro ht hmt
              by_cases hm0 : (i - 1, j) ∈ sh t
              · exact Nat.lt_succ_of_lt (iht (le_of_lt ht) hm0)
              · have := ih t ht (i - 1, j) (Finset.mem_sdiff.2
                  ⟨(YoungDiagram.mem_cells _).2 hmt, fun h => hm0 ((YoungDiagram.mem_cells _).1 h)⟩)
                omega
          have := find a le_rfl hup; omega
      rcases eq_or_lt_of_le hile with rfl | hilt
      · rfl
      · exfalso
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        have hit : (b + 1, ({(i, j)} : Finset (ℕ × ℕ))) ∈ items :=
          (hmem _ _).2 ((mc2_one_strip_mem (hlay _).2 _).2 ⟨(i, j), hp, rfl⟩)
        rcases List.append_of_mem hit with ⟨pre, post, hsp⟩
        let suf := (b + 1, ({(i, j)} : Finset (ℕ × ℕ))) :: post
        have hza : (suf.map Prod.fst).count b = 0 := List.count_eq_zero.2 fun hin => by
          rcases List.mem_map.1 hin with ⟨⟨x, R⟩, hxR, hxb⟩
          dsimp only at hxb; rw [hxb] at hxR
          have hpost : (b, R) ∈ post := (List.mem_cons.1 hxR).resolve_left fun e => by
            have := (Prod.mk.inj e).1; omega
          have hpw' := hpw; rw [hsp] at hpw'
          have hpr : ReadingPrecedes mode {(i, j)} R :=
            (List.pairwise_cons.1 (List.pairwise_append.1 hpw').2.1).1 (b, R) hpost
          rcases (mc2_one_strip_mem (hlay b).2 R).1
            ((hmem b R).1 (hsp ▸ List.mem_append_right pre hxR)) with ⟨⟨ri, rk⟩, hrp, rfl⟩
          have hri : ri = b := ih b (Nat.lt_succ_self b) (ri, rk) hrp; rw [hri] at hrp hpr
          have h1 := (sh (b + 1)).mem_iff_lt_rowLen.1
            ((YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hrp).1)
          have h2 := (sh (b + 1)).rowLen_anti i b (Nat.le_of_lt_succ hilt)
          have h3 : (sh (b + 1)).rowLen i ≤ j := not_lt.1 fun h => (Finset.mem_sdiff.1 hp).2
            ((YoungDiagram.mem_cells _).2 ((sh (b + 1)).mem_iff_lt_rowLen.2 h))
          cases mode <;> rcases hpr with ⟨_, _, g₁, g₂, ho⟩ <;>
            rw [Finset.mem_singleton.1 g₁.1, Finset.mem_singleton.1 g₂.1] at ho <;>
            dsimp only at ho <;> omega
        have hle := hyam (suf.map Prod.fst) ⟨pre.map Prod.fst, by rw [← List.map_append, ← hsp]⟩ b
        have hpos : 0 < (suf.map Prod.fst).count (b + 1) :=
          List.count_pos_iff.2 (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)
        omega
  refine ext_rowLen fun a => ?_
  have hsd : (sh (a + 1)).cells \ (sh a).cells = lam.row a := by
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_row_iff]
    refine ⟨fun h => ⟨hsub _ h.1, hrow a (i, j) (Finset.mem_sdiff.2
      ⟨(YoungDiagram.mem_cells _).2 h.1, fun g => h.2 ((YoungDiagram.mem_cells _).1 g)⟩)⟩, ?_⟩
    rintro ⟨hl, hia⟩; rw [hia] at hl ⊢
    have find : ∀ t, (a, j) ∈ sh t → ∃ b, (a, j) ∈ (sh (b + 1)).cells \ (sh b).cells := by
      intro t; induction t with
      | zero => exact fun h => (YoungDiagram.notMem_bot _ (h0 ▸ h)).elim
      | succ t ih =>
        exact fun h => if h' : (a, j) ∈ sh t then ih h' else
          ⟨t, Finset.mem_sdiff.2
            ⟨(YoungDiagram.mem_cells _).2 h, fun g => h' ((YoungDiagram.mem_cells _).1 g)⟩⟩
    rcases find (gamma.colLen 0) ((hge _ le_rfl).symm ▸ hl) with ⟨b, hb⟩
    have hba : a = b := hrow b (a, j) hb
    subst hba
    exact ⟨(YoungDiagram.mem_cells _).1 (Finset.mem_sdiff.1 hb).1,
      fun g => (Finset.mem_sdiff.1 hb).2 ((YoungDiagram.mem_cells _).2 g)⟩
  have hsc := (mc2_strip_props (hlay a).2).2.2.2
  rw [Nat.mul_one, (hlay a).1] at hsc
  have hcd := Finset.card_sdiff_add_card_eq_card
    (YoungDiagram.cells_subset_iff.2 (mc2_strip_props (hlay a).2).1)
  rw [hsd, ← lam.rowLen_eq_card] at hcd; rw [← hcd, add_comm] at hsc
  exact Nat.add_left_cancel hsc.symm

private lemma mc2_one_self_yam (mode : ReadingMode) (lam : YoungDiagram)
    (T : RibbonTableau 1 lam lam) : IsModeYamanouchi mode T := by
  classical
  rcases exists_unique_reading_list mode le_rfl T with ⟨items, ⟨hpw, hmem⟩, _⟩
  rcases mc2_tab_unpack T le_rfl with ⟨sh, h0, _, _, hsub, _, hlay⟩
  have hcol : ∀ s, (sh s).colLen 0 ≤ s := fun s => by
    induction s with
    | zero => exact colLen_zero_le_iff.2 fun i _ => h0.symm ▸ mc2_bot_rowLen i
    | succ s ih =>
      refine colLen_zero_le_iff.2 fun i hi => ?_
      by_contra hne
      have hm : (i, 0) ∈ sh (s + 1) := (sh (s + 1)).mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
      have hnm : (i, 0) ∉ sh s := fun h => by
        have := (sh s).mem_iff_lt_rowLen.1 h
        rw [colLen_zero_le_iff.1 ih i (by omega)] at this; omega
      have hsd : (i, 0) ∈ (sh (s + 1)).cells \ (sh s).cells :=
        Finset.mem_sdiff.2
          ⟨(YoungDiagram.mem_cells _).2 hm, fun h => hnm ((YoungDiagram.mem_cells _).1 h)⟩
      rcases (horiz_ribbon_strip_unique_and_top_boundary le_rfl (sh s) (sh (s + 1))).2
        (T.1 s) (hlay s).2 {(i, 0)} ((mc2_one_strip_mem (hlay s).2 _).2 ⟨(i, 0), hsd, rfl⟩)
        (i, 0) (mc2_singleton_ht (i, 0)).1 with hi0 | hup
      · omega
      · have := (sh s).mem_iff_lt_rowLen.1 hup
        rw [colLen_zero_le_iff.1 ih (i - 1) (by omega)] at this; omega
  have hrl : ∀ s i, (sh s).rowLen i = if i < s then lam.rowLen i else 0 := fun s i => by
    have hcard : ∀ t, (sh t).cells.card = ∑ k ∈ Finset.range t, lam.rowLen k := fun t => by
      induction t with
      | zero =>
        simp only [h0, YoungDiagram.cells_bot, Finset.card_empty, Finset.range_zero,
          Finset.sum_empty]
      | succ t ih =>
        have h := (mc2_strip_props (hlay t).2).2.2.2
        rw [Nat.mul_one, (hlay t).1, ih, ← Finset.sum_range_succ] at h; exact h
    split_ifs with his
    · by_contra hne
      have hlt := lt_of_le_of_ne (le_iff_rowLen_le.1 (hsub s) i) hne
      have h1 := (cells_card_eq_sum_rowLen (sh s) (hcol s)).symm.trans (hcard s)
      exact ne_of_lt (Finset.sum_lt_sum (fun k _ => le_iff_rowLen_le.1 (hsub s) k)
        ⟨i, Finset.mem_range.2 his, hlt⟩) h1
    · exact colLen_zero_le_iff.1 (hcol s) i (not_lt.1 his)
  have hit : ∀ a R, (a, R) ∈ items ↔ ∃ j < lam.rowLen a, R = {(a, j)} := fun a R => by
    rw [hmem, mc2_one_strip_mem (hlay a).2]
    refine ⟨fun ⟨⟨i, j⟩, hp, hR⟩ => ?_, fun ⟨j, hj, hR⟩ => ⟨(a, j), Finset.mem_sdiff.2 ?_, hR⟩⟩
    · have ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
      have l1 := (sh (a + 1)).mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 h1)
      have l2 : (sh a).rowLen i ≤ j := not_lt.1 fun h =>
        h2 ((YoungDiagram.mem_cells _).2 ((sh a).mem_iff_lt_rowLen.2 h))
      rw [hrl (a + 1) i] at l1; rw [hrl a i] at l2
      by_cases hia : i < a
      · rw [if_pos (lt_trans hia (Nat.lt_succ_self a))] at l1; rw [if_pos hia] at l2; omega
      · by_cases hi1 : i < a + 1
        · rw [if_pos hi1] at l1; cases (show i = a by omega); exact ⟨j, l1, hR⟩
        · rw [if_neg hi1] at l1; omega
    · refine ⟨(YoungDiagram.mem_cells _).2 ((sh (a + 1)).mem_iff_lt_rowLen.2 ?_), fun h => ?_⟩
      · rwa [hrl (a + 1) a, if_pos (Nat.lt_succ_self a)]
      · have := (sh a).mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 h)
        rw [hrl a a, if_neg (lt_irrefl a)] at this; omega
  refine ⟨items, hpw, hmem, fun _ hsuf a => ?_⟩
  rcases hsuf with ⟨pre0, hpre0⟩
  rcases List.map_eq_append_iff.1 hpre0.symm with ⟨pre, suf, hpre_s, _, rfl⟩
  have hpre : pre ++ suf = items := hpre_s.symm
  have hnd : suf.Nodup := by
    have h : items.Nodup := hpw.imp fun h1 => by rintro rfl; exact readingPrecedes_irrefl mode _ h1
    rw [← hpre] at h; exact h.of_append_right
  have hcnt : ∀ b, (suf.map Prod.fst).count b = ((Finset.range (lam.rowLen b)).filter
      fun j => (b, ({(b, j)} : Finset (ℕ × ℕ))) ∈ suf).card := fun b => by
    have hcf : ∀ {l : List (ℕ × Finset (ℕ × ℕ))}, l.Nodup →
        (l.map Prod.fst).count b = (l.toFinset.filter fun x => x.1 = b).card := by
      intro l hl; induction l with
      | nil => simp only [List.map_nil, List.count_nil, List.toFinset_nil, Finset.filter_empty,
          Finset.card_empty]
      | cons x xs ih =>
        have ⟨hx, hxs⟩ := List.nodup_cons.1 hl
        rw [List.map_cons, List.count_cons, ih hxs, List.toFinset_cons, Finset.filter_insert]
        by_cases he : x.1 = b
        · rw [if_pos (beq_iff_eq.2 he), if_pos he, Finset.card_insert_of_notMem fun g =>
            hx (List.mem_toFinset.1 (Finset.mem_filter.1 g).1)]
        · rw [if_neg (mt beq_iff_eq.1 he), if_neg he, add_zero]
    rw [hcf hnd]
    refine Finset.card_bij (fun x _ => (x.2.image Prod.snd).sup id) (fun ⟨x, R⟩ hx => ?_)
      (fun ⟨x₁, R₁⟩ h1 ⟨x₂, R₂⟩ h2 he => ?_) fun j hj => ?_
    · rcases Finset.mem_filter.1 hx with ⟨hxs, hxe⟩; dsimp only at hxe; subst hxe
      rcases (hit x R).1 (hpre ▸ List.mem_append_right pre (List.mem_toFinset.1 hxs))
        with ⟨j, hj, rfl⟩
      simpa only [Finset.image_singleton, Finset.sup_singleton, id_eq, Finset.mem_filter,
        Finset.mem_range] using ⟨hj, List.mem_toFinset.1 hxs⟩
    · rcases Finset.mem_filter.1 h1 with ⟨h1s, h1e⟩
      rcases Finset.mem_filter.1 h2 with ⟨h2s, h2e⟩
      dsimp only at h1e h2e; rw [h1e] at h1s ⊢; rw [h2e] at h2s ⊢
      rcases (hit b R₁).1 (hpre ▸ List.mem_append_right pre (List.mem_toFinset.1 h1s))
        with ⟨j₁, _, rfl⟩
      rcases (hit b R₂).1 (hpre ▸ List.mem_append_right pre (List.mem_toFinset.1 h2s))
        with ⟨j₂, _, rfl⟩
      simp only [Finset.image_singleton, Finset.sup_singleton, id_eq] at he; rw [he]
    · have ⟨_, hjs⟩ := Finset.mem_filter.1 hj
      exact ⟨(b, {(b, j)}), Finset.mem_filter.2 ⟨List.mem_toFinset.2 hjs, rfl⟩,
        by simp only [Finset.image_singleton, Finset.sup_singleton, id_eq]⟩
  rw [hcnt (a + 1), hcnt a]
  refine Finset.card_le_card fun j hj => ?_
  have ⟨hjr, hjs⟩ := Finset.mem_filter.1 hj
  have hj0 := lt_of_lt_of_le (Finset.mem_range.1 hjr) (lam.rowLen_anti a (a + 1) (Nat.le_succ a))
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0, ?_⟩
  rcases List.mem_append.1 (hpre ▸ (hit a _).2 ⟨j, hj0, rfl⟩) with hp | hs'
  · exfalso
    have h12 := (List.pairwise_append.1 (hpre ▸ hpw)).2.2 _ hp _ hjs
    have ⟨g1, t1⟩ := mc2_singleton_ht (a + 1, j)
    have ⟨g0, t0⟩ := mc2_singleton_ht (a, j)
    have h21 : ReadingPrecedes mode {(a + 1, j)} {(a, j)} := by
      cases mode
      · exact ⟨_, _, t1, t0, Or.inr ⟨rfl, Nat.lt_succ_self a⟩⟩
      · exact ⟨_, _, g1, g0, Or.inr ⟨rfl, Nat.lt_succ_self a⟩⟩
      · exact ⟨_, _, g1, g0, Or.inl (Nat.lt_succ_self a)⟩
      · exact ⟨_, _, t1, t0, Or.inl (Nat.lt_succ_self a)⟩
      · exact ⟨_, _, g1, g0, Or.inl (by omega)⟩
    exact readingPrecedes_irrefl mode _ (readingPrecedes_trans mode h12 h21)
  · exact hs'

/-- For ribbon length `n = 1` (classical semistandard Young tableaux), the `mode`-Yamanouchi
Littlewood--Richardson rule holds for all shapes, contents, and reading modes. -/
theorem yamanouchi_length_one_eq (mode : ReadingMode) :
    UniversalYamanouchiRule mode 1 := by
  classical
  intro lam quot _ hq c hc gamma
  have ⟨hcore1, hql⟩ := mc2_one_core_quot lam hq
  have hcs : IsSchurProductExpansion quot (fun g => if g = lam then 1 else 0) := fun N => by
    rw [Fintype.prod_unique, show (default : Fin 1) = 0 from rfl, hql,
      finsum_eq_single _ lam fun g hg =>
      by simp only [if_neg hg, Nat.cast_zero, zero_mul]]
    simp only [↓reduceIte, Nat.cast_one, one_mul]
  rw [schur_expansion_unique hc hcs]; dsimp only
  split_ifs with hgl
  · rw [hgl]
    have hks := mc2_kostka_sum le_rfl hcore1 hq hcs lam
    rw [finsum_eq_single _ lam fun g hg =>
      by change ((if g = lam then 1 else 0 : ℕ) : ℤ) * _ = 0
         rw [if_neg hg, Nat.cast_zero, zero_mul]] at hks
    simp only [↓reduceIte, Nat.cast_one, one_mul, coeff_schurPoly_self le_rfl] at hks
    rcases Nat.card_eq_one_iff_exists.1 (Int.ofNat.inj hks) with ⟨T₀, hT₀⟩
    exact Nat.card_eq_one_iff_exists.2
      ⟨⟨T₀, mc2_one_self_yam mode lam T₀⟩, fun x => Subtype.ext (hT₀ x.1)⟩
  · exact @Nat.card_of_isEmpty _ ⟨fun ⟨T, hy⟩ => hgl (mc2_one_yam_eq mode T hy)⟩

private lemma mc2_singleRow_all_yam (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    {lam : YoungDiagram} {k : ℕ} (T : RibbonTableau n lam (rectDiagram 1 k)) :
    IsModeYamanouchi mode T := by
  have hc1 : (rectDiagram 1 k).colLen 0 ≤ 1 := by rw [colLen_rectDiagram]; split_ifs <;> omega
  rcases mc2_tab_unpack T hc1 with ⟨_, _, _, _, _, hnil, _⟩
  rcases exists_unique_reading_list mode hn T with ⟨items, ⟨hpw, hmem⟩, _⟩
  refine ⟨items, hpw, hmem, fun _ hs a => ?_⟩
  rcases hs with ⟨pre0, hpre0⟩
  rcases List.map_eq_append_iff.1 hpre0.symm with ⟨pre, suf, hpre_s, _, rfl⟩
  have hs' : suf <:+ items := ⟨pre, hpre_s.symm⟩
  refine (List.count_eq_zero.2 fun hin => ?_).trans_le (Nat.zero_le _)
  rcases List.mem_map.1 hin with ⟨⟨_, R⟩, hbR, rfl⟩
  exact List.not_mem_nil (hnil (a + 1) (Nat.le_add_left 1 a) ▸ (hmem _ R).1 (hs'.subset hbR))

private def mc2_singleRow_tab_of_strip {n k : ℕ} {lam : YoungDiagram}
    {ts : List (Finset (ℕ × ℕ))} (hs : IsHorizRibbonStrip n ⊥ lam ts) (hl : ts.length = k) :
    RibbonTableau n lam (rectDiagram 1 k) :=
  ⟨fun a => if a = 0 then ts else [], fun s => if s = 0 then ⊥ else lam, rfl,
    fun a => by
      cases a with
      | zero =>
        refine ⟨by simp only [↓reduceIte, hl, rowLen_rectDiagram, Nat.zero_lt_one], hs⟩
      | succ a =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, List.length_nil, rowLen_rectDiagram,
          show ¬ a + 1 < 1 by omega, mc2_strip_empty lam, and_self],
    1, fun a ha => by rw [rowLen_rectDiagram, if_neg (by omega)], rfl⟩

private lemma mc2_singleRow_tab_strip {n k : ℕ} {lam : YoungDiagram}
    (T : RibbonTableau n lam (rectDiagram 1 k)) :
    (T.1 0).length = k ∧ IsHorizRibbonStrip n ⊥ lam (T.1 0) ∧ ∀ a, 1 ≤ a → T.1 a = [] := by
  have hc1 : (rectDiagram 1 k).colLen 0 ≤ 1 := by rw [colLen_rectDiagram]; split_ifs <;> omega
  rcases mc2_tab_unpack T hc1 with ⟨_, h0, hge, _, _, hnil, hlay⟩
  exact ⟨by simpa only [rowLen_rectDiagram, Nat.zero_lt_one, ↓reduceIte] using (hlay 0).1,
    by have h := (hlay 0).2; rwa [h0, hge 1 le_rfl] at h, hnil⟩

/-- For every reading mode, `n ≥ 1`, empty-`n`-core shape `lam` with `n`-quotient `quot`, and `k`,
the single-row Yamanouchi count `yamanouchiCard mode n lam (rectDiagram 1 k)` equals `1` if each
`quot r` has at most one row and `∑ r, |quot r| = k` (else `0`), matching `c (rectDiagram 1 k)`. -/
theorem yamanouchi_single_row_eq (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot) (k : ℕ) :
    yamanouchiCard mode n lam (rectDiagram 1 k) =
      (if (∀ r : Fin n, (quot r).colLen 0 ≤ 1) ∧ ∑ r : Fin n, (quot r).cells.card = k
        then 1 else 0) ∧
    ∀ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c →
      yamanouchiCard mode n lam (rectDiagram 1 k) = c (rectDiagram 1 k) := by
  classical
  have hyc : yamanouchiCard mode n lam (rectDiagram 1 k) =
      Nat.card (RibbonTableau n lam (rectDiagram 1 k)) :=
    Nat.card_congr ⟨Subtype.val, fun T => ⟨T, mc2_singleRow_all_yam mode hn T⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hsw :=
    stanton_white_horiz_strip_iff hn ⊥ lam (fun _ => ⊥) quot hcore (mc2_bot_quot hn) hq k
  simp only [YoungDiagram.cells_bot, Finset.card_empty, Nat.sub_zero, mc2_ohs_bot] at hsw
  refine ⟨hyc.trans ?_, fun c hc => hyc.trans ?_⟩
  · split_ifs with hcond
    · rcases hsw.2 ⟨mc2_core_bot n, hcond.1, hcond.2⟩ with ⟨ts, hst, htl⟩
      refine Nat.card_eq_one_iff_exists.2 ⟨mc2_singleRow_tab_of_strip hst htl, fun T => ?_⟩
      have ⟨_, h0, hnil⟩ := mc2_singleRow_tab_strip T
      refine Subtype.ext (funext fun a => ?_)
      cases a with
      | zero => exact (horiz_ribbon_strip_unique_and_top_boundary hn ⊥ lam).1 _ _ h0 hst
      | succ a => exact hnil (a + 1) (Nat.le_add_left 1 a)
    · exact @Nat.card_of_isEmpty _ ⟨fun T =>
        have ⟨hl, h0, _⟩ := mc2_singleRow_tab_strip T
        hcond (hsw.1 ⟨T.1 0, h0, hl⟩).2⟩
  · have hc1 : (rectDiagram 1 k).colLen 0 ≤ 1 := by rw [colLen_rectDiagram]; split_ifs <;> omega
    have hks := mc2_kostka_sum hn hcore hq hc (rectDiagram 1 k)
    have hko : ∀ nu : YoungDiagram, MvPolynomial.coeff (diagramWeight (rectDiagram 1 k))
        (schurPoly ((rectDiagram 1 k).colLen 0) nu) =
        if nu = rectDiagram 1 k then 1 else 0 := fun nu => by
      split_ifs with hnu
      · exact hnu ▸ coeff_schurPoly_self le_rfl
      · rw [coeff_schurPoly]
        suffices he : IsEmpty { T : BoundedSSYT ((rectDiagram 1 k).colLen 0) nu //
            ssytWeight T.1 = diagramWeight (rectDiagram 1 k) } by
          rw [@Nat.card_of_isEmpty _ he, Nat.cast_zero]
        refine ⟨fun ⟨T, hw⟩ => hnu (ext_rowLen fun i => ?_)⟩
        have hz : ∀ p ∈ nu, T.1 p.1 p.2 = 0 := fun p hp => by have := T.2 p.1 p.2 hp; omega
        have hcn : nu.colLen 0 ≤ 1 := colLen_zero_le_iff.2 fun a ha => by
          by_contra hne
          have hm := nu.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
          have h1 := ssyt_entry_ge_row T.1 hm; have h2 := hz (a, 0) hm; dsimp only at h1 h2; omega
        rw [rowLen_rectDiagram]; split_ifs with hi
        · cases Nat.lt_one_iff.1 hi
          have h0 := congrArg (· 0) hw
          rw [ssytWeight_apply, diagramWeight_apply, rowLen_rectDiagram, if_pos Nat.zero_lt_one,
            Finset.filter_true_of_mem fun p hp => hz p ((YoungDiagram.mem_cells _).1 hp),
            cells_card_eq_sum_rowLen nu hcn, Finset.sum_range_one] at h0
          exact h0
        · exact colLen_zero_le_iff.1 hcn i (by omega)
    simp_rw [hko] at hks
    rw [finsum_eq_single _ (rectDiagram 1 k) fun _ h => by simp only [if_neg h, mul_zero]] at hks
    simp only [↓reduceIte, mul_one] at hks
    exact Int.ofNat.inj hks

open scoped Classical in
private lemma mc2_kostka_submax {k : ℕ} (hk : 2 ≤ k) (nu : YoungDiagram) :
    MvPolynomial.coeff (diagramWeight (twoRowDiagram (k - 1) 1)) (schurPoly 2 nu) =
      if nu = twoRowDiagram (k - 1) 1 ∨ nu = rectDiagram 1 k then 1 else 0 := by
  let gam := twoRowDiagram (k - 1) 1
  have h1 : 1 ≤ k - 1 := by omega
  by_cases hg : nu = gam
  · subst hg; rw [if_pos (Or.inl rfl)]
    exact coeff_schurPoly_self (colLen_zero_le_iff.2 fun i hi => by
      rw [rowLen_twoRowDiagram h1, if_neg (by omega), if_neg (by omega)])
  · by_cases hr : nu = rectDiagram 1 k
    · subst hr; rw [if_pos (Or.inr rfl), coeff_schurPoly]
      let ent : ℕ → ℕ → ℕ := fun i j => if i = 0 ∧ j = k - 1 then 1 else 0
      let T₀ : SemistandardYoungTableau (rectDiagram 1 k) :=
        ⟨ent, fun hj hc => by
            have := mem_rectDiagram.1 hc; dsimp only [ent]; split_ifs <;> omega,
          fun hi hc => by have := mem_rectDiagram.1 hc; omega,
          fun hnc => by
            rw [mem_rectDiagram] at hnc; dsimp only [ent]; split_ifs <;> [omega; rfl]⟩
      have hb₀ : ∀ i j, (i, j) ∈ rectDiagram 1 k → T₀ i j < 2 := fun i j _ => by
        change ent i j < 2; dsimp only [ent]; split_ifs <;> omega
      have hf1 : (rectDiagram 1 k).cells.filter (fun p => ent p.1 p.2 = 1) = {(0, k - 1)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_rectDiagram,
          Finset.mem_singleton, Prod.mk.injEq, ent]
        by_cases h : i = 0 ∧ j = k - 1
        · rw [if_pos h]; omega
        · rw [if_neg h]; omega
      have hw₀ : ssytWeight T₀ = diagramWeight gam := by
        ext a; rw [ssytWeight_apply, diagramWeight_apply, rowLen_twoRowDiagram h1]
        change ((rectDiagram 1 k).cells.filter (fun p => ent p.1 p.2 = a)).card = _
        rcases a with _ | _ | a
        · have hsd : (rectDiagram 1 k).cells.filter (fun p => ent p.1 p.2 = 0) =
              (rectDiagram 1 k).cells.erase (0, k - 1) := by
            ext ⟨i, j⟩
            simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Prod.mk.injEq, ent]
            by_cases h : i = 0 ∧ j = k - 1
            · rw [if_pos h]; simp only [h, and_self, not_true_eq_false, false_and, Nat.one_ne_zero,
                and_false]
            · rw [if_neg h]; simp only [h, not_false_eq_true, true_and, and_true]
          have hm : (0, k - 1) ∈ (rectDiagram 1 k).cells :=
            (YoungDiagram.mem_cells _).2 (mem_rectDiagram.2 ⟨Nat.zero_lt_one, by omega⟩)
          rw [if_pos rfl, hsd, Finset.card_erase_of_mem hm, card_rectDiagram, one_mul]
        · rw [if_neg Nat.one_ne_zero, if_pos rfl, hf1, Finset.card_singleton]
        · simp only [if_neg (show a + 2 ≠ 0 by omega), if_neg (show a + 2 ≠ 1 by omega),
            Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨i, j⟩ _; dsimp only [ent]; by_cases h : i = 0 ∧ j = k - 1
          · rw [if_pos h]; omega
          · rw [if_neg h]; omega
      suffices hu : ∀ x : { T : BoundedSSYT 2 (rectDiagram 1 k) //
          ssytWeight T.1 = diagramWeight gam }, x = ⟨⟨T₀, hb₀⟩, hw₀⟩ by
        rw [Nat.card_eq_one_iff_exists.2 ⟨⟨⟨T₀, hb₀⟩, hw₀⟩, hu⟩, Nat.cast_one]
      rintro ⟨⟨T, hTb⟩, hw⟩
      refine Subtype.ext (Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_))
      have c1 := congrArg (· 1) hw
      simp only [ssytWeight_apply, diagramWeight_apply, gam, rowLen_twoRowDiagram h1,
        Nat.one_ne_zero, ↓reduceIte] at c1
      rcases Finset.card_eq_one.1 c1 with ⟨⟨u, v⟩, huv⟩
      have hm1 : (u, v) ∈ (rectDiagram 1 k).cells.filter (fun p => T p.1 p.2 = 1) :=
        huv ▸ Finset.mem_singleton_self _
      have ⟨huc, _⟩ := Finset.mem_filter.1 hm1
      have ⟨hu0, hvk⟩ := mem_rectDiagram.1 ((YoungDiagram.mem_cells _).1 huc)
      have hkm : (0, k - 1) ∈ rectDiagram 1 k := mem_rectDiagram.2 ⟨Nat.zero_lt_one, by omega⟩
      have hk1 : (0, k - 1) ∈ (rectDiagram 1 k).cells.filter (fun p => T p.1 p.2 = 1) := by
        cases Nat.lt_one_iff.1 hu0
        have hv1 : T 0 v = 1 := (Finset.mem_filter.1 hm1).2
        have hrw : T 0 v ≤ T 0 (k - 1) := (eq_or_lt_of_le (show v ≤ k - 1 by omega)).elim
          (fun e => e ▸ le_rfl) fun h => T.row_weak h hkm
        have := hTb 0 (k - 1) hkm
        exact Finset.mem_filter.2 ⟨(YoungDiagram.mem_cells _).2 hkm, by dsimp only; omega⟩
      have h0k : (0, k - 1) = (u, v) := Finset.mem_singleton.1 (by rwa [huv] at hk1)
      rw [← h0k] at huv
      by_cases hij : (i, j) ∈ rectDiagram 1 k
      · change T i j = ent i j; dsimp only [ent]
        split_ifs with hp
        · rw [hp.1, hp.2]; exact (Finset.mem_filter.1 hk1).2
        · have : T i j < 2 := hTb i j hij
          by_contra hne
          have hmf : (i, j) ∈ (rectDiagram 1 k).cells.filter (fun p => T p.1 p.2 = 1) :=
            Finset.mem_filter.2 ⟨(YoungDiagram.mem_cells _).2 hij, by dsimp only; omega⟩
          rw [huv, Finset.mem_singleton, Prod.mk.injEq] at hmf; exact hp hmf
      · rw [T.zeros hij, T₀.zeros hij]
    · rw [if_neg fun h => h.elim hg hr, coeff_schurPoly]
      suffices he : IsEmpty { T : BoundedSSYT 2 nu // ssytWeight T.1 = diagramWeight gam } by
        rw [@Nat.card_of_isEmpty _ he, Nat.cast_zero]
      refine ⟨fun ⟨T, hw⟩ => ?_⟩
      have hcn : nu.colLen 0 ≤ 2 := colLen_zero_le_iff.2 fun i hi => by
        by_contra hne
        have hm := nu.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
        have := ssyt_entry_ge_row T.1 hm; have := T.2 i 0 hm; omega
      have hpart : nu.cells.card = (nu.cells.filter (fun p => T.1 p.1 p.2 = 0)).card +
          (nu.cells.filter (fun p => T.1 p.1 p.2 = 1)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ a b => by omega)]
        congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by
          have hb : T.1 p.1 p.2 < 2 := T.2 p.1 p.2 ((YoungDiagram.mem_cells _).1 h)
          exact (show T.1 p.1 p.2 = 0 ∨ T.1 p.1 p.2 = 1 by omega).elim
            (fun e => Or.inl ⟨h, e⟩) fun e => Or.inr ⟨h, e⟩,
          fun h => h.elim And.left And.left⟩
      have c0 := congrArg (· 0) hw; have c1 := congrArg (· 1) hw
      simp only [ssytWeight_apply, diagramWeight_apply, gam, rowLen_twoRowDiagram h1,
        Nat.one_ne_zero, ↓reduceIte] at c0 c1
      have hsum := cells_card_eq_sum_rowLen nu hcn
      rw [Finset.sum_range_succ, Finset.sum_range_one, hpart, c0, c1] at hsum
      have hdom := dominance_of_ssytWeight T.1 hw 1
      simp only [Finset.sum_range_one, gam, rowLen_twoRowDiagram h1, ↓reduceIte] at hdom
      have hz := colLen_zero_le_iff.1 hcn
      rcases (show nu.rowLen 0 = k - 1 ∧ nu.rowLen 1 = 1 ∨ nu.rowLen 0 = k ∧ nu.rowLen 1 = 0
          by omega) with ⟨r0, r1⟩ | ⟨r0, r1⟩
      · exact hg (ext_rowLen fun i => by
          rw [rowLen_twoRowDiagram h1]
          rcases i with _ | _ | i <;> [exact r0; exact r1; exact hz _ (by omega)])
      · exact hr (ext_rowLen fun i => by
          rw [rowLen_rectDiagram]
          rcases i with _ | _ | i
          · rw [if_pos Nat.zero_lt_one, r0]
          · rw [if_neg (by omega), r1]
          · rw [if_neg (by omega), hz (i + 2) (by omega)])

private lemma mc2_submax_nonyam_iff (mode : ReadingMode) {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {lam : YoungDiagram} (T : RibbonTableau n lam (twoRowDiagram (k - 1) 1)) :
    ¬ IsModeYamanouchi mode T ↔ IsHorizRibbonStrip n ⊥ lam (T.1 0 ++ T.1 1) := by
  have h1 : 1 ≤ k - 1 := by omega
  have hc2 : (twoRowDiagram (k - 1) 1).colLen 0 ≤ 2 :=
    colLen_zero_le_iff.2 fun i hi => by
      rw [rowLen_twoRowDiagram h1, if_neg (by omega), if_neg (by omega)]
  rcases mc2_tab_unpack T hc2 with ⟨sh, h0, hge, _, _, hnil, hlay⟩
  have hl0 : (T.1 0).length = k - 1 := by
    simpa only [rowLen_twoRowDiagram h1, ↓reduceIte] using (hlay 0).1
  have hl1 : (T.1 1).length = 1 := by
    simpa only [rowLen_twoRowDiagram h1, Nat.one_ne_zero, ↓reduceIte] using (hlay 1).1
  have hst0 : IsHorizRibbonStrip n ⊥ (sh 1) (T.1 0) := by have h := (hlay 0).2; rwa [h0] at h
  have hst1 : IsHorizRibbonStrip n (sh 1) lam (T.1 1) := by
    have h := (hlay 1).2; rwa [hge 2 le_rfl] at h
  rcases (horizRibbonStrip_iff_inc_betas hn (Nat.le_succ (lam.colLen 0)) (T.1 1)).1 hst1 with
    ⟨u₁, bs₁, hbl1, _, hu10, hu1k, huc1, hsp1⟩
  rcases (horizRibbonStrip_iff_inc_betas hn (hu10 ▸ huc1 0 (Nat.zero_le _)) (T.1 0)).1 hst0 with
    ⟨u₀, bs₀, hbl0, hpw0, _, hu0k, huc0, hsp0⟩
  let Rl := (T.1 0)[k - 2]'(by omega)
  let R1 := (T.1 1)[0]'(by omega)
  have hT1 : T.1 1 = [R1] := List.ext_getElem (by simp only [hl1, List.length_singleton])
    fun i _ _ => by cases Nat.lt_one_iff.1 (by omega : i < 1); rfl
  have s0 := hsp0 (k - 2) (by omega)
  have s1 := hsp1 0 (by omega)
  have hmid : u₀ (k - 2 + 1) = u₁ 0 := by
    rw [show k - 2 + 1 = bs₀.length by omega, hu0k, hu10]
  have eRl : Rl = (u₁ 0).cells \ (u₀ (k - 2)).cells := hmid ▸ s0.1
  have eR1 : R1 = (u₁ 1).cells \ (u₁ 0).cells := s1.1
  have s02 := s0.2; rw [hmid] at s02
  have hstrip : IsHorizRibbonStrip n ⊥ lam (T.1 0 ++ T.1 1) ↔
      bs₀[k - 2]'(by omega) < bs₁[0]'(by omega) := by
    rcases skewRibbon_head_tail_of_betaDrop hn (huc1 0 (Nat.zero_le _)) (huc0 (k - 2) (by omega))
      s02.1 s02.2.1 s02.2.2.1 s02.2.2.2 with ⟨_, _, _, _, _, _, _, gh0, _⟩
    rcases skewRibbon_head_tail_of_betaDrop hn (huc1 1 (by omega)) (huc1 0 (Nat.zero_le _))
      s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2 with ⟨_, _, _, _, _, _, _, gh1, _⟩
    rw [← beta_step_iff_head_order hn (huc0 (k - 2) (by omega)) (huc1 0 (Nat.zero_le _))
      (huc1 1 (by omega)) s02.1 s02.2.1 s02.2.2.1 s02.2.2.2
      s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2 gh0 gh1]
    refine ⟨fun ⟨_, _, _, _, hord⟩ => ?_, fun hho => ?_⟩
    · have hl : (T.1 0 ++ T.1 1).length = k := by simp only [List.length_append, hl0, hl1]; omega
      refine hord ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (show k - 2 < k - 1 by omega) _ _ ?_ ?_
      · change IsRibbonHead (T.1 0 ++ T.1 1)[k - 2] _
        rwa [List.getElem_append_left (by omega), show (T.1 0)[k - 2] = Rl from rfl, eRl]
      · change IsRibbonHead (T.1 0 ++ T.1 1)[k - 1] _
        rw [List.getElem_append_right (by omega)]
        simpa only [hl0, Nat.sub_self, show (T.1 1)[0] = R1 from rfl, eR1] using gh1
    · rcases hst0 with ⟨v₀, v00, v0k, vr0, vo0⟩
      refine ⟨fun s => if s ≤ k - 1 then v₀ s else lam,
        by simp only [Nat.zero_le, ↓reduceIte, v00],
        by simp only [List.length_append, hl0, hl1, show ¬ k - 1 + 1 ≤ k - 1 by omega, ↓reduceIte],
        fun s => ?_, fun a b hab p₁ p₂ g1 g2 => ?_⟩
      · have hs : s.1 < k := by
          have := s.2; simp only [List.length_append, hl0, hl1] at this; omega
        change (T.1 0 ++ T.1 1)[s.1] = _ ∧ _
        by_cases hlt : s.1 < k - 1
        · dsimp only; rw [List.getElem_append_left (by omega), if_pos (le_of_lt hlt),
            if_pos (Nat.succ_le_of_lt hlt)]
          exact vr0 ⟨s.1, by omega⟩
        · have hse : s.1 = k - 1 := by omega
          dsimp only; rw [List.getElem_append_right (by omega)]
          simp only [hse, le_rfl, ↓reduceIte, show ¬ k - 1 + 1 ≤ k - 1 by omega, hl0, Nat.sub_self,
            show v₀ (k - 1) = sh 1 by rw [← hl0, v0k], show (T.1 1)[0] = R1 from rfl, eR1,
            ← hu10, show lam = u₁ 1 by rw [← hu1k, show bs₁.length = 1 by omega]]
          exact ⟨trivial, (isSkewRibbon_iff_betaDrop hn (huc1 1 (by omega))).2
            ⟨huc1 0 (Nat.zero_le _), _, s1.2.1, s1.2.2.1, s1.2.2.2.1, s1.2.2.2.2⟩⟩
      · have hb : b.1 < k := by
          have := b.2; simp only [List.length_append, hl0, hl1] at this; omega
        change IsRibbonHead (T.1 0 ++ T.1 1)[a.1] p₁ at g1
        change IsRibbonHead (T.1 0 ++ T.1 1)[b.1] p₂ at g2
        rw [List.getElem_append_left (by omega)] at g1
        by_cases hbl : b.1 < k - 1
        · rw [List.getElem_append_left (by omega)] at g2
          exact vo0 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab p₁ p₂ g1 g2
        · have hbe : b.1 = k - 1 := by omega
          rw [List.getElem_append_right (by omega)] at g2
          simp only [hbe, hl0, Nat.sub_self, show (T.1 1)[0] = R1 from rfl, eR1] at g2
          cases ribbonHead_unique g2 gh1
          rcases eq_or_lt_of_le (show a.1 ≤ k - 2 by omega) with hae | halt
          · simp only [hae, show (T.1 0)[k - 2] = Rl from rfl, eRl] at g1
            cases ribbonHead_unique g1 gh0; exact hho
          · have hm := vo0 ⟨a.1, by omega⟩ ⟨k - 2, by omega⟩ halt p₁ _ g1 (eRl ▸ gh0)
            exact ⟨le_trans hho.1 hm.1, lt_trans hm.2 hho.2⟩
  have hpr : ReadingPrecedes mode Rl R1 ↔ bs₀[k - 2]'(by omega) < bs₁[0]'(by omega) := by
    rw [eRl, eR1]
    exact mc2_beta_step_precedes mode hn (huc0 (k - 2) (by omega)) (huc1 0 (Nat.zero_le _))
      (huc1 1 (by omega)) s02.1 s02.2.1 s02.2.2.1 s02.2.2.2 s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2
  rw [hstrip, ← hpr]; refine not_iff_comm.2 (Iff.symm ?_)
  rcases exists_unique_reading_list mode hn T with ⟨items, ⟨hpw, hmem⟩, huniq⟩
  refine ⟨fun ⟨it', hpw', hm', hy'⟩ hlt => ?_, fun hnpr => ⟨items, hpw, hmem, fun _ hs a => ?_⟩⟩
  · have h0pw : (T.1 0).Pairwise (ReadingPrecedes mode) :=
      mc2_pairwise_of_succ (r := ReadingPrecedes mode) (readingPrecedes_trans mode) fun t ht => by
        have p0 := hsp0 t (by omega); have p1 := hsp0 (t + 1) (by omega)
        rw [p0.1]; rw [p1.1]
        exact (mc2_beta_step_precedes mode hn (huc0 t (by omega)) (huc0 (t + 1) (by omega))
          (huc0 (t + 2) (by omega)) p0.2.1 p0.2.2.1 p0.2.2.2.1 p0.2.2.2.2 p1.2.1 p1.2.2.1
          p1.2.2.2.1 p1.2.2.2.2).2 (List.pairwise_iff_getElem.1 hpw0 t (t + 1) _ _ (by omega))
    have heq : it' = (T.1 0).map (0, ·) ++ [(1, R1)] := by
      refine (huniq it' ⟨hpw', hm'⟩).trans (huniq _ ⟨List.pairwise_append.2
        ⟨List.pairwise_map.2 h0pw, List.pairwise_singleton _ _, ?_⟩, fun a R => ?_⟩).symm
      · intro x hx y hy; rw [List.mem_singleton.1 hy]
        rcases List.mem_map.1 hx with ⟨R, hR, rfl⟩
        rcases List.mem_iff_getElem.1 hR with ⟨i, hi, rfl⟩
        exact (eq_or_lt_of_le (show i ≤ k - 2 by omega)).elim (fun e => by subst e; exact hlt)
          fun h => readingPrecedes_trans mode
            (List.pairwise_iff_getElem.1 h0pw i (k - 2) hi (by omega) h) hlt
      · simp only [List.mem_append, List.mem_map, List.mem_singleton, Prod.mk.injEq]
        rcases a with _ | _ | a
        · simp only [true_and, exists_eq_right, Nat.zero_ne_one, false_and, or_false]
        · rw [hT1, List.mem_singleton]
          exact ⟨fun h => h.elim (fun ⟨_, g⟩ => by omega) And.right, fun h => Or.inr ⟨rfl, h⟩⟩
        · rw [hnil (a + 2) (by omega)]
          exact ⟨fun h => h.elim (fun ⟨_, g⟩ => by omega) fun g => by omega,
            fun h => (List.not_mem_nil h).elim⟩
    have hbad := hy' [1] ⟨(T.1 0).map fun _ => 0, by
      simp only [heq, List.map_append, List.map_map, Function.comp_def, List.map_singleton]⟩ 0
    simp only [List.count_singleton', Nat.one_ne_zero, ↓reduceIte] at hbad; omega
  · classical
    rcases hs with ⟨pre0, hpre0⟩
    rcases List.map_eq_append_iff.1 hpre0.symm with ⟨pre, suf, hps, _, rfl⟩
    have hpre : pre ++ suf = items := hps.symm
    cases a with
    | zero =>
      have hnd : items.Nodup :=
        hpw.imp fun h => by rintro rfl; exact readingPrecedes_irrefl mode _ h
      have hc1 : (items.map Prod.fst).count 1 ≤ 1 := by
        have hu : ∀ x ∈ items, x.1 = 1 → x = (1, R1) := fun ⟨b, R⟩ hx hb => by
          dsimp only at hb; subst hb
          exact Prod.ext rfl (List.mem_singleton.1 (hT1 ▸ (hmem 1 R).1 hx))
        have aux : ∀ {l : List (ℕ × Finset (ℕ × ℕ))}, l.Nodup →
            (∀ x ∈ l, x.1 = 1 → x = (1, R1)) → (l.map Prod.fst).count 1 ≤ 1 := by
          intro l hl hlu; induction l with
          | nil => simp only [List.map_nil, List.count_nil, Nat.zero_le]
          | cons x xs ih =>
            have ⟨hx, hxs⟩ := List.nodup_cons.1 hl
            rw [List.map_cons, List.count_cons]
            by_cases he : x.1 = 1
            · rw [if_pos (beq_iff_eq.2 he), List.count_eq_zero.2 fun g => ?_]
              rcases List.mem_map.1 g with ⟨y, hy, hy1⟩
              exact hx ((hlu x List.mem_cons_self he).trans
                (hlu y (List.mem_cons_of_mem x hy) hy1).symm ▸ hy)
            · rw [if_neg (mt beq_iff_eq.1 he)]
              exact ih hxs fun y hy => hlu y (List.mem_cons_of_mem x hy)
        exact aux hnd hu
      rw [← hpre, List.map_append, List.count_append] at hc1
      by_cases hz : (suf.map Prod.fst).count 1 = 0
      · rw [hz]; exact Nat.zero_le _
      · rcases List.mem_map.1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero hz)) with
          ⟨⟨_, R⟩, hb, rfl⟩
        have hR : R = R1 :=
          List.mem_singleton.1 (hT1 ▸ (hmem 1 R).1 (hpre ▸ List.mem_append_right pre hb))
        subst hR
        rcases List.mem_append.1 (hpre ▸ (hmem 0 Rl).2 (List.getElem_mem _)) with hp | hs'
        · exact (hnpr ((List.pairwise_append.1 (hpre ▸ hpw)).2.2 _ hp _ hb)).elim
        · have : 0 < (suf.map Prod.fst).count 0 :=
            List.count_pos_iff.2 (List.mem_map.2 ⟨(0, Rl), hs', rfl⟩)
          change (suf.map Prod.fst).count 1 ≤ _; omega
    | succ a =>
      refine (List.count_eq_zero.2 fun hin => ?_).trans_le (Nat.zero_le _)
      rcases List.mem_map.1 hin with ⟨⟨_, R⟩, hb, rfl⟩
      exact List.not_mem_nil (hnil (a + 2) (by omega) ▸
        (hmem _ R).1 (hpre ▸ List.mem_append_right pre hb))

private lemma mc2_strip_split {n : ℕ} {mu lam : YoungDiagram} {ts : List (Finset (ℕ × ℕ))}
    (h : IsHorizRibbonStrip n mu lam ts) (m : ℕ) (hm : m ≤ ts.length) :
    ∃ mid, IsHorizRibbonStrip n mu mid (ts.take m) ∧
      IsHorizRibbonStrip n mid lam (ts.drop m) := by
  rcases h with ⟨nu, h0, hk, hrib, hord⟩
  have htl : (ts.take m).length = m := List.length_take_of_le hm
  have hdl : (ts.drop m).length = ts.length - m := List.length_drop
  refine ⟨nu m, ⟨nu, h0, htl.symm ▸ rfl, fun s => ?_, fun a b hab p₁ p₂ g1 g2 => ?_⟩,
    ⟨fun s => nu (m + s), by dsimp only; rw [Nat.add_zero],
      by dsimp only; rw [hdl, Nat.add_sub_of_le hm, hk], fun s => ?_,
      fun a b hab p₁ p₂ g1 g2 => ?_⟩⟩
  · simpa only [List.get_eq_getElem, List.getElem_take] using hrib ⟨s.1, by omega⟩
  · exact hord ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab p₁ p₂
      (by simpa only [List.get_eq_getElem, List.getElem_take] using g1)
      (by simpa only [List.get_eq_getElem, List.getElem_take] using g2)
  · simpa only [List.get_eq_getElem, List.getElem_drop, Nat.add_assoc] using
      hrib ⟨m + s.1, by omega⟩
  · exact hord ⟨m + a.1, by omega⟩ ⟨m + b.1, by omega⟩ (Nat.add_lt_add_left hab m) p₁ p₂
      (by simpa only [List.get_eq_getElem, List.getElem_drop] using g1)
      (by simpa only [List.get_eq_getElem, List.getElem_drop] using g2)

/-- For every reading mode, `n ≥ 1`, `k ≥ 2`, and empty-`n`-core `lam` with `n`-quotient `quot`,
the sub-maximal hook Yamanouchi count `yamanouchiCard mode n lam (twoRowDiagram (k - 1) 1)` equals
the iterated Littlewood--Richardson coefficient `c (twoRowDiagram (k - 1) 1)`. -/
theorem yamanouchi_submax_hook_eq (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : 2 ≤ k) (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot)
    (c : YoungDiagram → ℕ) (hc : IsSchurProductExpansion quot c) :
    yamanouchiCard mode n lam (twoRowDiagram (k - 1) 1) = c (twoRowDiagram (k - 1) 1) := by
  classical
  classical
  let gam := twoRowDiagram (k - 1) 1
  have h1 : 1 ≤ k - 1 := by omega
  have hc2 : gam.colLen 0 = 2 := le_antisymm
    (colLen_zero_le_iff.2 fun i hi => by
      rw [rowLen_twoRowDiagram h1, if_neg (by omega), if_neg (by omega)])
    (gam.mem_iff_lt_colLen.1 (gam.mem_iff_lt_rowLen.2 (by
      simp only [gam, rowLen_twoRowDiagram h1, Nat.one_ne_zero, ↓reduceIte, Nat.zero_lt_one])))
  have hks := mc2_kostka_sum hn hcore hq hc gam
  rw [hc2] at hks; dsimp only [gam] at hks; simp_rw [mc2_kostka_submax hk] at hks
  have hne : gam ≠ rectDiagram 1 k := fun he => by
    have := congrArg (·.rowLen 1) he
    simp only [gam, rowLen_twoRowDiagram h1, rowLen_rectDiagram, Nat.one_ne_zero,
      show ¬ (1 : ℕ) < 1 by omega, ↓reduceIte] at this
  rw [finsum_eq_sum_of_support_subset _ (s := {gam, rectDiagram 1 k}) fun nu h => by
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact Classical.byContradiction fun hn' => h (by dsimp only; rw [if_neg hn', mul_zero]),
    Finset.sum_pair hne] at hks
  rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), mul_one, mul_one] at hks
  have hks' : Nat.card (RibbonTableau n lam gam) = c gam + c (rectDiagram 1 k) :=
    Int.ofNat.inj (by simpa only [Int.ofNat_eq_natCast, Nat.cast_add] using hks)
  have _ : Finite (RibbonTableau n lam gam) := mc2_ribbonTableau_finite hn lam gam
  let ft : Fintype (RibbonTableau n lam gam) := Fintype.ofFinite _
  have hsp : Nat.card (RibbonTableau n lam gam) = yamanouchiCard mode n lam gam +
      Nat.card { T : RibbonTableau n lam gam // ¬ IsModeYamanouchi mode T } := by
    let ftp := @Subtype.fintype _ (IsModeYamanouchi mode) (fun _ => Classical.propDecidable _) ft
    let ftn := @Subtype.fintype _ (fun T => ¬ IsModeYamanouchi mode T)
      (fun _ => Classical.propDecidable _) ft
    have hc0 := @Fintype.card_subtype_compl _ ft (IsModeYamanouchi mode) ftp ftn
    have hle := @Fintype.card_subtype_le _ ft (IsModeYamanouchi mode) ftp
    unfold yamanouchiCard
    rw [@Nat.card_eq_fintype_card _ ft, @Nat.card_eq_fintype_card _ ftp,
      @Nat.card_eq_fintype_card _ ftn, hc0]
    exact (Nat.add_sub_of_le hle).symm
  have hc1k : c (rectDiagram 1 k) = Nat.card (RibbonTableau n lam (rectDiagram 1 k)) := by
    rw [← (yamanouchi_single_row_eq mode hn lam quot hcore hq k).2 c hc]
    exact Nat.card_congr ⟨Subtype.val, fun T => ⟨T, mc2_singleRow_all_yam mode hn T⟩,
      fun _ => rfl, fun _ => rfl⟩
  suffices hb : Nat.card { T : RibbonTableau n lam gam // ¬ IsModeYamanouchi mode T } =
      Nat.card (RibbonTableau n lam (rectDiagram 1 k)) by
    rw [hsp, hb, ← hc1k] at hks'; change yamanouchiCard mode n lam gam = c gam; omega
  refine Nat.card_congr
    { toFun := fun ⟨T, hny⟩ =>
        mc2_singleRow_tab_of_strip ((mc2_submax_nonyam_iff mode hn hk T).1 hny) (by
          rcases T.2 with ⟨_, _, hlay, _⟩
          have l0 := (hlay 0).1; have l1 := (hlay 1).1
          simp only [gam, rowLen_twoRowDiagram h1, Nat.one_ne_zero, ↓reduceIte] at l0 l1
          rw [List.length_append, l0, l1]; omega)
      invFun := fun T' =>
        let T : RibbonTableau n lam gam :=
          ⟨fun a => if a = 0 then (T'.1 0).take (k - 1)
              else if a = 1 then (T'.1 0).drop (k - 1) else [], by
            have ⟨hl, hs, _⟩ := mc2_singleRow_tab_strip T'
            rcases mc2_strip_split hs (k - 1) (by omega) with ⟨mid, hm0, hm1⟩
            refine ⟨fun s => if s = 0 then ⊥ else if s = 1 then mid else lam, rfl, fun a => ?_,
              2, fun a ha => by
                rw [rowLen_twoRowDiagram h1, if_neg (by omega), if_neg (by omega)], rfl⟩
            rcases a with _ | _ | a
            · refine ⟨?_, hm0⟩
              simp only [↓reduceIte, List.length_take, hl, gam, rowLen_twoRowDiagram h1]; omega
            · refine ⟨?_, hm1⟩
              dsimp only [gam]
              rw [if_neg Nat.one_ne_zero, if_pos rfl, List.length_drop, hl,
                rowLen_twoRowDiagram h1, if_neg Nat.one_ne_zero, if_pos rfl]; omega
            · dsimp only [gam]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), rowLen_twoRowDiagram h1, if_neg (by omega),
                if_neg (by omega)]
              exact ⟨rfl, mc2_strip_empty lam⟩⟩
        ⟨T, (mc2_submax_nonyam_iff mode hn hk T).2 (by
          change IsHorizRibbonStrip n ⊥ lam ((T'.1 0).take (k - 1) ++ (T'.1 0).drop (k - 1))
          rw [List.take_append_drop]; exact (mc2_singleRow_tab_strip T').2.1)⟩
      left_inv := fun ⟨T, _⟩ => Subtype.ext (Subtype.ext (funext fun a => by
        rcases mc2_tab_unpack T (le_of_eq hc2) with ⟨_, _, _, _, _, hnil, hlay⟩
        have l0 : (T.1 0).length = k - 1 := by
          simpa only [gam, rowLen_twoRowDiagram h1, ↓reduceIte] using (hlay 0).1
        rcases a with _ | _ | a
        · exact List.take_left' l0
        · exact List.drop_left' l0
        · exact (hnil (a + 2) (by omega)).symm))
      right_inv := fun T' => Subtype.ext (funext fun a => by
        have ⟨_, _, hnil⟩ := mc2_singleRow_tab_strip T'
        cases a with
        | zero => exact List.take_append_drop (k - 1) (T'.1 0)
        | succ a => exact (hnil (a + 1) (Nat.le_add_left 1 a)).symm) }

private def mc2_betaDrop (n : ℕ) (u v : YoungDiagram) (M b : ℕ) : Prop :=
  b ∈ betaSetAt v M ∧ n ≤ b ∧ b - n ∉ betaSetAt v M ∧
    betaSetAt u M = insert (b - n) ((betaSetAt v M).erase b)

private lemma mc2_beta_lt {v : YoungDiagram} {M b : ℕ} (hv : v.rowLen 0 ≤ M)
    (hb : b ∈ betaSetAt v M) : b < 2 * M := by
  rcases Finset.mem_image.1 hb with ⟨i, hi, rfl⟩
  have := Finset.mem_range.1 hi
  have := v.rowLen_anti 0 i (Nat.zero_le i); unfold betaFun; omega

private lemma mc2_betaDrop_transpose {n M b : ℕ} (hn : 1 ≤ n) {u v : YoungDiagram}
    (huA : u.colLen 0 ≤ M) (hvA : v.colLen 0 ≤ M) (hvB : v.rowLen 0 ≤ M)
    (hd : mc2_betaDrop n u v M b) :
    u.rowLen 0 ≤ M ∧ mc2_betaDrop n u.transpose v.transpose M (2 * M - 1 - (b - n)) := by
  rcases hd with ⟨hbv, hnb, hnot, hset⟩
  have hrib := (isSkewRibbon_iff_betaDrop hn hvA).2 ⟨huA, b, hbv, hnb, hnot, hset⟩
  have huB := le_trans (le_iff_rowLen_le.1 hrib.1 0) hvB
  have hbl := mc2_beta_lt hvB hbv
  let bt := 2 * M - 1 - (b - n)
  have h2 : M + M = 2 * M := (Nat.two_mul M).symm
  refine ⟨huB, ?_, by omega, ?_, ?_⟩
  · rw [betaSetAt_transpose v hvA hvB, h2]
    refine Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), fun h => ?_⟩
    rcases Finset.mem_image.1 h with ⟨x, hx, he⟩
    have := mc2_beta_lt hvB hx
    exact hnot ((show x = b - n by omega) ▸ hx)
  · rw [betaSetAt_transpose v hvA hvB, h2]
    exact fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_image.2 ⟨b, hbv, by omega⟩)
  · rw [betaSetAt_transpose u huA huB, betaSetAt_transpose v hvA hvB, h2, hset]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, Finset.mem_insert,
      Finset.mem_erase]
    refine ⟨fun ⟨hxl, hxn⟩ => ?_, ?_⟩
    · by_cases hxe : x = bt - n
      · exact Or.inl hxe
      · refine Or.inr ⟨fun he => hxn ⟨b - n, Or.inl rfl, by omega⟩, hxl, ?_⟩
        rintro ⟨y, hy, rfl⟩
        have := mc2_beta_lt hvB hy
        exact hxn ⟨y, Or.inr ⟨fun e => hxe (by omega), hy⟩, rfl⟩
    · rintro (rfl | ⟨hne, hxl, hxn⟩)
      · refine ⟨by omega, ?_⟩
        rintro ⟨y, rfl | ⟨hyb, hy⟩, he⟩
        · omega
        · have := mc2_beta_lt hvB hy; exact hyb (by omega)
      · refine ⟨hxl, ?_⟩
        rintro ⟨y, rfl | ⟨_, hy⟩, he⟩
        · exact hne (by omega)
        · exact hxn ⟨y, hy, he⟩

private lemma mc2_col_yam_iff (mode : ReadingMode) {n k M : ℕ} (hn : 1 ≤ n) {lam : YoungDiagram}
    (hM : lam.colLen 0 ≤ M) (T : RibbonTableau n lam (rectDiagram k 1)) :
    IsModeYamanouchi mode T ↔ ∃ (sh : ℕ → YoungDiagram) (bs : List ℕ),
      ∃ hbl : bs.length = k, bs.Pairwise (· > ·) ∧ sh 0 = ⊥ ∧ sh k = lam ∧ (∀ s, sh s ≤ lam) ∧
      ∀ (a : ℕ) (ha : a < k), T.1 a = [(sh (a + 1)).cells \ (sh a).cells] ∧
        mc2_betaDrop n (sh a) (sh (a + 1)) M (bs[a]'(hbl ▸ ha)) := by
  have hck : (rectDiagram k 1).colLen 0 ≤ k := by
    rw [colLen_rectDiagram]; simp only [Nat.zero_lt_one, ↓reduceIte, le_rfl]
  rcases mc2_tab_unpack T hck with ⟨sh, h0, hge, _, hsub, hnil, hlay⟩
  have hcol : ∀ s, (sh s).colLen 0 ≤ M := fun s => colLen_zero_le_iff.2 fun i hi =>
    Nat.eq_zero_of_le_zero (colLen_zero_le_iff.1 hM i hi ▸ le_iff_rowLen_le.1 (hsub s) i)
  have hst : ∀ a : Fin k, T.1 a.1 = [(sh (a.1 + 1)).cells \ (sh a.1).cells] ∧
      ∃ b, mc2_betaDrop n (sh a.1) (sh (a.1 + 1)) M b := fun a => by
    have hl1 : (T.1 a.1).length = 1 := by
      simpa only [rowLen_rectDiagram, if_pos a.2] using (hlay a.1).1
    rcases (hlay a.1).2 with ⟨_, n0, nk, hrib, _⟩
    rw [hl1] at nk
    have hr := hrib ⟨0, by omega⟩
    rw [n0, nk] at hr
    exact ⟨List.ext_getElem (by simp only [hl1, List.length_singleton]) fun i _ _ => by
        cases Nat.lt_one_iff.1 (by omega : i < 1); exact hr.1,
      ((isSkewRibbon_iff_betaDrop hn (hcol _)).1 hr.2).2⟩
  refine ⟨fun ⟨items, hpw, hmem, hyam⟩ => ?_, fun ⟨sh', bs', hbl, hpw, _, _, hsub', hsp⟩ => ?_⟩
  · let bs := List.ofFn fun a : Fin k => Classical.choose (hst a).2
    have hsp : ∀ (a : ℕ) (ha : a < k), mc2_betaDrop n (sh a) (sh (a + 1)) M
        (bs[a]'(by simp only [bs, List.length_ofFn]; exact ha)) := fun a ha => by
      simpa only [bs, List.getElem_ofFn] using Classical.choose_spec (hst ⟨a, ha⟩).2
    refine ⟨sh, bs, List.length_ofFn,
      mc2_pairwise_of_succ (r := (· > ·)) (fun h1 h2 => lt_trans h2 h1)
      fun a ha => ?_, h0, hge k le_rfl, hsub, fun a ha => ⟨(hst ⟨a, ha⟩).1, hsp a ha⟩⟩
    have hak : a + 1 < k := by simpa only [bs, List.length_ofFn] using ha
    have h1in : (a + 1, (sh (a + 2)).cells \ (sh (a + 1)).cells) ∈ items :=
      (hmem _ _).2 ((hst ⟨a + 1, hak⟩).1 ▸ List.mem_singleton_self _)
    rcases List.append_of_mem h1in with ⟨pre, post, heq⟩
    let suf := (a + 1, (sh (a + 2)).cells \ (sh (a + 1)).cells) :: post
    have hle := hyam (suf.map Prod.fst) ⟨pre.map Prod.fst, by rw [← List.map_append, ← heq]⟩ a
    have hc1 : 0 < (suf.map Prod.fst).count (a + 1) :=
      List.count_pos_iff.2 (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)
    rcases List.mem_map.1 (List.count_pos_iff.1 (by omega : 0 < (suf.map Prod.fst).count a)) with
      ⟨⟨x, X⟩, hX, hxa⟩
    dsimp only at hxa; rw [hxa] at hX
    have hpost := (List.mem_cons.1 hX).resolve_left fun e => by have := (Prod.mk.inj e).1; omega
    have hXR : X = (sh (a + 1)).cells \ (sh a).cells := List.mem_singleton.1
      ((hst ⟨a, by omega⟩).1 ▸ (hmem a X).1 (heq ▸ List.mem_append_right pre hX))
    subst hXR
    have hpr := (List.pairwise_cons.1 (List.pairwise_append.1 (heq ▸ hpw)).2.1).1 _ hpost
    have p0 := hsp a (by omega); have p1 := hsp (a + 1) hak
    have h0i : a < bs.length := by omega
    have h1i : a + 1 < bs.length := by omega
    have hnl : ¬ bs[a]'h0i < bs[a + 1]'h1i := fun hlt => readingPrecedes_irrefl mode _
      (readingPrecedes_trans mode ((mc2_beta_step_precedes mode hn (hcol a) (hcol (a + 1))
        (hcol (a + 2)) p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 p1.1 p1.2.1 p1.2.2.1 p1.2.2.2).2 hlt) hpr)
    have hne : bs[a]'h0i ≠ bs[a + 1]'h1i := fun he => by
      have hm := p0.1; rw [he, p1.2.2.2, Finset.mem_insert, Finset.mem_erase] at hm
      have := p1.2.1; rcases hm with e | ⟨g, _⟩ <;> [omega; exact g rfl]
    omega
  · have hc' : ∀ s, (sh' s).colLen 0 ≤ M := fun s => colLen_zero_le_iff.2 fun i hi =>
      Nat.eq_zero_of_le_zero (colLen_zero_le_iff.1 hM i hi ▸ le_iff_rowLen_le.1 (hsub' s) i)
    let items := (List.range k).reverse.map fun a => (a, (sh' (a + 1)).cells \ (sh' a).cells)
    have hrev : (List.range k).reverse.Pairwise fun j i =>
        ReadingPrecedes mode ((sh' (j + 1)).cells \ (sh' j).cells)
          ((sh' (i + 1)).cells \ (sh' i).cells) := by
      rw [List.pairwise_reverse]
      refine mc2_pairwise_of_succ (r := fun x y => ReadingPrecedes mode
        ((sh' (y + 1)).cells \ (sh' y).cells) ((sh' (x + 1)).cells \ (sh' x).cells))
        (fun h1 h2 => readingPrecedes_trans mode h2 h1) fun a ha => ?_
      simp only [List.length_range, List.getElem_range] at ha ⊢
      have p0 := (hsp a (by omega)).2; have p1 := (hsp (a + 1) ha).2
      have r0 :=
        (isSkewRibbon_iff_betaDrop hn (hc' _)).2 ⟨hc' _, _, p0.1, p0.2.1, p0.2.2.1, p0.2.2.2⟩
      have r1 :=
        (isSkewRibbon_iff_betaDrop hn (hc' _)).2 ⟨hc' _, _, p1.1, p1.2.1, p1.2.2.1, p1.2.2.2⟩
      rcases mc2_skewRibbon_ht hn r0 with ⟨⟨_, g0⟩, ⟨_, t0⟩⟩
      rcases mc2_skewRibbon_ht hn r1 with ⟨⟨_, g1⟩, ⟨_, t1⟩⟩
      have hd : Disjoint ((sh' (a + 1)).cells \ (sh' a).cells)
          ((sh' (a + 2)).cells \ (sh' (a + 1)).cells) :=
        Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
      refine (readingPrecedes_total mode hd g0 t0 g1 t1).resolve_left fun h12 => ?_
      have := (mc2_beta_step_precedes mode hn (hc' a) (hc' (a + 1)) (hc' (a + 2))
        p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 p1.1 p1.2.1 p1.2.2.1 p1.2.2.2).1 h12
      have : bs'[a + 1]'(hbl ▸ ha) < bs'[a]'(by omega) :=
        List.pairwise_iff_getElem.1 hpw a (a + 1) _ _ (Nat.lt_succ_self a)
      omega
    refine ⟨items, List.pairwise_map.2 hrev, fun a X => ?_, ?_⟩
    · simp only [items, List.mem_map, List.mem_reverse, List.mem_range, Prod.mk.injEq]
      by_cases ha : a < k
      · rw [(hsp a ha).1, List.mem_singleton]
        exact ⟨fun ⟨_, _, e1, e2⟩ => e1 ▸ e2.symm, fun e => ⟨a, ha, rfl, e.symm⟩⟩
      · simp only [hnil a (not_lt.1 ha), List.not_mem_nil, iff_false]
        rintro ⟨_, hb, rfl, _⟩; exact ha hb
    · rw [show items.map Prod.fst = (List.range k).reverse by
        simp only [items, List.map_map, Function.comp_def, List.map_id']]
      have hy : ∀ t, IsYamanouchiWord (List.range t).reverse := fun t => by
        induction t with
        | zero => intro s hs _; rw [List.suffix_nil.1 hs]; exact le_rfl
        | succ t ih =>
          intro s hs a
          have hr : (List.range (t + 1)).reverse = t :: (List.range t).reverse := by
            rw [List.range_succ, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
          rcases List.suffix_cons_iff.1 (hr ▸ hs) with rfl | hs'
          · rw [← hr, List.count_reverse, List.count_reverse]
            have cnt : ∀ b, (List.range (t + 1)).count b =
                if b < t + 1 then 1 else 0 := fun b => by
              split_ifs with hb
              · exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hb)
              · exact List.count_eq_zero.2 fun h => hb (List.mem_range.1 h)
            rw [cnt, cnt]; split_ifs <;> omega
          · exact ih s hs' a
      exact hy k

private lemma mc2_bot_transpose : (⊥ : YoungDiagram).transpose = ⊥ :=
  ext_rowLen fun i => by
    rw [YoungDiagram.rowLen_transpose, mc2_bot_rowLen]
    exact Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot (x := (0, i)) ((⊥ : YoungDiagram).mem_iff_lt_colLen.2 h)

private lemma mc2_col_yam_card (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot) (k : ℕ) :
    yamanouchiCard mode n lam (rectDiagram k 1) =
      if (∀ r : Fin n, (quot r).rowLen 0 ≤ 1) ∧ ∑ r : Fin n, (quot r).cells.card = k
      then 1 else 0 := by
  have ⟨hct, hqt⟩ := (empty_core_quotient_bijection hn).2 lam quot hcore hq
  let rev : Fin n ≃ Fin n :=
    ⟨fun r => ⟨n - 1 - r.1, by omega⟩, fun r => ⟨n - 1 - r.1, by omega⟩,
      fun r => Fin.ext (by dsimp only; omega), fun r => Fin.ext (by dsimp only; omega)⟩
  have hct_card : ∀ mu : YoungDiagram, mu.transpose.cells.card = mu.cells.card := fun mu =>
    Finset.card_bij (fun p _ => p.swap)
      (fun _ h => (YoungDiagram.mem_cells _).2
        (YoungDiagram.mem_transpose.1 ((YoungDiagram.mem_cells _).1 h)))
      (fun _ _ _ _ h => Prod.swap_injective h)
      fun p h => ⟨p.swap, (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_transpose.2
        (by simpa only [Prod.swap_swap] using (YoungDiagram.mem_cells _).1 h)), Prod.swap_swap p⟩
  let M := lam.colLen 0 + lam.rowLen 0 + n
  have hMc : lam.colLen 0 ≤ M := by omega
  have hMr : lam.rowLen 0 ≤ M := by omega
  have hMt : lam.transpose.colLen 0 ≤ M := by rwa [lam.colLen_transpose]
  have hcond : ((∀ r : Fin n, (quot r).rowLen 0 ≤ 1) ∧ ∑ r : Fin n, (quot r).cells.card = k) ↔
      (∀ r : Fin n, (quot (rev r)).transpose.colLen 0 ≤ 1) ∧
        ∑ r : Fin n, (quot (rev r)).transpose.cells.card = k := by
    simp_rw [YoungDiagram.colLen_transpose, hct_card,
      Equiv.sum_comp rev (fun r => (quot r).cells.card)]
    exact and_congr_left' ⟨fun h r => h (rev r),
      fun h r => by have hr := h (rev.symm r); rwa [Equiv.apply_symm_apply] at hr⟩
  have hsw :=
    stanton_white_horiz_strip_iff hn ⊥ lam.transpose (fun _ => ⊥) _ hct (mc2_bot_quot hn) hqt k
  simp only [YoungDiagram.cells_bot, Finset.card_empty, Nat.sub_zero, mc2_ohs_bot] at hsw
  have toStrip : ∀ T : RibbonTableau n lam (rectDiagram k 1), IsModeYamanouchi mode T →
      ∃ (sh : ℕ → YoungDiagram) (ts : List (Finset (ℕ × ℕ))),
        sh k = lam ∧ ∃ htl : ts.length = k, IsHorizRibbonStrip n ⊥ lam.transpose ts ∧
        ∀ (a : ℕ) (ha : a < k), sh a ≤ sh (a + 1) ∧
          T.1 a = [(sh (a + 1)).cells \ (sh a).cells] ∧
          ts[a]'(htl ▸ ha) = (sh (a + 1)).transpose.cells \ (sh a).transpose.cells := by
    intro T hTy
    rcases (mc2_col_yam_iff mode hn hMc T).1 hTy with ⟨sh, bs, hbl, hpw, h0, hk, hsub, hsp⟩
    have hc : ∀ s, (sh s).colLen 0 ≤ M := fun s => colLen_zero_le_iff.2 fun i hi =>
      Nat.eq_zero_of_le_zero (colLen_zero_le_iff.1 hMc i hi ▸ le_iff_rowLen_le.1 (hsub s) i)
    have hr : ∀ s, (sh s).rowLen 0 ≤ M := fun s => le_trans (le_iff_rowLen_le.1 (hsub s) 0) hMr
    let ts := List.ofFn fun a : Fin k => (sh (a.1 + 1)).transpose.cells \ (sh a.1).transpose.cells
    refine ⟨sh, ts, hk, List.length_ofFn, (horizRibbonStrip_iff_inc_betas hn hMt ts).2
      ⟨fun s => (sh s).transpose,
        List.ofFn fun a : Fin k => 2 * M - 1 - (bs[a.1]'(hbl ▸ a.2) - n),
        by simp only [ts, List.length_ofFn], List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_,
        h0.symm ▸ mc2_bot_transpose, by simp only [List.length_ofFn, hk],
        fun s _ => by rw [(sh s).colLen_transpose]; exact hr s, fun a ha => ?_⟩,
      fun a ha => ⟨((isSkewRibbon_iff_betaDrop hn (hc _)).2 ⟨hc _, _, (hsp a ha).2.1,
        (hsp a ha).2.2.1, (hsp a ha).2.2.2.1, (hsp a ha).2.2.2.2⟩).1, (hsp a ha).1,
        by simp only [ts, List.getElem_ofFn]⟩⟩
    · simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
      have hgt : bs[j]'(hbl ▸ hj) < bs[i]'(hbl ▸ hi) :=
        List.pairwise_iff_getElem.1 hpw i j _ _ hij
      have := mc2_beta_lt (hr (i + 1)) (hsp i hi).2.1
      have := (hsp i hi).2.2.1; have := (hsp j hj).2.2.1; omega
    · simp only [ts, List.length_ofFn, List.getElem_ofFn] at ha ⊢
      exact ⟨trivial, (mc2_betaDrop_transpose hn (hc a) (hc (a + 1)) (hr (a + 1)) (hsp a ha).2).2⟩
  split_ifs with hc0
  · rcases hsw.2 ⟨mc2_core_bot n, (hcond.1 hc0).1, (hcond.1 hc0).2⟩ with ⟨ts, hst, htl⟩
    rcases (horizRibbonStrip_iff_inc_betas hn hMt ts).1 hst with
      ⟨ut, bst, hblt, hpwt, ut0, utk, uct, spt⟩
    have hbk : bst.length = k := hblt.trans htl
    have ule : ∀ t < k, ut t ≤ ut (t + 1) := fun t ht =>
      ((isSkewRibbon_iff_betaDrop hn (uct (t + 1) (by omega))).2 ⟨uct t (by omega), _,
        (spt t (hbk ▸ ht)).2.1, (spt t (hbk ▸ ht)).2.2.1, (spt t (hbk ▸ ht)).2.2.2.1,
        (spt t (hbk ▸ ht)).2.2.2.2⟩).1
    have usub : ∀ s ≤ k, ut s ≤ lam.transpose := fun s hs =>
      utk ▸ hbk ▸ mc2_chain_mono ule hs le_rfl
    have ur : ∀ s ≤ k, (ut s).rowLen 0 ≤ M := fun s hs =>
      le_trans (le_iff_rowLen_le.1 (usub s hs) 0) (by rwa [lam.rowLen_transpose])
    let sh₀ : ℕ → YoungDiagram := fun s => if s ≤ k then (ut s).transpose else lam
    have htr : ∀ (a : ℕ) (ha : a < k),
        mc2_betaDrop n (sh₀ a) (sh₀ (a + 1)) M (2 * M - 1 - (bst[a]'(hbk ▸ ha) - n)) :=
      fun a ha => by
        simp only [sh₀, if_pos (le_of_lt ha), if_pos (Nat.succ_le_of_lt ha)]
        exact (mc2_betaDrop_transpose hn (uct a (by omega)) (uct (a + 1) (by omega))
          (ur (a + 1) (by omega)) (spt a (hbk ▸ ha)).2).2
    have hsh0_sub : ∀ s, sh₀ s ≤ lam := fun s => by
      dsimp only [sh₀]; split_ifs with hs
      · exact lam.transpose_transpose ▸ YoungDiagram.transpose_le_iff.2 (usub s hs)
      · exact le_rfl
    have hsk : ∀ (a : ℕ) (ha : a < k), IsSkewRibbon n (sh₀ a) (sh₀ (a + 1)) := fun a ha => by
      have d := htr a ha
      have cl : ∀ s, (sh₀ s).colLen 0 ≤ M := fun s => colLen_zero_le_iff.2 fun i hi =>
        Nat.eq_zero_of_le_zero (colLen_zero_le_iff.1 hMc i hi ▸ le_iff_rowLen_le.1 (hsh0_sub s) i)
      exact (isSkewRibbon_iff_betaDrop hn (cl _)).2 ⟨cl _, _, d.1, d.2.1, d.2.2.1, d.2.2.2⟩
    let T₀ : RibbonTableau n lam (rectDiagram k 1) :=
      ⟨fun a => if a < k then [(sh₀ (a + 1)).cells \ (sh₀ a).cells] else [], sh₀,
        by simp only [sh₀, Nat.zero_le, ↓reduceIte, ut0, mc2_bot_transpose], fun a => by
          by_cases ha : a < k
          · simp only [if_pos ha, rowLen_rectDiagram, List.length_singleton, true_and]
            exact ⟨fun t => if t = 0 then sh₀ a else sh₀ (a + 1), rfl, rfl,
              fun ⟨s, hs⟩ => by
                cases Nat.lt_one_iff.1 (by simpa only [List.length_singleton] using hs)
                exact ⟨rfl, hsk a ha⟩,
              fun ⟨s₁, h1⟩ ⟨s₂, h2⟩ hlt => by
                simp only [List.length_singleton] at h1 h2; cases (show s₁ = s₂ by omega)
                exact (lt_irrefl _ hlt).elim⟩
          · refine ⟨by simp only [if_neg ha, rowLen_rectDiagram, List.length_nil], ?_⟩
            dsimp only [sh₀]; rw [if_neg ha, if_neg (show ¬ a + 1 ≤ k by omega)]
            by_cases hak : a = k
            · subst hak; rw [if_pos le_rfl, ← hbk, utk, lam.transpose_transpose]
              exact mc2_strip_empty lam
            · rw [if_neg (show ¬ a ≤ k by omega)]; exact mc2_strip_empty lam,
        k, fun a ha => by rw [rowLen_rectDiagram, if_neg (not_lt.2 ha)],
        by simp only [sh₀, le_rfl, ↓reduceIte, ← hbk, utk, YoungDiagram.transpose_transpose]⟩
    have hy₀ : IsModeYamanouchi mode T₀ := (mc2_col_yam_iff mode hn hMc T₀).2
      ⟨sh₀, List.ofFn fun a : Fin k => 2 * M - 1 - (bst[a.1]'(hbk ▸ a.2) - n), List.length_ofFn,
        List.pairwise_iff_getElem.2 fun i j hi hj hij => by
          simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
          have : bst[i]'(hbk ▸ hi) < bst[j]'(hbk ▸ hj) :=
            List.pairwise_iff_getElem.1 hpwt i j _ _ hij
          have := mc2_beta_lt (ur (j + 1) (by omega)) (spt j (hbk ▸ hj)).2.1
          have := (spt i (hbk ▸ hi)).2.2.1; have := (spt j (hbk ▸ hj)).2.2.1; omega,
        by simp only [sh₀, Nat.zero_le, ↓reduceIte, ut0, mc2_bot_transpose],
        by simp only [sh₀, le_rfl, ↓reduceIte, ← hbk, utk, YoungDiagram.transpose_transpose],
        hsh0_sub, fun a ha => ⟨if_pos ha, by simpa only [List.getElem_ofFn] using htr a ha⟩⟩
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨T₀, hy₀⟩, fun ⟨T, hTy⟩ => Subtype.ext (Subtype.ext ?_)⟩
    rcases toStrip T hTy with ⟨sh, ts', hk', htl', hst', hget⟩
    have hte := (horiz_ribbon_strip_unique_and_top_boundary hn ⊥ lam.transpose).1 _ _ hst' hst
    have hshe : ∀ t ≤ k, sh (k - t) = sh₀ (k - t) := fun t => by
      induction t with
      | zero =>
        intro _
        rw [Nat.sub_zero, hk']; simp only [sh₀, le_rfl, ↓reduceIte, ← hbk, utk]
        exact lam.transpose_transpose.symm
      | succ t ih =>
        intro ht
        let idx := k - (t + 1)
        have hprev : sh (idx + 1) = sh₀ (idx + 1) := by
          simpa only [show k - t = idx + 1 by omega] using ih (le_of_lt ht)
        have hs0 : (sh₀ (idx + 1)).transpose = ut (idx + 1) := by
          simp only [sh₀, if_pos (show idx + 1 ≤ k by omega), YoungDiagram.transpose_transpose]
        have hg : ts'[idx]'(by omega) = ts[idx]'(by omega) := by simp only [hte]
        rw [(hget idx (by omega)).2.2, (spt idx (by omega)).1, hprev, hs0] at hg
        have l1 : (sh idx).transpose.cells ⊆ (ut (idx + 1)).cells := by
          rw [← hs0, YoungDiagram.cells_subset_iff, YoungDiagram.transpose_le_iff, ← hprev]
          exact (hget idx (by omega)).1
        have l2 := YoungDiagram.cells_subset_iff.2 (ule idx (by omega))
        have heq_t : (sh idx).transpose = ut idx := le_antisymm
          (YoungDiagram.cells_subset_iff.1 fun p h => Classical.byContradiction fun g =>
            (Finset.mem_sdiff.1 (hg.symm ▸ Finset.mem_sdiff.2 ⟨l1 h, g⟩)).2 h)
          (YoungDiagram.cells_subset_iff.1 fun p h => Classical.byContradiction fun g =>
            (Finset.mem_sdiff.1 (hg ▸ Finset.mem_sdiff.2 ⟨l2 h, g⟩)).2 h)
        dsimp only [sh₀]; rw [if_pos (show idx ≤ k by omega), ← heq_t]
        exact (sh idx).transpose_transpose.symm
    funext a
    by_cases ha : a < k
    · have e0 : sh a = sh₀ a := by
        simpa only [show k - (k - a) = a by omega] using hshe (k - a) (by omega)
      have e1 : sh (a + 1) = sh₀ (a + 1) := by
        simpa only [show k - (k - (a + 1)) = a + 1 by omega] using hshe (k - (a + 1)) (by omega)
      rw [(hget a ha).2.1, e0, e1]; exact (if_pos ha).symm
    · rcases T.2 with ⟨_, _, hlay, _⟩
      exact (List.eq_nil_of_length_eq_zero ((hlay a).1.trans
        (by rw [rowLen_rectDiagram, if_neg ha]))).trans (if_neg ha).symm
  · refine @Nat.card_of_isEmpty _ ⟨fun ⟨T, hTy⟩ => hc0 (hcond.2 ?_)⟩
    rcases toStrip T hTy with ⟨_, ts', _, htl', hst', _⟩
    exact (hsw.1 ⟨ts', hst', htl'⟩).2

private def mc2_isPacked (k : ℕ) (w : ℕ →₀ ℕ) : Prop :=
  (w.sum fun _ e => e) = k ∧ w.support = Finset.range w.support.card

private noncomputable def mc2_erFunc (k : ℕ) (P : MvPolynomial ℕ ℤ) : ℤ :=
  P.support.sum fun w =>
    @ite _ (mc2_isPacked k w) (Classical.propDecidable _)
      ((-1 : ℤ) ^ (k - w.support.card) * P.coeff w) 0

private lemma mc2_erFunc_of_sup (k : ℕ) (P : MvPolynomial ℕ ℤ) {U : Finset (ℕ →₀ ℕ)}
    (hU : P.support ⊆ U) :
    mc2_erFunc k P = U.sum fun w => @ite _ (mc2_isPacked k w) (Classical.propDecidable _)
      ((-1 : ℤ) ^ (k - w.support.card) * P.coeff w) 0 :=
  Finset.sum_subset hU fun _ _ hn => by
    rw [MvPolynomial.notMem_support_iff.1 hn]; split_ifs <;> simp only [mul_zero]

private lemma mc2_erFunc_sum {α : Type*} (k : ℕ) (S : Finset α) (f : α → MvPolynomial ℕ ℤ) :
    mc2_erFunc k (∑ x ∈ S, f x) = ∑ x ∈ S, mc2_erFunc k (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mc2_erFunc, MvPolynomial.support_zero, Finset.sum_empty]
  | @insert a s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
    let U := (f a + ∑ x ∈ s, f x).support ∪ ((f a).support ∪ (∑ x ∈ s, f x).support)
    rw [mc2_erFunc_of_sup k _ (U := U) Finset.subset_union_left,
      mc2_erFunc_of_sup k (f a) (U := U)
        (Finset.subset_union_left.trans Finset.subset_union_right),
      mc2_erFunc_of_sup k (∑ x ∈ s, f x) (U := U)
        (Finset.subset_union_right.trans Finset.subset_union_right), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hca : (f a + ∑ x ∈ s, f x).coeff w = (f a).coeff w + (∑ x ∈ s, f x).coeff w := rfl
    rw [hca]; split_ifs <;> simp only [mul_add, add_zero]

private lemma mc2_erFunc_C_mul (k : ℕ) (c : ℤ) (P : MvPolynomial ℕ ℤ) :
    mc2_erFunc k (MvPolynomial.C c * P) = c * mc2_erFunc k P := by
  classical
  rw [mc2_erFunc_of_sup k (MvPolynomial.C c * P) (U := (MvPolynomial.C c * P).support ∪ P.support)
      Finset.subset_union_left,
    mc2_erFunc_of_sup k P (U := (MvPolynomial.C c * P).support ∪ P.support)
      Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MvPolynomial.coeff_C_mul]; split_ifs <;> simp only [mul_left_comm, mul_zero]

private noncomputable def mc2_wtSum {m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) : ℕ →₀ ℕ :=
  Finset.univ.sum fun r => ssytWeight (F r)

private lemma mc2_schur_prod_sum (N : ℕ) {m : ℕ} (qs : Fin m → YoungDiagram) :
    (∏ r : Fin m, schurPoly N (qs r)) =
      @Finset.sum (∀ r, BoundedSSYT N (qs r)) _ _
        (@Finset.univ _ (Fintype.ofFinite _))
        fun F => MvPolynomial.monomial (mc2_wtSum fun r => (F r).1) 1 := by
  classical
  let ft : ∀ r, Fintype (BoundedSSYT N (qs r)) := fun _ => Fintype.ofFinite _
  have h1 : ∀ r, schurPoly N (qs r) = @Finset.sum _ _ _ (@Finset.univ _ (ft r))
      fun T => MvPolynomial.monomial (ssytWeight T.1) 1 := fun r => by
    change (∑ᶠ T : BoundedSSYT N (qs r), _) = _
    rw [@finsum_eq_sum_of_fintype _ _ _ (ft r)]
    exact Finset.sum_congr rfl fun T _ => prod_X_eq_monomial T.1
  simp_rw [h1]; rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun F _ => F) (fun F _ => @Finset.mem_univ _ (Fintype.ofFinite _) F)
    (fun _ _ _ _ h => h)
    (fun F _ => ⟨F, Fintype.mem_piFinset.2 fun r => @Finset.mem_univ _ (ft r) _, rfl⟩)
    fun F _ => ?_
  have : ∀ S : Finset (Fin m),
      (∏ r ∈ S, (MvPolynomial.monomial (ssytWeight (F r).1) 1 : MvPolynomial ℕ ℤ)) =
        MvPolynomial.monomial (S.sum fun r => ssytWeight (F r).1) 1 := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rfl
    | @insert _ _ hr ih =>
      have hm : ∀ s t : ℕ →₀ ℕ, (MvPolynomial.monomial s 1 : MvPolynomial ℕ ℤ) *
          MvPolynomial.monomial t 1 = MvPolynomial.monomial (s + t) 1 :=
        fun s t => one_mul (1 : ℤ) ▸ AddMonoidAlgebra.single_mul_single s t (1 : ℤ) 1
      rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, hm]
  exact this Finset.univ

private lemma mc2_wtSum_deg {m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) :
    ((mc2_wtSum F).sum fun _ e => e) = ∑ r : Fin m, (qs r).cells.card := by
  have hsum : ∀ {α : Type} (S : Finset α) (g : α → ℕ →₀ ℕ),
      ((S.sum g).sum fun _ e => e) = ∑ x ∈ S, ((g x).sum fun _ e => e) := fun S g => by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Finsupp.sum_zero_index]
    | @insert _ _ hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
      exact Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
  refine (hsum Finset.univ fun r => ssytWeight (F r)).trans (Finset.sum_congr rfl fun r _ => ?_)
  exact (hsum (qs r).cells fun p => Finsupp.single (F r p.1 p.2) 1).trans
    (by simp only [Finsupp.sum_single_index, Finset.sum_const, smul_eq_mul, mul_one])

private def mc2_cells (m : ℕ) (qs : Fin m → YoungDiagram) : Finset (Σ _ : Fin m, ℕ × ℕ) :=
  Finset.univ.sigma fun r => (qs r).cells

private def mc2_fib {m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) (x : ℕ) : Finset (Σ _ : Fin m, ℕ × ℕ) :=
  (mc2_cells m qs).filter fun c => F c.1 c.2.1 c.2.2 = x

private lemma mc2_wtSum_apply {m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) (x : ℕ) :
    mc2_wtSum F x = (mc2_fib F x).card := by
  simp only [mc2_wtSum, Finsupp.finsetSum_apply, ssytWeight_apply, mc2_fib, mc2_cells]
  rw [← Finset.card_sigma]; congr 1; ext ⟨_, _⟩
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mc2_packed_iff {k m : ℕ} {qs : Fin m → YoungDiagram}
    (hk : ∑ r : Fin m, (qs r).cells.card = k)
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) :
    mc2_isPacked k (mc2_wtSum F) ↔
      ∀ x, (mc2_fib F x).Nonempty ↔ x < (mc2_wtSum F).support.card := by
  simp only [mc2_isPacked, mc2_wtSum_deg F, hk, true_and, Finset.ext_iff, Finsupp.mem_support_iff,
    mc2_wtSum_apply, Finset.card_ne_zero, Finset.mem_range, Finset.nonempty_iff_ne_empty]

private lemma mc2_packed_of_range {k m s : ℕ} {qs : Fin m → YoungDiagram}
    (hk : ∑ r : Fin m, (qs r).cells.card = k)
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r))
    (hs : ∀ x, (mc2_fib F x).Nonempty ↔ x < s) :
    mc2_isPacked k (mc2_wtSum F) ∧ (mc2_wtSum F).support.card = s ∧ s ≤ k := by
  have hsup : (mc2_wtSum F).support = Finset.range s := by
    ext x
    rw [Finsupp.mem_support_iff, mc2_wtSum_apply, Finset.card_ne_zero, hs, Finset.mem_range]
  have hsc : (mc2_wtSum F).support.card = s := by rw [hsup, Finset.card_range]
  refine ⟨⟨(mc2_wtSum_deg F).trans hk, hsc ▸ hsup⟩, hsc, ?_⟩
  have hsum : ∑ x ∈ Finset.range s, (mc2_fib F x).card = k := by
    simp_rw [← mc2_wtSum_apply]; rw [← hsup]; exact (mc2_wtSum_deg F).trans hk
  have hle : ∑ _ ∈ Finset.range s, 1 ≤ ∑ x ∈ Finset.range s, (mc2_fib F x).card :=
    Finset.sum_le_sum fun x hx => Finset.card_pos.2 ((hs x).2 (Finset.mem_range.1 hx))
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hsum] at hle; exact hle

private def mc2_key (k : ℕ) {m : ℕ} (c : Σ _ : Fin m, ℕ × ℕ) : ℕ := c.1.1 * (k + 1) + c.2.2

private lemma mc2_key_inj {k m : ℕ} {qs : Fin m → YoungDiagram}
    (hk : ∑ r : Fin m, (qs r).cells.card = k)
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) {x : ℕ} {c₁ c₂ : Σ _ : Fin m, ℕ × ℕ}
    (h1 : c₁ ∈ mc2_fib F x) (h2 : c₂ ∈ mc2_fib F x) (he : mc2_key k c₁ = mc2_key k c₂) :
    c₁ = c₂ := by
  have col_lt : ∀ c ∈ mc2_cells m qs, c.2.2 < k + 1 := fun ⟨r, i, j⟩ hc => by
    have hm := (YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 hc).2
    have hrl : (qs r).rowLen i ≤ (qs r).cells.card := by
      rw [(qs r).rowLen_eq_card]
      exact Finset.card_le_card fun _ hp => (YoungDiagram.mem_cells _).2 ((qs r).mem_row_iff.1 hp).1
    have hcr : (qs r).cells.card ≤ k :=
      hk ▸ Finset.single_le_sum (f := fun r => (qs r).cells.card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have := (qs r).mem_iff_lt_rowLen.1 hm; dsimp only; omega
  have ⟨m1, v1⟩ := Finset.mem_filter.1 h1; have ⟨m2, v2⟩ := Finset.mem_filter.1 h2
  have l1 := col_lt c₁ m1; have l2 := col_lt c₂ m2
  rcases c₁ with ⟨r₁, i₁, j₁⟩; rcases c₂ with ⟨r₂, i₂, j₂⟩
  simp only [mc2_key] at he l1 l2 v1 v2
  have hre : r₁ = r₂ := Fin.ext <| by
    rcases lt_trichotomy r₁.1 r₂.1 with h | h | h
    · have := Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt h)
      rw [Nat.add_one_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt h)
      rw [Nat.add_one_mul] at this; omega
  subst hre
  cases (show j₁ = j₂ by omega)
  have hc1 := (YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m1).2
  have hc2 := (YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m2).2
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · have := (F r₁).col_strict h hc2; omega
  · rfl
  · have := (F r₁).col_strict h hc1; omega

private def mc2_maxKey (k : ℕ) {m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) (x : ℕ) : ℕ :=
  (mc2_fib F x).sup (mc2_key k)

private def mc2_canMerge (k : ℕ) {m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) (x : ℕ) : Prop :=
  (mc2_fib F x).Nonempty ∧ (mc2_fib F (x + 1)).card = 1 ∧
    mc2_maxKey k F x < mc2_maxKey k F (x + 1)

private def mc2_active (k : ℕ) {m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) (x : ℕ) : Prop :=
  mc2_canMerge k F x ∨ 2 ≤ (mc2_fib F x).card

private def mc2_doMerge {k m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) {x : ℕ}
    (hm : mc2_canMerge k F x) (r : Fin m) : SemistandardYoungTableau (qs r) where
  entry i j := if F r i j ≤ x then F r i j else F r i j - 1
  row_weak' hj hc := by have := (F r).row_weak hj hc; split_ifs <;> omega
  col_strict' {i₁ i₂ j} hi hc := by
    have hlt := (F r).col_strict hi hc
    split_ifs with g1 g2
    · exact hlt
    · by_cases he : F r i₁ j = x ∧ F r i₂ j = x + 1
      · exfalso
        have c1 := (qs r).up_left_mem (le_of_lt hi) le_rfl hc
        have f1 : (⟨r, (i₁, j)⟩ : Σ _, ℕ × ℕ) ∈ mc2_fib F x :=
          Finset.mem_filter.2
            ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, (YoungDiagram.mem_cells _).2 c1⟩, he.1⟩
        have f2 : (⟨r, (i₂, j)⟩ : Σ _, ℕ × ℕ) ∈ mc2_fib F (x + 1) :=
          Finset.mem_filter.2
            ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, (YoungDiagram.mem_cells _).2 hc⟩, he.2⟩
        rcases Finset.card_eq_one.1 hm.2.1 with ⟨c, hce⟩
        have hcc : (⟨r, (i₂, j)⟩ : Σ _, ℕ × ℕ) = c :=
          Finset.mem_singleton.1 (by rwa [hce] at f2)
        rw [← hcc] at hce
        have hmx : mc2_maxKey k F (x + 1) = mc2_key k ⟨r, (i₂, j)⟩ := by
          simp only [mc2_maxKey, hce, Finset.sup_singleton]
        exact not_lt_of_ge (Finset.le_sup f1) (hmx ▸ hm.2.2)
      · omega
    · omega
    · omega
  zeros' hnc := by simp only [(F r).zeros hnc, Nat.zero_le, ↓reduceIte]

private lemma mc2_doMerge_fib {k m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) {x : ℕ}
    (hm : mc2_canMerge k F x) (z : ℕ) :
    mc2_fib (mc2_doMerge F hm) z =
      if z < x then mc2_fib F z
      else if z = x then mc2_fib F x ∪ mc2_fib F (x + 1) else mc2_fib F (z + 1) := by
  ext c
  have he : mc2_doMerge F hm c.1 c.2.1 c.2.2 =
      if F c.1 c.2.1 c.2.2 ≤ x then F c.1 c.2.1 c.2.2 else F c.1 c.2.1 c.2.2 - 1 := rfl
  split_ifs with h1 h2
  · simp only [mc2_fib, Finset.mem_filter, he]
    exact and_congr_right fun _ => by split_ifs <;> omega
  · subst h2; simp only [mc2_fib, Finset.mem_union, Finset.mem_filter, he]
    exact ⟨fun ⟨hc, hv⟩ => by
        split_ifs at hv <;> [exact Or.inl ⟨hc, hv⟩; exact Or.inr ⟨hc, by omega⟩],
      fun h => h.elim (fun ⟨hc, hv⟩ => ⟨hc, by rw [hv, if_pos le_rfl]⟩)
        fun ⟨hc, hv⟩ => ⟨hc, by rw [hv]; split_ifs <;> omega⟩⟩
  · simp only [mc2_fib, Finset.mem_filter, he]
    exact and_congr_right fun _ => by split_ifs <;> omega

private noncomputable def mc2_doSplit {k m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) {x : ℕ} {c₀ : Σ _ : Fin m, ℕ × ℕ}
    (hc₀ : c₀ ∈ mc2_fib F x) (hmx : mc2_key k c₀ = mc2_maxKey k F x)
    (r : Fin m) : SemistandardYoungTableau (qs r) where
  entry i j :=
    if x < F r i j then F r i j + 1
    else @ite _ ((⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) = c₀) (Classical.propDecidable _) (x + 1) (F r i j)
  row_weak' {i j₁ j₂} hj hc := by
    have hle := (F r).row_weak hj hc
    by_cases g1 : x < F r i j₁
    · rw [if_pos g1, if_pos (lt_of_lt_of_le g1 hle)]; omega
    · rw [if_neg g1]; by_cases g3 : (⟨r, (i, j₁)⟩ : Σ _, ℕ × ℕ) = c₀
      · rw [if_pos g3]
        have he1 : F r i j₁ = x := by
          have hv := (Finset.mem_filter.1 hc₀).2; rw [← g3] at hv; exact hv
        by_cases g2 : x < F r i j₂
        · rw [if_pos g2]; omega
        · rw [if_neg g2]; by_cases g4 : (⟨r, (i, j₂)⟩ : Σ _, ℕ × ℕ) = c₀
          · rw [if_pos g4]
          · exfalso
            have m2 : (⟨r, (i, j₂)⟩ : Σ _, ℕ × ℕ) ∈ mc2_fib F x := Finset.mem_filter.2
              ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, (YoungDiagram.mem_cells _).2 hc⟩,
                by dsimp only; omega⟩
            have hkm : mc2_key k ⟨r, (i, j₂)⟩ ≤ mc2_key k ⟨r, (i, j₁)⟩ := by
              rw [g3, hmx]; exact Finset.le_sup m2
            have : j₁ ≠ j₂ := fun e => g4 (e ▸ g3)
            simp only [mc2_key] at hkm; omega
      · rw [if_neg g3]; split_ifs <;> omega
  col_strict' {i₁ i₂ j} hi hc := by
    have hlt := (F r).col_strict hi hc
    by_cases g1 : x < F r i₁ j
    · rw [if_pos g1, if_pos (lt_trans g1 hlt)]; omega
    · rw [if_neg g1]; by_cases g3 : (⟨r, (i₁, j)⟩ : Σ _, ℕ × ℕ) = c₀
      · have he1 : F r i₁ j = x := by
          have hv := (Finset.mem_filter.1 hc₀).2; rw [← g3] at hv; exact hv
        rw [if_pos g3, if_pos (show x < F r i₂ j by omega)]; omega
      · rw [if_neg g3]; split_ifs <;> omega
  zeros' {i j} hnc := by
    have hne : (⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) ≠ c₀ := fun e =>
      hnc ((YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 (Finset.mem_filter.1 (e ▸ hc₀)).1).2)
    simp only [(F r).zeros hnc, Nat.not_lt_zero, ↓reduceIte, if_neg hne]

private lemma mc2_doSplit_fib {k m : ℕ} {qs : Fin m → YoungDiagram}
    (F : ∀ r : Fin m, SemistandardYoungTableau (qs r)) {x : ℕ} {c₀ : Σ _ : Fin m, ℕ × ℕ}
    (hc₀ : c₀ ∈ mc2_fib F x) (hmx : mc2_key k c₀ = mc2_maxKey k F x) (z : ℕ) :
    mc2_fib (mc2_doSplit F hc₀ hmx) z =
      if z < x then mc2_fib F z
      else if z = x then (mc2_fib F x).erase c₀
      else if z = x + 1 then {c₀} else mc2_fib F (z - 1) := by
  have ⟨c0m, c0v⟩ := Finset.mem_filter.1 hc₀
  ext c
  have he : mc2_doSplit F hc₀ hmx c.1 c.2.1 c.2.2 = if x < F c.1 c.2.1 c.2.2
      then F c.1 c.2.1 c.2.2 + 1
      else @ite _ (c = c₀) (Classical.propDecidable _) (x + 1) (F c.1 c.2.1 c.2.2) := rfl
  have ec : c = c₀ → F c.1 c.2.1 c.2.2 = x := fun e => e ▸ c0v
  split_ifs with h1 h2 h3
  · simp only [mc2_fib, Finset.mem_filter, he]; refine and_congr_right fun _ => ?_
    split_ifs with g1 g2 <;> [omega; (have := ec g2; omega); omega]
  · subst h2; simp only [mc2_fib, Finset.mem_erase, Finset.mem_filter, he]
    refine ⟨fun ⟨hc, hv⟩ => ?_, fun ⟨hne, hc, hv⟩ => ?_⟩
    · split_ifs at hv with g1 g2 <;> [omega; omega; exact ⟨g2, hc, hv⟩]
    · exact ⟨hc, by simp only [hv, lt_irrefl, ↓reduceIte, if_neg hne]⟩
  · subst h3; simp only [mc2_fib, Finset.mem_filter, Finset.mem_singleton, he]
    refine ⟨fun ⟨_, hv⟩ => ?_, fun e => ?_⟩
    · split_ifs at hv with g1 g2 <;> [omega; exact g2; omega]
    · subst e; exact ⟨c0m, by simp only [c0v, lt_irrefl, ↓reduceIte]⟩
  · simp only [mc2_fib, Finset.mem_filter, he]
    exact and_congr_right fun _ => by split_ifs <;> omega

private def mc2_Packed (k m : ℕ) (qs : Fin m → YoungDiagram) : Type :=
  { F : ∀ r : Fin m, BoundedSSYT k (qs r) // mc2_isPacked k (mc2_wtSum fun r => (F r).1) }

private instance mc2_packed_instFinite (k m : ℕ) (qs : Fin m → YoungDiagram) :
    Finite (mc2_Packed k m qs) :=
  Subtype.finite

private lemma mc2_packed_merge_props {k m : ℕ} {qs : Fin m → YoungDiagram}
    (hk : ∑ r : Fin m, (qs r).cells.card = k) (P : mc2_Packed k m qs) {x : ℕ}
    (hm : mc2_canMerge k (fun r => (P.1 r).1) x)
    (htop : ∀ y, x < y → ¬ mc2_active k (fun r => (P.1 r).1) y) :
    ∃ Q : mc2_Packed k m qs,
      (∀ r, (Q.1 r).1 = mc2_doMerge (fun r => (P.1 r).1) hm r) ∧
      (mc2_wtSum fun r => (Q.1 r).1).support.card + 1 =
        (mc2_wtSum fun r => (P.1 r).1).support.card ∧
      ¬ mc2_canMerge k (fun r => (Q.1 r).1) x ∧ 2 ≤ (mc2_fib (fun r => (Q.1 r).1) x).card ∧
      (∀ y, x < y → ¬ mc2_active k (fun r => (Q.1 r).1) y) ∧
      ∀ c, c ∈ mc2_fib (fun r => (P.1 r).1) (x + 1) →
        c ∈ mc2_fib (fun r => (Q.1 r).1) x ∧
          mc2_key k c = mc2_maxKey k (fun r => (Q.1 r).1) x := by
  let F := fun r => (P.1 r).1
  let s := (mc2_wtSum F).support.card
  have hfs := (mc2_packed_iff hk F).1 P.2
  have hx1 : x + 1 < s := (hfs (x + 1)).1 (Finset.card_pos.1 (hm.2.1.symm ▸ Nat.zero_lt_one))
  let G := mc2_doMerge F hm
  have hfg := mc2_doMerge_fib F hm
  have hgs : ∀ z, (mc2_fib G z).Nonempty ↔ z < s - 1 := fun z => by
    rw [hfg z]; split_ifs with h1 h2
    · rw [hfs]; omega
    · subst h2; exact ⟨fun _ => by omega, fun _ => Finset.union_nonempty.2 (Or.inl hm.1)⟩
    · rw [hfs]; omega
  have ⟨hgp, hsc, _⟩ := mc2_packed_of_range hk G hgs
  let Q : mc2_Packed k m qs := ⟨fun r => ⟨G r, fun i j hij => by
    have : F r i j < k := (P.1 r).2 i j hij
    change (if F r i j ≤ x then F r i j else F r i j - 1) < k
    split_ifs <;> omega⟩, hgp⟩
  have hfx : mc2_fib G x = mc2_fib F x ∪ mc2_fib F (x + 1) := by
    rw [hfg x, if_neg (lt_irrefl x), if_pos rfl]
  have hmx_eq : mc2_maxKey k G x = mc2_maxKey k F (x + 1) := by
    simp only [mc2_maxKey, hfx, Finset.sup_union]; exact sup_eq_right.2 (le_of_lt hm.2.2)
  have hge2 : 2 ≤ (mc2_fib G x).card := by
    have hdj : Disjoint (mc2_fib F x) (mc2_fib F (x + 1)) :=
      Finset.disjoint_filter.2 fun _ _ a b => by omega
    rw [hfx, Finset.card_union_of_disjoint hdj, hm.2.1]
    have : 0 < (mc2_fib F x).card := Finset.card_pos.2 hm.1; omega
  have hnm : ¬ mc2_canMerge k G x := fun ⟨_, hc1, hlt⟩ => by
    have hf1 : mc2_fib G (x + 1) = mc2_fib F (x + 2) := by
      rw [hfg (x + 1), if_neg (by omega), if_neg (by omega)]
    rw [hf1] at hc1
    change mc2_maxKey k G x < (mc2_fib G (x + 1)).sup (mc2_key k) at hlt
    rw [hf1, hmx_eq] at hlt
    exact htop (x + 1) (Nat.lt_succ_self x)
      (Or.inl ⟨Finset.card_pos.1 (by have := hm.2.1; omega), hc1, hlt⟩)
  refine ⟨Q, fun _ => rfl, by change (mc2_wtSum G).support.card + 1 = s; rw [hsc]; omega,
    hnm, hge2,
    fun y hy ha => htop (y + 1) (by omega) ?_,
    fun c hc => ⟨hfx ▸ Finset.mem_union_right _ hc, ?_⟩⟩
  · have e1 : mc2_fib G y = mc2_fib F (y + 1) := by
      rw [hfg y, if_neg (by omega), if_neg (by omega)]
    have e2 : mc2_fib G (y + 1) = mc2_fib F (y + 2) := by
      rw [hfg (y + 1), if_neg (by omega), if_neg (by omega)]
    change mc2_active k G y at ha
    simpa only [mc2_active, mc2_canMerge, mc2_maxKey, e1, e2] using ha
  · rcases Finset.card_eq_one.1 hm.2.1 with ⟨d, hd⟩
    have hcd : c = d := Finset.mem_singleton.1 (by rwa [hd] at hc); rw [← hcd] at hd
    change mc2_key k c = mc2_maxKey k G x; rw [hmx_eq, mc2_maxKey, hd, Finset.sup_singleton]

private lemma mc2_packed_split_props {k m : ℕ} {qs : Fin m → YoungDiagram}
    (hk : ∑ r : Fin m, (qs r).cells.card = k) (P : mc2_Packed k m qs) {x : ℕ}
    (hnm : ¬ mc2_canMerge k (fun r => (P.1 r).1) x)
    (hsp : 2 ≤ (mc2_fib (fun r => (P.1 r).1) x).card)
    (htop : ∀ y, x < y → ¬ mc2_active k (fun r => (P.1 r).1) y)
    {c₀ : Σ _ : Fin m, ℕ × ℕ} (hc₀ : c₀ ∈ mc2_fib (fun r => (P.1 r).1) x)
    (hmx : mc2_key k c₀ = mc2_maxKey k (fun r => (P.1 r).1) x) :
    ∃ Q : mc2_Packed k m qs,
      (∀ r, (Q.1 r).1 = mc2_doSplit (fun r => (P.1 r).1) hc₀ hmx r) ∧
      (mc2_wtSum fun r => (Q.1 r).1).support.card =
        (mc2_wtSum fun r => (P.1 r).1).support.card + 1 ∧
      mc2_canMerge k (fun r => (Q.1 r).1) x ∧
      ∀ y, x < y → ¬ mc2_active k (fun r => (Q.1 r).1) y := by
  let F := fun r => (P.1 r).1
  let s := (mc2_wtSum F).support.card
  have hfs := (mc2_packed_iff hk F).1 P.2
  have hxs : x < s := (hfs x).1 ⟨c₀, hc₀⟩
  let G := mc2_doSplit F hc₀ hmx
  have hfg := mc2_doSplit_fib F hc₀ hmx
  have hene : ((mc2_fib F x).erase c₀).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hc₀]; omega)
  have hgs : ∀ z, (mc2_fib G z).Nonempty ↔ z < s + 1 := fun z => by
    rw [hfg z]; split_ifs with h1 h2 h3
    · rw [hfs]; omega
    · simp only [hene, true_iff]; omega
    · simp only [Finset.singleton_nonempty, true_iff]; omega
    · rw [hfs]; omega
  have ⟨hgp, hsc, hsk⟩ := mc2_packed_of_range hk G hgs
  let Q : mc2_Packed k m qs := ⟨fun r => ⟨G r, fun i j hij => by
    have hlt : F r i j < s := (hfs _).1 ⟨⟨r, (i, j)⟩,
      Finset.mem_filter.2
        ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, (YoungDiagram.mem_cells _).2 hij⟩, rfl⟩⟩
    have he : G r i j = if x < F r i j then F r i j + 1
      else @ite _ ((⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) = c₀) (Classical.propDecidable _)
        (x + 1) (F r i j) := rfl
    rw [he]; have : s + 1 ≤ k := hsk; split_ifs <;> omega⟩, hgp⟩
  have hfx : mc2_fib G x = (mc2_fib F x).erase c₀ := by
    rw [hfg x, if_neg (lt_irrefl x), if_pos rfl]
  have hf1 : mc2_fib G (x + 1) = {c₀} := by
    rw [hfg (x + 1), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hgm : mc2_canMerge k G x := by
    refine ⟨hfx ▸ hene, by rw [hf1, Finset.card_singleton], ?_⟩
    simp only [mc2_maxKey, hfx, hf1, Finset.sup_singleton]
    rcases Finset.exists_mem_eq_sup _ hene (mc2_key k) with ⟨d, hd, hde⟩
    rw [hde]
    have ⟨hne, hdf⟩ := Finset.mem_erase.1 hd
    exact lt_of_le_of_ne (hmx.symm ▸ Finset.le_sup hdf) fun e => hne (mc2_key_inj hk F hdf hc₀ e)
  refine ⟨Q, fun _ => rfl, hsc, hgm, fun y hy ha => ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hy) with rfl | hgt
  · have hf2 : mc2_fib G (x + 2) = mc2_fib F (x + 1) := by
      rw [hfg (x + 2), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    rcases ha with ⟨_, hc1, hlt⟩ | hge2
    · rw [hf2] at hc1
      unfold mc2_maxKey at hlt; rw [hf1, hf2, Finset.sup_singleton, hmx] at hlt
      exact hnm ⟨⟨c₀, hc₀⟩, hc1, hlt⟩
    · rw [hf1, Finset.card_singleton] at hge2; omega
  · have e1 : mc2_fib G y = mc2_fib F (y - 1) := by
      rw [hfg y, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e2 : mc2_fib G (y + 1) = mc2_fib F (y - 1 + 1) := by
      rw [hfg (y + 1), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show y + 1 - 1 = y - 1 + 1 by omega]
    exact htop (y - 1) (by omega)
      (by change mc2_active k G y at ha
          simpa only [mc2_active, mc2_canMerge, mc2_maxKey, e1, e2] using ha)

private lemma mc2_packed_cancel {k m : ℕ} {qs : Fin m → YoungDiagram}
    (hk : ∑ r : Fin m, (qs r).cells.card = k) :
    (let ft : Fintype (mc2_Packed k m qs) := Fintype.ofFinite _
    @Finset.sum _ _ _ (@Finset.univ _ ft)
      (fun P => (-1 : ℤ) ^ (k - (mc2_wtSum fun r => (P.1 r).1).support.card)) =
    @Finset.sum _ _ _ (@Finset.filter _ (fun P =>
        ∀ x, ¬ mc2_active k (fun r => (P.1 r).1) x) (fun _ => Classical.propDecidable _)
        (@Finset.univ _ ft))
      (fun P => (-1 : ℤ) ^ (k - (mc2_wtSum fun r => (P.1 r).1).support.card))) := by
  intro ft
  classical
  let A : mc2_Packed k m qs → Finset ℕ := fun P =>
    (Finset.range k).filter (mc2_active k fun r => (P.1 r).1)
  have hmemA : ∀ (P : mc2_Packed k m qs) x, x ∈ A P ↔ mc2_active k (fun r => (P.1 r).1) x := by
    intro P x; simp only [A, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro ha
    rcases ha.elim And.left (fun h => Finset.card_pos.1 (by omega)) with ⟨c, hc⟩
    have ⟨hm, hv⟩ := Finset.mem_filter.1 hc
    exact hv ▸ (P.1 c.1).2 c.2.1 c.2.2 ((YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 hm).2)
  have htop : ∀ P (h : (A P).Nonempty) y, (A P).max' h < y →
      ¬ mc2_active k (fun r => (P.1 r).1) y :=
    fun P h y hy ha => not_lt_of_ge (Finset.le_max' (A P) y ((hmemA P y).2 ha)) hy
  have hmax_eq : ∀ P x, mc2_active k (fun r => (P.1 r).1) x →
      (∀ y, x < y → ¬ mc2_active k (fun r => (P.1 r).1) y) →
      ∃ h : (A P).Nonempty, (A P).max' h = x := fun P x hx ht =>
    ⟨⟨x, (hmemA P x).2 hx⟩, le_antisymm
      (Finset.max'_le _ _ _ fun y hy => not_lt.1 fun h => ht y h ((hmemA P y).1 hy))
      (Finset.le_max' _ x ((hmemA P x).2 hx))⟩
  have harg : ∀ (P : mc2_Packed k m qs) x, 2 ≤ (mc2_fib (fun r => (P.1 r).1) x).card →
      ∃ c, c ∈ mc2_fib (fun r => (P.1 r).1) x ∧
        mc2_key k c = mc2_maxKey k (fun r => (P.1 r).1) x := fun P x h2 => by
    have hne : (mc2_fib (fun r => (P.1 r).1) x).Nonempty := Finset.card_pos.1 (by omega)
    rcases Finset.exists_mem_eq_sup _ hne (mc2_key k) with ⟨c, hc, he⟩
    exact ⟨c, hc, he.symm⟩
  let invAt : ∀ (P : mc2_Packed k m qs) (x : ℕ), x ∈ A P →
      (∀ y, x < y → ¬ mc2_active k (fun r => (P.1 r).1) y) → mc2_Packed k m qs :=
    fun P x hx ht =>
      if hm : mc2_canMerge k (fun r => (P.1 r).1) x then
        Classical.choose (mc2_packed_merge_props hk P hm ht)
      else
        have hs : 2 ≤ (mc2_fib (fun r => (P.1 r).1) x).card := ((hmemA P x).1 hx).resolve_left hm
        Classical.choose (mc2_packed_split_props hk P hm hs ht
          (Classical.choose_spec (harg P x hs)).1 (Classical.choose_spec (harg P x hs)).2)
  let inv : mc2_Packed k m qs → mc2_Packed k m qs := fun P =>
    if h : (A P).Nonempty then invAt P ((A P).max' h) (Finset.max'_mem (A P) h) (htop P h) else P
  have hspec : ∀ P (h : (A P).Nonempty), inv (inv P) = P ∧ (A (inv P)).Nonempty ∧
      (-1 : ℤ) ^ (k - (mc2_wtSum fun r => (P.1 r).1).support.card) +
        (-1 : ℤ) ^ (k - (mc2_wtSum fun r => ((inv P).1 r).1).support.card) = 0 := by
    intro P h
    let x := (A P).max' h
    have hsk : ∀ R : mc2_Packed k m qs, (mc2_wtSum fun r => (R.1 r).1).support.card ≤ k :=
      fun R => (mc2_packed_of_range hk _ ((mc2_packed_iff hk _).1 R.2)).2.2
    by_cases hm : mc2_canMerge k (fun r => (P.1 r).1) x
    · have sp := Classical.choose_spec (mc2_packed_merge_props hk P hm (htop P h))
      have hQ : inv P = Classical.choose (mc2_packed_merge_props hk P hm (htop P h)) := by
        simp only [inv, invAt, dif_pos h, x, dif_pos hm]
      rw [← hQ] at sp
      rcases hmax_eq (inv P) x (Or.inr sp.2.2.2.1) sp.2.2.2.2.1 with ⟨h2, hmx2⟩
      have hinv2 : ∀ r, ((inv (inv P)).1 r).1 = mc2_doSplit (fun r => ((inv P).1 r).1)
          (Classical.choose_spec (harg (inv P) x sp.2.2.2.1)).1
          (Classical.choose_spec (harg (inv P) x sp.2.2.2.1)).2 r := fun r => by
        have hnm2 := sp.2.2.1
        have hbr : ∀ (x' : ℕ) (hx' : x' ∈ A (inv P))
            (ht' : ∀ y, x' < y → ¬ mc2_active k (fun r => ((inv P).1 r).1) y), x' = x →
            ((invAt (inv P) x' hx' ht').1 r).1 = mc2_doSplit (fun r => ((inv P).1 r).1)
              (Classical.choose_spec (harg (inv P) x sp.2.2.2.1)).1
              (Classical.choose_spec (harg (inv P) x sp.2.2.2.1)).2 r := by
          rintro _ hx' ht' rfl; dsimp only [invAt]; rw [dif_neg hnm2]
          let hs' := ((hmemA (inv P) x).1 hx').resolve_left hnm2
          exact (Classical.choose_spec (mc2_packed_split_props hk (inv P) hnm2 hs' ht'
            (Classical.choose_spec (harg (inv P) x hs')).1
            (Classical.choose_spec (harg (inv P) x hs')).2)).1 r
        dsimp only [inv]; rw [dif_pos h2]
        exact hbr _ (Finset.max'_mem _ h2) (htop (inv P) h2) hmx2
      rcases Finset.card_eq_one.1 hm.2.1 with ⟨c₁, hc₁⟩
      have ⟨c1in, c1mx⟩ := sp.2.2.2.2.2 c₁ (hc₁ ▸ Finset.mem_singleton_self c₁)
      have hcs := Classical.choose_spec (harg (inv P) x sp.2.2.2.1)
      have hce : Classical.choose (harg (inv P) x sp.2.2.2.1) = c₁ :=
        mc2_key_inj hk _ hcs.1 c1in (hcs.2.trans c1mx.symm)
      refine And.intro (Subtype.ext (funext fun r => Subtype.ext
        (SemistandardYoungTableau.ext fun i j => ?_))) (And.intro h2 ?_)
      · rw [hinv2 r]
        have hs1 : mc2_doSplit (fun r => ((inv P).1 r).1) hcs.1 hcs.2 r i j =
            if x < ((inv P).1 r).1 i j then ((inv P).1 r).1 i j + 1
            else @ite _ ((⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) = Classical.choose (harg (inv P) x sp.2.2.2.1))
              (Classical.propDecidable _) (x + 1) (((inv P).1 r).1 i j) := rfl
        have hm1 : mc2_doMerge (fun r => (P.1 r).1) hm r i j =
            if (P.1 r).1 i j ≤ x then (P.1 r).1 i j else (P.1 r).1 i j - 1 := rfl
        rw [hs1, sp.1 r, hm1, hce]
        by_cases hcc : (⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) = c₁
        · have c1m : c₁ ∈ mc2_fib (fun r => (P.1 r).1) (x + 1) :=
            hc₁ ▸ Finset.mem_singleton_self c₁
          have hv : (P.1 r).1 i j = x + 1 := by
            have e := (Finset.mem_filter.1 c1m).2; rw [← hcc] at e; exact e
          rw [hv, if_neg (Nat.not_le_of_gt (Nat.lt_succ_self x)), Nat.add_sub_cancel,
            if_neg (lt_irrefl x), if_pos hcc]
        · have hne1 : (P.1 r).1 i j ≠ x + 1 := fun hv => by
            have hij : (i, j) ∈ qs r := Classical.byContradiction fun hn => by
              rw [(P.1 r).1.zeros hn] at hv; omega
            have hf : (⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) ∈ mc2_fib (fun r => (P.1 r).1) (x + 1) :=
              Finset.mem_filter.2
                ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, (YoungDiagram.mem_cells _).2 hij⟩, hv⟩
            exact hcc (Finset.mem_singleton.1 (by rwa [hc₁] at hf))
          by_cases hle : (P.1 r).1 i j ≤ x
          · rw [if_pos hle, if_neg (not_lt.2 hle), if_neg hcc]
          · rw [if_neg hle, if_pos (by omega)]; omega
      · have := hsk P; have := sp.2.1
        rw [show k - (mc2_wtSum fun r => ((inv P).1 r).1).support.card =
          k - (mc2_wtSum fun r => (P.1 r).1).support.card + 1 by omega, pow_succ, mul_neg_one,
          add_neg_cancel]
    · have hs : 2 ≤ (mc2_fib (fun r => (P.1 r).1) x).card :=
        ((hmemA P x).1 (Finset.max'_mem (A P) h)).resolve_left hm
      have hcs := Classical.choose_spec (harg P x hs)
      have sp := Classical.choose_spec (mc2_packed_split_props hk P hm hs (htop P h) hcs.1 hcs.2)
      have hQ : inv P =
          Classical.choose (mc2_packed_split_props hk P hm hs (htop P h) hcs.1 hcs.2) := by
        simp only [inv, invAt, dif_pos h, x, dif_neg hm]
      rw [← hQ] at sp
      rcases hmax_eq (inv P) x (Or.inl sp.2.2.1) sp.2.2.2 with ⟨h2, hmx2⟩
      have hinv2 : ∀ r, ((inv (inv P)).1 r).1 =
          mc2_doMerge (fun r => ((inv P).1 r).1) sp.2.2.1 r := fun r => by
        have hm2 := sp.2.2.1
        have hbr : ∀ (x' : ℕ) (hx' : x' ∈ A (inv P))
            (ht' : ∀ y, x' < y → ¬ mc2_active k (fun r => ((inv P).1 r).1) y), x' = x →
            ((invAt (inv P) x' hx' ht').1 r).1 = mc2_doMerge (fun r => ((inv P).1 r).1) hm2 r := by
          rintro _ _ ht' rfl; dsimp only [invAt]; rw [dif_pos hm2]
          exact (Classical.choose_spec (mc2_packed_merge_props hk (inv P) hm2 ht')).1 r
        dsimp only [inv]; rw [dif_pos h2]
        exact hbr _ (Finset.max'_mem _ h2) (htop (inv P) h2) hmx2
      refine ⟨Subtype.ext (funext fun r => Subtype.ext
        (SemistandardYoungTableau.ext fun i j => ?_)), h2, ?_⟩
      · rw [hinv2 r]
        have hm1 : mc2_doMerge (fun r => ((inv P).1 r).1) sp.2.2.1 r i j =
            if ((inv P).1 r).1 i j ≤ x then ((inv P).1 r).1 i j else ((inv P).1 r).1 i j - 1 := rfl
        have hs1 : mc2_doSplit (fun r => (P.1 r).1) hcs.1 hcs.2 r i j =
            if x < (P.1 r).1 i j then (P.1 r).1 i j + 1
            else @ite _ ((⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) = Classical.choose (harg P x hs))
              (Classical.propDecidable _) (x + 1) ((P.1 r).1 i j) := rfl
        rw [hm1, sp.1 r, hs1]
        by_cases g1 : x < (P.1 r).1 i j
        · rw [if_pos g1, if_neg (by omega)]; omega
        · rw [if_neg g1]
          by_cases g2 : (⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) = Classical.choose (harg P x hs)
          · have hv : (P.1 r).1 i j = x := by
              have e := (Finset.mem_filter.1 hcs.1).2; rw [← g2] at e; exact e
            rw [if_pos g2, if_neg (by omega), hv]; omega
          · rw [if_neg g2, if_pos (not_lt.1 g1)]
      · have := hsk (inv P); have := sp.2.1
        rw [show k - (mc2_wtSum fun r => (P.1 r).1).support.card =
          k - (mc2_wtSum fun r => ((inv P).1 r).1).support.card + 1 by omega, pow_succ,
          mul_neg_one, neg_add_cancel]
  have ane : ∀ {P}, P ∈ (@Finset.univ _ ft).filter
      (fun P => ¬ ∀ x, ¬ mc2_active k (fun r => (P.1 r).1) x) → (A P).Nonempty := fun hP => by
    rcases not_forall.1 (Finset.mem_filter.1 hP).2 with ⟨x, hx⟩
    exact ⟨x, (hmemA _ x).2 (not_not.1 hx)⟩
  rw [← Finset.sum_filter_add_sum_filter_not (@Finset.univ _ ft)
    (fun P => ∀ x, ¬ mc2_active k (fun r => (P.1 r).1) x)]
  refine add_eq_left.2 (Finset.sum_involution (fun P _ => inv P)
    (fun P hP => (hspec P (ane hP)).2.2) (fun P hP _ he => ?_) (fun P hP => ?_)
    fun P hP => (hspec P (ane hP)).1)
  · have hz := (hspec P (ane hP)).2.2; rw [he, ← two_mul] at hz
    exact pow_ne_zero (k - (mc2_wtSum fun r => (P.1 r).1).support.card)
      (by omega : (-1 : ℤ) ≠ 0) (by omega)
  · rcases (hspec P (ane hP)).2.1 with ⟨y, hy⟩
    exact Finset.mem_filter.2 ⟨@Finset.mem_univ _ ft _, fun hall => hall y ((hmemA _ y).1 hy)⟩

private lemma mc2_packed_fixed_info {k m : ℕ} {qs : Fin m → YoungDiagram}
    (hk : ∑ r : Fin m, (qs r).cells.card = k) (P : mc2_Packed k m qs)
    (hna : ∀ x, ¬ mc2_active k (fun r => (P.1 r).1) x) :
    (∀ x < k, (mc2_fib (fun r => (P.1 r).1) x).card = 1) ∧
    (mc2_wtSum fun r => (P.1 r).1).support.card = k ∧
    ∀ c₁ ∈ mc2_cells m qs, ∀ c₂ ∈ mc2_cells m qs,
      (P.1 c₁.1).1 c₁.2.1 c₁.2.2 < (P.1 c₂.1).1 c₂.2.1 c₂.2.2 →
        mc2_key k c₂ ≤ mc2_key k c₁ := by
  let F := fun r => (P.1 r).1
  let s := (mc2_wtSum F).support.card
  have hfs := (mc2_packed_iff hk F).1 P.2
  have hc1 : ∀ x < s, (mc2_fib F x).card = 1 := fun x hx => by
    have := Finset.card_pos.2 ((hfs x).2 hx)
    have : ¬ 2 ≤ (mc2_fib F x).card := fun g => hna x (Or.inr g)
    omega
  have hsk : s = k := by
    have hs : ∑ x ∈ (mc2_wtSum F).support, mc2_wtSum F x = k := (mc2_wtSum_deg F).trans hk
    rw [P.2.2, Finset.sum_congr rfl fun x hx =>
      (mc2_wtSum_apply F x).trans (hc1 x (Finset.mem_range.1 hx))] at hs
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using hs
  have hanti : ∀ u v, u ≤ v → v < s → mc2_maxKey k F v ≤ mc2_maxKey k F u := fun u v huv hvs => by
    induction v with
    | zero => cases Nat.eq_zero_of_le_zero huv; exact le_rfl
    | succ v ih =>
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · exact le_trans (not_lt.1 fun g => hna v (Or.inl ⟨(hfs v).2 (le_of_lt hvs), hc1 _ hvs, g⟩))
          (ih (Nat.le_of_lt_succ hlt) (le_of_lt hvs))
  refine ⟨fun x hx => hc1 x (hsk.symm ▸ hx), hsk, fun c₁ m1 c₂ m2 hlt => ?_⟩
  have sing : ∀ c ∈ mc2_cells m qs, mc2_maxKey k F (F c.1 c.2.1 c.2.2) = mc2_key k c :=
    fun c mc => by
      have hf : c ∈ mc2_fib F (F c.1 c.2.1 c.2.2) := Finset.mem_filter.2 ⟨mc, rfl⟩
      rcases Finset.card_eq_one.1 (hc1 _ ((hfs _).1 ⟨c, hf⟩)) with ⟨d, hd⟩
      have hcd : c = d := Finset.mem_singleton.1 (by rwa [hd] at hf); rw [← hcd] at hd
      simp only [mc2_maxKey, hd, Finset.sup_singleton]
  rw [← sing c₁ m1, ← sing c₂ m2]
  exact hanti _ _ (le_of_lt hlt) ((hfs _).1 ⟨c₂, Finset.mem_filter.2 ⟨m2, rfl⟩⟩)

private lemma mc2_packed_fixed_eval {k m : ℕ} {qs : Fin m → YoungDiagram}
    (hk : ∑ r : Fin m, (qs r).cells.card = k) :
    (let ft : Fintype (mc2_Packed k m qs) := Fintype.ofFinite _
    @Finset.sum _ _ _ (@Finset.filter _ (fun P =>
        ∀ x, ¬ mc2_active k (fun r => (P.1 r).1) x) (fun _ => Classical.propDecidable _)
        (@Finset.univ _ ft))
      (fun P => (-1 : ℤ) ^ (k - (mc2_wtSum fun r => (P.1 r).1).support.card)) =
    if ∀ r : Fin m, (qs r).rowLen 0 ≤ 1 then 1 else 0) := by
  intro ft
  classical
  split_ifs with hthin
  · have hmq : ∀ r i j, (i, j) ∈ qs r ↔ j = 0 ∧ i < (qs r).cells.card := fun r i j => by
      have hce : (qs r).colLen 0 = (qs r).cells.card := by
        rw [cells_card_eq_sum_rowLen (qs r) le_rfl]
        have : ∀ a ∈ Finset.range ((qs r).colLen 0), (qs r).rowLen a = 1 := fun a ha => by
          have := (qs r).mem_iff_lt_rowLen.1 ((qs r).mem_iff_lt_colLen.2 (Finset.mem_range.1 ha))
          have := le_trans ((qs r).rowLen_anti 0 a (Nat.zero_le a)) (hthin r); omega
        rw [Finset.sum_congr rfl this]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      refine ⟨fun h => ?_, fun ⟨hj, hi⟩ => hj ▸ (qs r).mem_iff_lt_colLen.2 (hce.symm ▸ hi)⟩
      have hj0 : j = 0 := by
        have := (qs r).mem_iff_lt_rowLen.1 h
        have := le_trans ((qs r).rowLen_anti 0 i (Nat.zero_le i)) (hthin r); omega
      exact ⟨hj0, hce ▸ (qs r).mem_iff_lt_colLen.1 (hj0 ▸ h)⟩
    let off : Fin m → ℕ := fun r => (Finset.univ.filter (r < ·)).sum fun r' => (qs r').cells.card
    let F₀ : ∀ r : Fin m, SemistandardYoungTableau (qs r) := fun r =>
      ⟨fun i j => if (i, j) ∈ qs r then off r + i else 0,
        fun hj hc => by rw [if_pos ((qs r).up_left_mem le_rfl (le_of_lt hj) hc), if_pos hc],
        fun hi hc => by
          simp only [if_pos ((qs r).up_left_mem (le_of_lt hi) le_rfl hc), if_pos hc]; omega,
        fun hnc => if_neg hnc⟩
    have hlt_k : ∀ r i j, (i, j) ∈ qs r → F₀ r i j < k := fun r i j hij => by
      have ⟨_, hi⟩ := (hmq r i j).1 hij
      have hnr : r ∉ Finset.univ.filter (r < ·) := fun h => lt_irrefl r (Finset.mem_filter.1 h).2
      have hle : (qs r).cells.card + off r ≤ k := by
        rw [← hk, ← Finset.sum_insert (f := fun r' => (qs r').cells.card) hnr]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      change (if (i, j) ∈ qs r then off r + i else 0) < k; rw [if_pos hij]; omega
    have hord : ∀ c₁ ∈ mc2_cells m qs, ∀ c₂ ∈ mc2_cells m qs,
        (c₂.1 < c₁.1 ∨ c₁.1 = c₂.1 ∧ c₁.2.1 < c₂.2.1) →
          F₀ c₁.1 c₁.2.1 c₁.2.2 < F₀ c₂.1 c₂.2.1 c₂.2.2 :=
      fun ⟨r₁, i₁, j₁⟩ m1 ⟨r₂, i₂, j₂⟩ m2 h => by
        have q1 := (YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m1).2
        have q2 := (YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m2).2
        have := ((hmq r₁ i₁ j₁).1 q1).2
        change (if _ then off r₁ + i₁ else 0) < (if _ then off r₂ + i₂ else 0)
        rw [if_pos q1, if_pos q2]
        rcases h with hlt | ⟨he, hlt⟩
        · dsimp only at hlt
          have hnr : r₁ ∉ Finset.univ.filter (r₁ < ·) := fun g =>
            lt_irrefl r₁ (Finset.mem_filter.1 g).2
          have hst : (qs r₁).cells.card + off r₁ ≤ off r₂ := by
            rw [← Finset.sum_insert (f := fun r' => (qs r').cells.card) hnr]
            exact Finset.sum_le_sum_of_subset fun _ hr' => Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_insert.1 hr').elim (fun e => e ▸ hlt) fun g =>
                lt_trans hlt (Finset.mem_filter.1 g).2⟩
          omega
        · dsimp only at he hlt; subst he; omega
    have hinj : Set.InjOn (fun c : Σ _ : Fin m, ℕ × ℕ => F₀ c.1 c.2.1 c.2.2) (mc2_cells m qs) :=
      fun ⟨r₁, i₁, j₁⟩ m1 ⟨r₂, i₂, j₂⟩ m2 he => by
        cases ((hmq r₁ i₁ j₁).1 ((YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m1).2)).1
        cases ((hmq r₂ i₂ j₂).1 ((YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m2).2)).1
        dsimp only at he
        rcases lt_trichotomy r₁ r₂ with h | rfl | h
        · exact absurd he.symm (ne_of_lt (hord ⟨r₂, i₂, 0⟩ m2 ⟨r₁, i₁, 0⟩ m1 (Or.inl h)))
        · rcases lt_trichotomy i₁ i₂ with h | rfl | h
          · exact absurd he (ne_of_lt (hord ⟨r₁, i₁, 0⟩ m1 ⟨r₁, i₂, 0⟩ m2 (Or.inr ⟨rfl, h⟩)))
          · rfl
          · exact absurd he.symm (ne_of_lt (hord ⟨r₁, i₂, 0⟩ m2 ⟨r₁, i₁, 0⟩ m1 (Or.inr ⟨rfl, h⟩)))
        · exact absurd he (ne_of_lt (hord ⟨r₁, i₁, 0⟩ m1 ⟨r₂, i₂, 0⟩ m2 (Or.inl h)))
    have himg : (mc2_cells m qs).image (fun c => F₀ c.1 c.2.1 c.2.2) = Finset.range k :=
      Finset.eq_of_subset_of_card_le (fun _ hx => by
        rcases Finset.mem_image.1 hx with ⟨c, hc, rfl⟩
        exact Finset.mem_range.2
          (hlt_k c.1 c.2.1 c.2.2 ((YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 hc).2)))
        (by rw [Finset.card_range, Finset.card_image_of_injOn hinj, mc2_cells,
          Finset.card_sigma, hk])
    have hf0c : ∀ x < k, (mc2_fib F₀ x).card = 1 := fun x hx => by
      rcases Finset.mem_image.1 (himg.symm ▸ Finset.mem_range.2 hx) with ⟨c, hc, rfl⟩
      exact Finset.card_eq_one.2 ⟨c, Finset.ext fun d =>
        ⟨fun hd => Finset.mem_singleton.2 (hinj (Finset.mem_filter.1 hd).1 hc
          (Finset.mem_filter.1 hd).2),
          fun hd => by cases Finset.mem_singleton.1 hd; exact Finset.mem_filter.2 ⟨hc, rfl⟩⟩⟩
    have hf0s : ∀ x, (mc2_fib F₀ x).Nonempty ↔ x < k := fun x =>
      ⟨fun ⟨c, hc⟩ => (Finset.mem_filter.1 hc).2 ▸ hlt_k c.1 c.2.1 c.2.2
        ((YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 (Finset.mem_filter.1 hc).1).2),
        fun hx => Finset.card_pos.1 (hf0c x hx ▸ Nat.zero_lt_one)⟩
    have ⟨hp0, hs0, _⟩ := mc2_packed_of_range hk F₀ hf0s
    let P₀ : mc2_Packed k m qs := ⟨fun r => ⟨F₀ r, hlt_k r⟩, hp0⟩
    have hna0 : ∀ x, ¬ mc2_active k F₀ x := fun x ha => by
      rcases ha with ⟨⟨c₁, h1⟩, hc2, hlt⟩ | hge2
      · rcases Finset.card_eq_one.1 hc2 with ⟨c₂, h2⟩
        have ⟨m1, v1⟩ := Finset.mem_filter.1 h1
        have ⟨m2, v2⟩ := Finset.mem_filter.1 (h2 ▸ Finset.mem_singleton_self c₂)
        have e1 : mc2_fib F₀ x = {c₁} := by
          rcases Finset.card_eq_one.1 (hf0c x ((hf0s x).1 ⟨c₁, h1⟩)) with ⟨d, hd⟩
          have hcd : c₁ = d := Finset.mem_singleton.1 (by rwa [hd] at h1); rwa [← hcd] at hd
        simp only [mc2_maxKey, e1, h2, Finset.sup_singleton, mc2_key] at hlt
        have := ((hmq c₁.1 c₁.2.1 c₁.2.2).1
          ((YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m1).2)).1
        have := ((hmq c₂.1 c₂.2.1 c₂.2.2).1
          ((YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m2).2)).1
        have hr : c₁.1 < c₂.1 := Fin.lt_def.2 <| not_le.1 fun hge => by
          have := Nat.mul_le_mul_right (k + 1) hge; omega
        have := hord c₂ m2 c₁ m1 (Or.inl hr); omega
      · rw [hf0c x ((hf0s x).1 (Finset.card_pos.1 (by omega)))] at hge2; omega
    have hfeq : ((@Finset.univ _ ft).filter
        fun P => ∀ x, ¬ mc2_active k (fun r => (P.1 r).1) x) = {P₀} := by
      ext P; simp only [Finset.mem_filter, @Finset.mem_univ _ ft, true_and, Finset.mem_singleton]
      refine ⟨fun hna => ?_, fun e => e ▸ hna0⟩
      have ⟨hc1, _, hanti⟩ := mc2_packed_fixed_info hk P hna
      have hmono : ∀ c₁ ∈ mc2_cells m qs, ∀ c₂ ∈ mc2_cells m qs,
          F₀ c₁.1 c₁.2.1 c₁.2.2 < F₀ c₂.1 c₂.2.1 c₂.2.2 →
            (P.1 c₁.1).1 c₁.2.1 c₁.2.2 < (P.1 c₂.1).1 c₂.2.1 c₂.2.2 :=
        fun c₁ m1 c₂ m2 hlt => by
          have q1 := (YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m1).2
          have q2 := (YoungDiagram.mem_cells _).1 (Finset.mem_sigma.1 m2).2
          have j1 := ((hmq c₁.1 c₁.2.1 c₁.2.2).1 q1).1
          have j2 := ((hmq c₂.1 c₂.2.1 c₂.2.2).1 q2).1
          rcases lt_trichotomy c₁.1 c₂.1 with h | h | h
          · have := hord c₂ m2 c₁ m1 (Or.inl h); omega
          · rcases c₁ with ⟨r₁, i₁, b₁⟩; rcases c₂ with ⟨r₂, i₂, b₂⟩
            dsimp only at h j1 j2; subst h; subst j1; subst j2
            rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
            · exact (P.1 r₁).1.col_strict hi q2
            · exact (lt_irrefl _ hlt).elim
            · have := hord ⟨r₁, i₂, 0⟩ m2 ⟨r₁, i₁, 0⟩ m1 (Or.inr ⟨rfl, hi⟩); omega
          · rcases lt_trichotomy ((P.1 c₁.1).1 c₁.2.1 c₁.2.2) ((P.1 c₂.1).1 c₂.2.1 c₂.2.2)
              with hp | hp | hp
            · exact hp
            · rcases Finset.card_eq_one.1 (hc1 _ ((P.1 c₁.1).2 _ _ q1)) with ⟨_, hd⟩
              have m1' : c₁ ∈ mc2_fib (fun r => (P.1 r).1) ((P.1 c₁.1).1 c₁.2.1 c₁.2.2) :=
                Finset.mem_filter.2 ⟨m1, rfl⟩
              have m2' : c₂ ∈ mc2_fib (fun r => (P.1 r).1) ((P.1 c₁.1).1 c₁.2.1 c₁.2.2) :=
                Finset.mem_filter.2 ⟨m2, hp.symm⟩
              rw [hd] at m1' m2'
              have e1 := Finset.mem_singleton.1 m1'; have e2 := Finset.mem_singleton.1 m2'
              rw [e1, ← e2] at h; exact (lt_irrefl _ h).elim
            · have hle := hanti c₂ m2 c₁ m1 hp
              simp only [mc2_key, j1, j2, add_zero] at hle
              have := Nat.mul_le_mul_right (k + 1) (Nat.succ_le_of_lt (Fin.lt_def.1 h))
              rw [Nat.add_one_mul] at this; omega
      have hcnt : ∀ (G : ∀ r, SemistandardYoungTableau (qs r)),
          (∀ x < k, (mc2_fib G x).card = 1) →
            ∀ c : Σ _ : Fin m, ℕ × ℕ, G c.1 c.2.1 c.2.2 < k →
          ((mc2_cells m qs).filter fun d => G d.1 d.2.1 d.2.2 < G c.1 c.2.1 c.2.2).card =
            G c.1 c.2.1 c.2.2 := fun G hg c hck => by
        rw [← Finset.card_range (G c.1 c.2.1 c.2.2)]
        refine Finset.card_bij (fun d _ => G d.1 d.2.1 d.2.2)
          (fun _ h => Finset.mem_range.2 (by
            have hl := (Finset.mem_filter.1 h).2; rwa [Finset.card_range] at hl))
          (fun d₁ h1 d₂ h2 he => by
            have ⟨m1, l1⟩ := Finset.mem_filter.1 h1; have ⟨m2, _⟩ := Finset.mem_filter.1 h2
            rw [Finset.card_range] at l1
            rcases Finset.card_eq_one.1 (hg _ (lt_trans l1 hck)) with ⟨_, he'⟩
            have f1 : d₁ ∈ mc2_fib G (G d₁.1 d₁.2.1 d₁.2.2) := Finset.mem_filter.2 ⟨m1, rfl⟩
            have f2 : d₂ ∈ mc2_fib G (G d₁.1 d₁.2.1 d₁.2.2) := Finset.mem_filter.2 ⟨m2, he.symm⟩
            rw [he'] at f1 f2
            exact (Finset.mem_singleton.1 f1).trans (Finset.mem_singleton.1 f2).symm)
          fun x hx => by
            have h1 := hg x (lt_trans (Finset.mem_range.1 hx) hck)
            rcases Finset.card_pos.1 (by omega : 0 < (mc2_fib G x).card) with ⟨d, hd⟩
            have ⟨md, vd⟩ := Finset.mem_filter.1 hd
            exact ⟨d, Finset.mem_filter.2 ⟨md, by
              rw [Finset.card_range, vd]; exact Finset.mem_range.1 hx⟩, vd⟩
      refine Subtype.ext (funext fun r => Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_))
      by_cases hij : (i, j) ∈ qs r
      · have mc : (⟨r, (i, j)⟩ : Σ _, ℕ × ℕ) ∈ mc2_cells m qs :=
          Finset.mem_sigma.2 ⟨Finset.mem_univ _, (YoungDiagram.mem_cells _).2 hij⟩
        refine (hcnt (fun r => (P.1 r).1) hc1 ⟨r, (i, j)⟩ ((P.1 r).2 i j hij)).symm.trans
          ((congrArg Finset.card ?_).trans (hcnt F₀ hf0c ⟨r, (i, j)⟩ (hlt_k r i j hij)))
        ext d; simp only [Finset.mem_filter]
        refine and_congr_right fun md => ⟨fun hp => not_le.1 fun hge => ?_, hmono d md _ mc⟩
        rcases eq_or_lt_of_le hge with he | hgt
        · have hde := hinj md mc he.symm; subst hde; exact lt_irrefl _ hp
        · exact not_lt_of_ge (le_of_lt (hmono _ mc d md hgt)) hp
      · rw [(P.1 r).1.zeros hij, (F₀ r).zeros hij]
    rw [hfeq, Finset.sum_singleton]
    change (-1 : ℤ) ^ (k - (mc2_wtSum F₀).support.card) = 1
    rw [hs0, Nat.sub_self, pow_zero]
  · refine Finset.sum_eq_zero fun P hP => False.elim ?_
    have ⟨hc1, _, hanti⟩ := mc2_packed_fixed_info hk P (Finset.mem_filter.1 hP).2
    rcases not_forall.1 hthin with ⟨r, hr⟩
    have q0 : (0, 0) ∈ qs r := (qs r).mem_iff_lt_rowLen.2 (by omega)
    have q1 : (0, 1) ∈ qs r := (qs r).mem_iff_lt_rowLen.2 (by omega)
    have m0 : (⟨r, (0, 0)⟩ : Σ _, ℕ × ℕ) ∈ mc2_cells m qs :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, (YoungDiagram.mem_cells _).2 q0⟩
    have m1 : (⟨r, (0, 1)⟩ : Σ _, ℕ × ℕ) ∈ mc2_cells m qs :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, (YoungDiagram.mem_cells _).2 q1⟩
    rcases eq_or_lt_of_le ((P.1 r).1.row_weak Nat.zero_lt_one q1) with he | hlt
    · rcases Finset.card_eq_one.1 (hc1 _ ((P.1 r).2 0 0 q0)) with ⟨_, hd⟩
      have f0 : (⟨r, (0, 0)⟩ : Σ _, ℕ × ℕ) ∈ mc2_fib (fun r => (P.1 r).1) ((P.1 r).1 0 0) :=
        Finset.mem_filter.2 ⟨m0, rfl⟩
      have f1 : (⟨r, (0, 1)⟩ : Σ _, ℕ × ℕ) ∈ mc2_fib (fun r => (P.1 r).1) ((P.1 r).1 0 0) :=
        Finset.mem_filter.2 ⟨m1, he.symm⟩
      rw [hd] at f0 f1
      have e0 := Finset.mem_singleton.1 f0; have e1 := Finset.mem_singleton.1 f1
      have := e0.trans e1.symm; simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at this; omega
    · have := hanti _ m0 _ m1 hlt; simp only [mc2_key] at this; omega

private lemma mc2_erFunc_schur_prod (k : ℕ) {m : ℕ} (qs : Fin m → YoungDiagram) :
    mc2_erFunc k (∏ r : Fin m, schurPoly k (qs r)) =
      if (∀ r : Fin m, (qs r).rowLen 0 ≤ 1) ∧ ∑ r : Fin m, (qs r).cells.card = k
      then 1 else 0 := by
  classical
  rw [mc2_schur_prod_sum k qs, mc2_erFunc_sum]
  have hmon : ∀ w : ℕ →₀ ℕ, mc2_erFunc k (MvPolynomial.monomial w 1) =
      if mc2_isPacked k w then (-1 : ℤ) ^ (k - w.support.card) else 0 := fun w => by
    rw [mc2_erFunc_of_sup k _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]
    split_ifs <;> [exact mul_one _; rfl]
  simp_rw [hmon]
  by_cases hk : ∑ r : Fin m, (qs r).cells.card = k
  · simp only [hk, and_true, ← Finset.sum_filter]
    rw [← mc2_packed_fixed_eval hk, ← mc2_packed_cancel hk]
    let ftp : Fintype (∀ r, BoundedSSYT k (qs r)) := Fintype.ofFinite _
    let fts : Fintype (mc2_Packed k m qs) := Fintype.ofFinite _
    exact Finset.sum_bij (fun F hF => (⟨F, (Finset.mem_filter.1 hF).2⟩ : mc2_Packed k m qs))
      (fun _ _ => @Finset.mem_univ _ fts _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun P _ => ⟨P.1, Finset.mem_filter.2 ⟨@Finset.mem_univ _ ftp _, P.2⟩, rfl⟩) fun _ _ => rfl
  · rw [if_neg fun h => hk h.2]
    exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hk ((mc2_wtSum_deg _).symm.trans h.1)

/-- For every reading mode, `n ≥ 1`, empty-`n`-core shape `lam` with `n`-quotient `quot`, and `k`,
the single-column Yamanouchi count `yamanouchiCard mode n lam (rectDiagram k 1)` equals `1` if each
`quot r` has at most one column and `∑ r, |quot r| = k` (else `0`), matching
`c (rectDiagram k 1)`. -/
theorem yamanouchi_single_col_eq (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot) (k : ℕ) :
    yamanouchiCard mode n lam (rectDiagram k 1) =
      (if (∀ r : Fin n, (quot r).rowLen 0 ≤ 1) ∧ ∑ r : Fin n, (quot r).cells.card = k
        then 1 else 0) ∧
    ∀ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c →
      yamanouchiCard mode n lam (rectDiagram k 1) = c (rectDiagram k 1) := by
  classical
  have hyc := mc2_col_yam_card mode hn lam quot hcore hq k
  refine ⟨hyc, fun c hc => hyc.trans ?_⟩
  have h1 : ∀ nu : YoungDiagram, mc2_erFunc k (schurPoly k nu) =
      if nu = rectDiagram k 1 then 1 else 0 := fun nu => by
    have h := mc2_erFunc_schur_prod k (fun _ : Fin 1 => nu)
    simp only [Fintype.prod_unique, Fin.forall_fin_one, Fintype.sum_unique] at h
    refine h.trans (if_congr ⟨fun ⟨hr, hck⟩ => ?_, fun e => ?_⟩ rfl rfl)
    · have hcl : nu.colLen 0 = k := by
        rw [cells_card_eq_sum_rowLen nu le_rfl] at hck
        have : ∀ i ∈ Finset.range (nu.colLen 0), nu.rowLen i = 1 := fun i hi => by
          have := nu.mem_iff_lt_rowLen.1 (nu.mem_iff_lt_colLen.2 (Finset.mem_range.1 hi))
          have := le_trans (nu.rowLen_anti 0 i (Nat.zero_le i)) hr; omega
        rw [Finset.sum_congr rfl this] at hck
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hck
        exact hck
      refine ext_rowLen fun i => ?_
      rw [rowLen_rectDiagram]; split_ifs with hi
      · have := nu.mem_iff_lt_rowLen.1 (nu.mem_iff_lt_colLen.2 (hcl.symm ▸ hi))
        have := le_trans (nu.rowLen_anti 0 i (Nat.zero_le i)) hr; omega
      · exact colLen_zero_le_iff.1 (le_of_eq hcl) i (not_lt.1 hi)
    · subst e; exact ⟨by rw [rowLen_rectDiagram]; split_ifs <;> omega,
        by rw [card_rectDiagram, mul_one]⟩
  have hf := expansion_finite_support hc
  have hl := mc2_erFunc_schur_prod k quot
  rw [hc k, finsum_eq_sum_of_support_subset _ (s := insert (rectDiagram k 1) hf.toFinset)
    fun _ h => Finset.mem_insert_of_mem (hf.mem_toFinset.2 fun hz =>
      h (by simp only [hz, Nat.cast_zero, zero_mul])), mc2_erFunc_sum] at hl
  have htm : ∀ nu : YoungDiagram,
      mc2_erFunc k ((c nu : MvPolynomial ℕ ℤ) * schurPoly k nu) =
        if nu = rectDiagram k 1 then (c nu : ℤ) else 0 := fun nu => by
    change mc2_erFunc k (MvPolynomial.C (c nu : ℤ) * schurPoly k nu) = _
    rw [mc2_erFunc_C_mul, h1 nu]; split_ifs <;> simp only [mul_one, mul_zero]
  simp_rw [htm] at hl
  rw [Finset.sum_eq_single (rectDiagram k 1) (fun _ _ h => if_neg h)
    (fun h => (h (Finset.mem_insert_self _ _)).elim), if_pos rfl] at hl
  split_ifs at hl ⊢ <;> omega

/-- For every reading mode, `n ≥ 1`, empty-`n`-core `lam` with `|lam| ≤ 3 * n` and `n`-quotient
`quot`, Schur expansion `c`, and partition `gamma`, `yamanouchiCard mode n lam gamma = c gamma`. -/
theorem yamanouchi_le_three_ribbons_eq (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot) (hcard : lam.cells.card ≤ 3 * n)
    (c : YoungDiagram → ℕ) (hc : IsSchurProductExpansion quot c) (gamma : YoungDiagram) :
    yamanouchiCard mode n lam gamma = c gamma := by
  by_cases hle : gamma.cells.card ≤ 3
  · have hcl : gamma.colLen 0 ≤ 3 := le_trans (by
      rw [gamma.colLen_eq_card]
      exact Finset.card_le_card fun _ h =>
        (YoungDiagram.mem_cells _).2 (gamma.mem_col_iff.1 h).1) hle
    have hs := cells_card_eq_sum_rowLen gamma hcl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
    have a01 := gamma.rowLen_anti 0 1 (Nat.zero_le 1)
    have a12 := gamma.rowLen_anti 1 2 (by omega)
    have hz := colLen_zero_le_iff.1 hcl
    by_cases hr1 : gamma.rowLen 1 = 0
    · have he : gamma = rectDiagram 1 (gamma.rowLen 0) := ext_rowLen fun i => by
        rw [rowLen_rectDiagram]; cases i with
        | zero => simp only [Nat.zero_lt_one, ↓reduceIte]
        | succ i =>
          rw [if_neg (by omega)]
          exact Nat.eq_zero_of_le_zero (hr1 ▸ gamma.rowLen_anti 1 (i + 1) (Nat.le_add_left 1 i))
      exact he ▸ (yamanouchi_single_row_eq mode hn lam quot hcore hq _).2 c hc
    · by_cases hr0 : gamma.rowLen 0 ≤ 1
      · have r0 : gamma.rowLen 0 = 1 := by omega
        have r1 : gamma.rowLen 1 = 1 := by omega
        have r2 : gamma.rowLen 2 ≤ 1 := by omega
        have he : gamma = rectDiagram gamma.cells.card 1 := ext_rowLen fun i => by
          rw [rowLen_rectDiagram]
          rcases i with _ | _ | _ | i
          · rw [if_pos (by omega)]; exact r0
          · rw [if_pos (by omega)]; exact r1
          · have hce : gamma.cells.card = 2 + gamma.rowLen 2 := by rw [hs, r0, r1]
            by_cases h2 : gamma.rowLen 2 = 0
            · rw [hce, h2, if_neg (by omega)]
            · have he1 : gamma.rowLen 2 = 1 := by omega
              rw [hce, he1, if_pos (by omega)]
          · rw [hz (i + 3) (by omega), if_neg (by omega)]
        exact he ▸ (yamanouchi_single_col_eq mode hn lam quot hcore hq _).2 c hc
      · have r0 : gamma.rowLen 0 = 2 := by omega
        have r1 : gamma.rowLen 1 = 1 := by omega
        have r2 : gamma.rowLen 2 = 0 := by omega
        have he : gamma = twoRowDiagram 2 1 := ext_rowLen fun i => by
          rw [rowLen_twoRowDiagram (by omega)]
          rcases i with _ | _ | _ | i
          · exact r0
          · exact r1
          · rw [if_neg (by omega), if_neg (by omega)]; exact r2
          · rw [if_neg (by omega), if_neg (by omega)]; exact hz (i + 3) (by omega)
        exact he ▸ yamanouchi_submax_hook_eq mode hn (k := 3) (by omega) lam quot hcore hq c hc
  · have hqs : ∑ r : Fin n, (quot r).cells.card ≤ 3 := by
      have := (nakayama_abacus_core_quotient hn lam).2.2 quot hcore hq
      exact Nat.le_of_mul_le_mul_left (show n * ∑ r, (quot r).cells.card ≤ n * 3 by
        rw [Nat.mul_comm n 3]; omega) hn
    let N := gamma.colLen 0
    have hwd : ((diagramWeight gamma).sum fun _ e => e) = gamma.cells.card := by
      rw [Finsupp.sum_of_support_subset _ (s := Finset.range N) (fun a ha => Finset.mem_range.2 <|
        not_le.1 fun h => Finsupp.mem_support_iff.1 ha
          ((diagramWeight_apply gamma a).trans (colLen_zero_le_iff.1 le_rfl a h))) _ fun _ _ => rfl]
      simp_rw [diagramWeight_apply]; exact (cells_card_eq_sum_rowLen gamma le_rfl).symm
    have hcz : MvPolynomial.coeff (diagramWeight gamma) (∏ r, schurPoly N (quot r)) = 0 := by
      rw [mc2_schur_prod_sum N quot, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun F _ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg fun he => ?_]
      have := (mc2_wtSum_deg fun r => (F r).1).symm.trans
        (congrArg (fun w => w.sum fun _ e => e) he)
      omega
    have hrt : (Nat.card (RibbonTableau n lam gamma) : ℤ) = 0 := by
      rw [← mc2_coeff_ribbonGenPoly hn lam gamma (le_refl N),
        stanton_white_schur_product hn N lam quot hcore hq, hcz]
    have hks := hrt.symm.trans (mc2_kostka_sum hn hcore hq hc gamma)
    have hcg : c gamma = 0 := by
      classical
      by_contra hne
      have hf := expansion_finite_support hc
      rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) fun _ h =>
        hf.mem_toFinset.2 fun hz => h (by simp only [hz, Nat.cast_zero, zero_mul])] at hks
      rw [← Finset.add_sum_erase _ _ (hf.mem_toFinset.2 hne),
        coeff_schurPoly_self le_rfl, mul_one] at hks
      have hnn : (0 : ℤ) ≤ ∑ nu ∈ hf.toFinset.erase gamma,
          (c nu : ℤ) * MvPolynomial.coeff (diagramWeight gamma) (schurPoly (gamma.colLen 0) nu) :=
        Finset.sum_nonneg fun nu _ =>
          Int.mul_nonneg (Int.natCast_nonneg (c nu)) (coeff_schurPoly_nonneg (gamma.colLen 0) nu _)
      omega
    have _ : Finite (RibbonTableau n lam gamma) := mc2_ribbonTableau_finite hn lam gamma
    have hle' : yamanouchiCard mode n lam gamma ≤ Nat.card (RibbonTableau n lam gamma) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    omega
private def mc3_ins (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: l => if x < a then x :: a :: l else a :: mc3_ins x l

private lemma mc3_ins_ok {x : ℕ} {l : List ℕ} (hp : l.Pairwise (· < ·)) (hx : x ∉ l) :
    (mc3_ins x l).Pairwise (· < ·) ∧ ∀ y, y ∈ mc3_ins x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => exact ⟨List.pairwise_singleton _ _, fun _ => by
      simp only [mc3_ins, List.mem_singleton, List.not_mem_nil, or_false]⟩
  | cons a l ih =>
    obtain ⟨hal, hpl⟩ := List.pairwise_cons.1 hp
    obtain ⟨hp', hm'⟩ := ih hpl fun h => hx (List.mem_cons_of_mem _ h)
    dsimp only [mc3_ins]; split_ifs with h
    · exact ⟨List.pairwise_cons.2 ⟨fun y hy => (List.mem_cons.1 hy).elim (· ▸ h)
        fun g => lt_trans h (hal y g), hp⟩, fun _ => List.mem_cons⟩
    · have hg : a < x := lt_of_le_of_ne (not_lt.1 h) fun e => hx (e ▸ List.mem_cons_self)
      exact ⟨List.pairwise_cons.2 ⟨fun y hy => ((hm' y).1 hy).elim (· ▸ hg) (hal y), hp'⟩,
        fun _ => by simp only [List.mem_cons, hm', or_left_comm]⟩

private noncomputable def mc3_sort (B : Finset ℕ) :
    { l : List ℕ // l.Pairwise (· < ·) ∧ l.length = B.card ∧ ∀ x, x ∈ l ↔ x ∈ B } := by
  have h : ∃ l : List ℕ, l.Pairwise (· < ·) ∧ l.length = B.card ∧ ∀ x, x ∈ l ↔ x ∈ B := by
    induction B using Finset.induction_on with
    | empty => exact ⟨[], .nil, rfl, fun _ => by simp only [List.not_mem_nil, Finset.notMem_empty]⟩
    | insert x s hx ih =>
      rcases ih with ⟨l, hp, _, hm⟩; obtain ⟨hp', hm'⟩ := mc3_ins_ok hp (mt (hm x).1 hx)
      have h2 : ∀ y, y ∈ mc3_ins x l ↔ y ∈ insert x s := fun y => by
        rw [hm', hm, Finset.mem_insert]
      exact ⟨mc3_ins x l, hp', (List.toFinset_card_of_nodup (hp'.imp ne_of_lt)).symm.trans
        (congrArg Finset.card (Finset.ext fun y => by rw [List.mem_toFinset, h2])), h2⟩
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

private lemma mc3_pw_lt {l : List ℕ} (hp : l.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : l[i] < l[j] ↔ i < j :=
  ⟨fun h => not_le.1 fun g => (eq_or_lt_of_le g).elim (fun e => by subst e; exact lt_irrefl _ h)
    fun hl => lt_asymm h (List.pairwise_iff_getElem.1 hp j i hj hi hl),
    List.pairwise_iff_getElem.1 hp i j hi hj⟩

private def mc3_nd_eq {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) :
    Fin l.length ≃ { x // x ∈ l } where
  toFun s := ⟨l[s.1], List.getElem_mem s.2⟩
  invFun x := ⟨l.idxOf x.1, List.idxOf_lt_length_of_mem x.2⟩
  left_inv s := Fin.ext (h.idxOf_getElem s.1 s.2)
  right_inv x := Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem x.2))

private def mc3_mk (f : ℕ → ℕ) (ha : Antitone f) (K : ℕ) (hK : ∀ i, K ≤ i → f i = 0) :
    YoungDiagram :=
  ⟨(Finset.range K).biUnion fun i => (Finset.range (f i)).image (i, ·), by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hm
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq] at hm ⊢
    rcases hm with ⟨_, _, _, h2, rfl, rfl⟩
    have hj' : j₁ < f i₁ := lt_of_le_of_lt hj (lt_of_lt_of_le h2 (ha hi))
    exact ⟨i₁, not_le.1 fun h => Nat.not_lt_zero _ (hK i₁ h ▸ hj'), j₁, hj', rfl, rfl⟩⟩

private lemma mc3_mk_rl (f : ℕ → ℕ) (ha : Antitone f) (K : ℕ) (hK : ∀ i, K ≤ i → f i = 0) (i : ℕ) :
    (mc3_mk f ha K hK).rowLen i = f i := by
  have h : ∀ j, j < (mc3_mk f ha K hK).rowLen i ↔ j < f i := fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen]; change (i, j) ∈ (mc3_mk f ha K hK).cells ↔ j < f i
    simp only [mc3_mk, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, _, hj, e1, e2⟩ => e1 ▸ e2 ▸ hj,
      fun hj => ⟨i, not_le.1 fun g => Nat.not_lt_zero _ (hK i g ▸ hj), j, hj, rfl, rfl⟩⟩
  exact le_antisymm (not_lt.1 fun g => lt_irrefl _ ((h _).1 g))
    (not_lt.1 fun g => lt_irrefl _ ((h _).2 g))

private lemma mc3_mk_card (f : ℕ → ℕ) (ha : Antitone f) (K : ℕ) (hK : ∀ i, K ≤ i → f i = 0) :
    (mc3_mk f ha K hK).cells.card = ∑ i ∈ Finset.range K, f i := by
  rw [cells_card_eq_sum_rowLen _ (colLen_zero_le_iff.2 fun i hi =>
    (mc3_mk_rl f ha K hK i).trans (hK i hi))]
  exact Finset.sum_congr rfl fun i _ => mc3_mk_rl f ha K hK i

private lemma mc3_strip {a b : YoungDiagram} (h1 : ∀ i, a.rowLen i ≤ b.rowLen i)
    (h2 : ∀ i, b.rowLen (i + 1) ≤ a.rowLen i) : IsOrdinaryHorizStrip a b :=
  ⟨le_iff_rowLen_le.2 h1, h2⟩

private lemma mc3_pieri_fin (mu : YoungDiagram) (d : ℕ) :
    Finite { nu : YoungDiagram //
      IsOrdinaryHorizStrip mu nu ∧ nu.cells.card = mu.cells.card + d } := by
  refine Finite.of_injective (f := fun nu => (⟨nu.1.cells, Finset.mem_powerset.2 fun ⟨i, j⟩ hm =>
    ?_⟩ : { s // s ∈ (rectDiagram (mu.colLen 0 + 1) (mu.cells.card + d)).cells.powerset }))
    fun _ _ h => Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h))
  rw [YoungDiagram.mem_cells, mem_rectDiagram]; refine ⟨not_le.1 fun g => ?_, ?_⟩
  · have h1 := nu.2.1.2 (i - 1); have := YoungDiagram.mem_iff_lt_rowLen.1 hm
    rw [show i - 1 + 1 = i by omega, colLen_zero_le_iff.1 le_rfl (i - 1) (by omega)] at h1; omega
  · have hc := Finset.card_le_card (s := (Finset.range (j + 1)).image (i, ·)) (t := nu.1.cells)
      fun _ hx => by
        rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
        exact nu.1.up_left_mem le_rfl (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hm
    rw [Finset.card_image_of_injective _ fun _ _ e => congrArg Prod.snd e, Finset.card_range,
      nu.2.2] at hc; omega

private noncomputable def mc3_fset (P : YoungDiagram → Prop)
    (hf : Finite { a : YoungDiagram // P a }) : Finset YoungDiagram :=
  (@Finset.univ _ (@Fintype.ofFinite _ hf)).map ⟨Subtype.val, Subtype.val_injective⟩

private lemma mc3_mem_fset {P : YoungDiagram → Prop} {hf : Finite { a : YoungDiagram // P a }}
    {a : YoungDiagram} : a ∈ mc3_fset P hf ↔ P a := by
  let ft := @Fintype.ofFinite { x : YoungDiagram // P x } hf
  simp only [mc3_fset, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨_, h, _, e⟩ => e ▸ h, fun h => ⟨a, h, @Finset.mem_univ _ ft ⟨a, h⟩, rfl⟩⟩

private noncomputable def mc3_pSet (mu : YoungDiagram) (d : ℕ) : Finset YoungDiagram :=
  mc3_fset _ (mc3_pieri_fin mu d)

private lemma mc3_mem_pSet {mu nu : YoungDiagram} {d : ℕ} :
    nu ∈ mc3_pSet mu d ↔ IsOrdinaryHorizStrip mu nu ∧ nu.cells.card = mu.cells.card + d :=
  mc3_mem_fset

private noncomputable def mc3_subs (mu : YoungDiagram) : Finset YoungDiagram :=
  mc3_fset (IsOrdinaryHorizStrip · mu) (Finite.of_injective (f := fun a =>
    (⟨a.1.cells, Finset.mem_powerset.2 a.2.1⟩ : { s // s ∈ mu.cells.powerset }))
    fun _ _ h => Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h)))

private lemma mc3_mem_subs {a mu : YoungDiagram} : a ∈ mc3_subs mu ↔ IsOrdinaryHorizStrip a mu :=
  mc3_mem_fset

private def mc3_cut (N : ℕ) {mu : YoungDiagram} (T : SemistandardYoungTableau mu) : YoungDiagram :=
  ⟨mu.cells.filter fun p => T p.1 p.2 < N, by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨hi, hj⟩ hm
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hm ⊢
    exact ⟨mu.up_left_mem hi hj hm.1, lt_of_le_of_lt
      (le_trans (T.row_weak_of_le hj (mu.up_left_mem hi le_rfl hm.1)) (T.col_weak hi hm.1)) hm.2⟩⟩

private lemma mc3_cut_strip {N : ℕ} {mu : YoungDiagram} (T : BoundedSSYT (N + 1) mu) :
    IsOrdinaryHorizStrip (mc3_cut N T.1) mu :=
  ⟨Finset.filter_subset _ _, fun i => not_lt.1 fun g => by
    have hm : (i + 1, (mc3_cut N T.1).rowLen i) ∈ mu := YoungDiagram.mem_iff_lt_rowLen.2 g
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1 (show (i, _) ∈ mc3_cut N T.1 from
      Finset.mem_filter.2 ⟨mu.up_left_mem (Nat.le_succ i) le_rfl hm,
        lt_of_lt_of_le (T.1.col_strict (Nat.lt_succ_self i) hm) (Nat.le_of_lt_succ (T.2 _ _ hm))⟩))⟩

private def mc3_fibEq (N : ℕ) {a mu : YoungDiagram} (ha : IsOrdinaryHorizStrip a mu) :
    { T : BoundedSSYT (N + 1) mu // mc3_cut N T.1 = a } ≃ BoundedSSYT N a where
  toFun T := ⟨⟨fun i j => if (i, j) ∈ a then T.1.1 i j else 0,
    fun hj hm => by
      rw [if_pos (a.up_left_mem le_rfl (le_of_lt hj) hm), if_pos hm]
      exact T.1.1.row_weak hj (ha.1 hm),
    fun hi hm => by
      rw [if_pos (a.up_left_mem (le_of_lt hi) le_rfl hm), if_pos hm]
      exact T.1.1.col_strict hi (ha.1 hm),
    fun h => if_neg h⟩, fun i j hm => by
      change (if (i, j) ∈ a then T.1.1 i j else 0) < N; rw [if_pos hm]
      exact (Finset.mem_filter.1 (show (i, j) ∈ (mc3_cut N T.1.1).cells from T.2.symm ▸ hm)).2⟩
  invFun S := ⟨⟨⟨fun i j => if (i, j) ∈ a then S.1 i j else if (i, j) ∈ mu then N else 0,
    fun {i j₁ j₂} hj hm => by
      by_cases h2 : (i, j₂) ∈ a
      · rw [if_pos (a.up_left_mem le_rfl (le_of_lt hj) h2), if_pos h2]; exact S.1.row_weak hj h2
      · rw [if_neg h2, if_pos hm]; by_cases h1 : (i, j₁) ∈ a
        · rw [if_pos h1]; exact le_of_lt (S.2 i j₁ h1)
        · rw [if_neg h1, if_pos (mu.up_left_mem le_rfl (le_of_lt hj) hm)],
    fun {i₁ i₂ j} hi hm => by
      have h1 : (i₁, j) ∈ a := YoungDiagram.mem_iff_lt_rowLen.2 (lt_of_lt_of_le
        (YoungDiagram.mem_iff_lt_rowLen.1 hm) (le_trans (mu.rowLen_anti _ _ hi) (ha.2 i₁)))
      rw [if_pos h1]; by_cases h2 : (i₂, j) ∈ a
      · rw [if_pos h2]; exact S.1.col_strict hi h2
      · rw [if_neg h2, if_pos hm]; exact S.2 i₁ j h1,
    fun h => by rw [if_neg (mt (fun g => ha.1 g) h), if_neg h]⟩, fun i j hm => by
      change (if (i, j) ∈ a then S.1 i j else if (i, j) ∈ mu then N else 0) < N + 1
      split_ifs with h1
      · exact Nat.lt_succ_of_lt (S.2 i j h1)
      · exact Nat.lt_succ_self N⟩, YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => by
      change (i, j) ∈ mu.cells.filter (fun p =>
        (if p ∈ a then S.1 p.1 p.2 else if p ∈ mu then N else 0) < N) ↔ (i, j) ∈ a.cells
      simp only [Finset.mem_filter, YoungDiagram.mem_cells]
      exact ⟨fun ⟨hm, hl⟩ => not_imp_not.1 (fun hn => by rw [if_neg hn, if_pos hm] at hl; omega)
        (lt_irrefl N), fun h => ⟨ha.1 h, by rw [if_pos h]; exact S.2 i j h⟩⟩)⟩
  left_inv T := Subtype.ext (Subtype.ext (SemistandardYoungTableau.ext fun i j => by
    change (if (i, j) ∈ a then if (i, j) ∈ a then T.1.1 i j else 0
      else if (i, j) ∈ mu then N else 0) = T.1.1 i j
    split_ifs with h1 h2
    · rfl
    · exact le_antisymm (not_lt.1 fun g => h1 (T.2 ▸ Finset.mem_filter.2 ⟨h2, g⟩))
        (Nat.le_of_lt_succ (T.1.2 i j h2))
    · exact (T.1.1.zeros h2).symm))
  right_inv S := Subtype.ext (SemistandardYoungTableau.ext fun i j => by
    change (if (i, j) ∈ a then if (i, j) ∈ a then S.1 i j else if (i, j) ∈ mu then N else 0
      else 0) = S.1 i j
    split_ifs with h1
    · rfl
    · exact (S.1.zeros h1).symm)

private lemma mc3_schur_succ (N : ℕ) (mu : YoungDiagram) :
    schurPoly (N + 1) mu = ∑ a ∈ mc3_subs mu,
      schurPoly N a * (MvPolynomial.X N : MvPolynomial ℕ ℤ) ^ (mu.cells.card - a.cells.card) := by
  classical
  let ft : Fintype { T : SemistandardYoungTableau mu //
    ∀ i j, (i, j) ∈ mu → T i j < N + 1 } := Fintype.ofFinite (BoundedSSYT (N + 1) mu)
  unfold schurPoly; rw [@finsum_eq_sum_of_fintype _ _ _ ft,
    ← Finset.sum_fiberwise_of_maps_to (s := @Finset.univ _ ft) (t := mc3_subs mu)
      (g := fun T => mc3_cut N T.1) (fun T _ => mc3_mem_subs.2 (mc3_cut_strip T))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have has := mc3_mem_subs.1 ha; let ef := mc3_fibEq N has
  let fta : Fintype { S : SemistandardYoungTableau a //
    ∀ i j, (i, j) ∈ a → S i j < N } := Fintype.ofFinite (BoundedSSYT N a)
  rw [@finsum_eq_sum_of_fintype _ _ _ fta, Finset.sum_mul]
  refine Finset.sum_bij (fun T hT => ef ⟨T, (Finset.mem_filter.1 hT).2⟩)
    (fun _ _ => @Finset.mem_univ _ fta _) (fun _ _ _ _ he => congrArg Subtype.val (ef.injective he))
    (fun S _ => ⟨(ef.symm S).1, Finset.mem_filter.2 ⟨@Finset.mem_univ _ ft _, (ef.symm S).2⟩,
      ef.apply_symm_apply S⟩) fun T hT => ?_
  have hca := (Finset.mem_filter.1 hT).2; rw [← Finset.prod_sdiff has.1, mul_comm]; congr 1
  · exact Finset.prod_congr rfl fun p hp =>
      congrArg MvPolynomial.X (if_pos (show (p.1, p.2) ∈ a from hp)).symm
  · rw [Finset.prod_congr rfl fun p hp => congrArg MvPolynomial.X (by
      rcases Finset.mem_sdiff.1 hp with ⟨h1, h2⟩
      exact le_antisymm (Nat.le_of_lt_succ (T.2 p.1 p.2 h1))
        (not_lt.1 fun g => h2 (hca ▸ Finset.mem_filter.2 ⟨h1, g⟩))),
      Finset.prod_const, Finset.card_sdiff_of_subset has.1]

private lemma mc3_schur_row (N d : ℕ) :
    schurPoly (N + 1) (rectDiagram 1 d) = ∑ r ∈ Finset.range (d + 1),
      schurPoly N (rectDiagram 1 r) * (MvPolynomial.X N : MvPolynomial ℕ ℤ) ^ (d - r) := by
  classical
  have heq : mc3_subs (rectDiagram 1 d) = (Finset.range (d + 1)).image (rectDiagram 1) := by
    ext a; simp only [mc3_mem_subs, Finset.mem_image, Finset.mem_range]
    refine ⟨fun h => ⟨a.rowLen 0, Nat.lt_succ_of_le (by
      simpa only [rowLen_rectDiagram, zero_lt_one, ↓reduceIte] using le_iff_rowLen_le.1 h.1 0),
      (ext_rowLen fun i => ?_).symm⟩, fun ⟨r, hr, e⟩ => e ▸ mc3_strip (fun i => by
        simp only [rowLen_rectDiagram]; split_ifs <;> omega) fun i => by
        simp only [rowLen_rectDiagram, show ¬ i + 1 < 1 by omega, ↓reduceIte, Nat.zero_le]⟩
    rw [rowLen_rectDiagram]; rcases i with _ | i
    · rw [if_pos zero_lt_one]
    · have := le_iff_rowLen_le.1 h.1 (i + 1)
      simp only [rowLen_rectDiagram, show ¬ i + 1 < 1 by omega, ↓reduceIte] at this ⊢; omega
  rw [mc3_schur_succ, heq, Finset.sum_image fun _ _ _ _ h => by
    simpa only [rowLen_rectDiagram, zero_lt_one, ↓reduceIte] using congrArg (·.rowLen 0) h]
  exact Finset.sum_congr rfl fun _ _ => by simp only [card_rectDiagram, one_mul]

private lemma mc3_fsum (mu b : YoungDiagram) :
    let K := max (mu.colLen 0) (b.colLen 0)
    max (mu.rowLen 0) (b.rowLen 0) + ∑ i ∈ Finset.range K,
      (max (mu.rowLen (i + 1)) (b.rowLen (i + 1)) + min (mu.rowLen i) (b.rowLen i)) =
      mu.cells.card + b.cells.card := by
  intro K; have h1 := Finset.sum_range_succ' (fun i => max (mu.rowLen i) (b.rowLen i)) K
  rw [Finset.sum_range_succ, colLen_zero_le_iff.1 (le_max_left _ _) K le_rfl,
    colLen_zero_le_iff.1 (le_max_right _ _) K le_rfl, max_self, add_zero, add_comm] at h1
  rw [Finset.sum_add_distrib, ← add_assoc, ← h1, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun _ _ => max_add_min _ _, Finset.sum_add_distrib,
    ← cells_card_eq_sum_rowLen mu (le_max_left _ _),
    ← cells_card_eq_sum_rowLen b (le_max_right _ _)]

open scoped Classical in
private lemma mc3_fcard (mu b : YoungDiagram) (d : ℕ) :
    ((mc3_subs mu).filter fun a => IsOrdinaryHorizStrip a b ∧
      b.cells.card ≤ a.cells.card + d).card =
    ((mc3_pSet mu d).filter (IsOrdinaryHorizStrip b)).card := by
  let K := max (mu.colLen 0) (b.colLen 0)
  let L (i : ℕ) := max (mu.rowLen (i + 1)) (b.rowLen (i + 1))
  let U (i : ℕ) := min (mu.rowLen i) (b.rowLen i)
  have h0 : ∀ i, K ≤ i → L i = 0 ∧ U i = 0 := fun i hi => by
    have h1 := colLen_zero_le_iff.1 (show mu.colLen 0 ≤ K from le_max_left _ _)
    have h2 := colLen_zero_le_iff.1 (show b.colLen 0 ≤ K from le_max_right _ _)
    simp only [L, U, h1 i hi, h2 i hi, h1 (i + 1) (Nat.le_succ_of_le hi),
      h2 (i + 1) (Nat.le_succ_of_le hi), max_self, min_self, and_self]
  have hsum : max (mu.rowLen 0) (b.rowLen 0) + ∑ i ∈ Finset.range K, (L i + U i) =
      mu.cells.card + b.cells.card := mc3_fsum mu b
  have hsub : ∀ g : ℕ → ℕ, (∀ i, g i ≤ U i) → (∑ i ∈ Finset.range K, (L i + U i - g i)) +
      ∑ i ∈ Finset.range K, g i = ∑ i ∈ Finset.range K, (L i + U i) := fun g hg =>
    Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (le_add_left (hg i)))
  have hba : ∀ {a}, a ∈ (mc3_subs mu).filter (fun a => IsOrdinaryHorizStrip a b ∧
      b.cells.card ≤ a.cells.card + d) → ∀ i, L i ≤ a.rowLen i ∧ a.rowLen i ≤ U i := fun ha i => by
    obtain ⟨hm, hb, _⟩ := Finset.mem_filter.1 ha; obtain ⟨h1, h2⟩ := mc3_mem_subs.1 hm
    exact ⟨max_le (h2 i) (hb.2 i), le_min (le_iff_rowLen_le.1 h1 i) (le_iff_rowLen_le.1 hb.1 i)⟩
  have hbn : ∀ {nu}, nu ∈ (mc3_pSet mu d).filter (IsOrdinaryHorizStrip b) →
      max (mu.rowLen 0) (b.rowLen 0) ≤ nu.rowLen 0 ∧
      ∀ i, L i ≤ nu.rowLen (i + 1) ∧ nu.rowLen (i + 1) ≤ U i := fun hn => by
    obtain ⟨hp, hb⟩ := Finset.mem_filter.1 hn; obtain ⟨⟨h1, h2⟩, _⟩ := mc3_mem_pSet.1 hp
    exact ⟨max_le (le_iff_rowLen_le.1 h1 0) (le_iff_rowLen_le.1 hb.1 0), fun i =>
      ⟨max_le (le_iff_rowLen_le.1 h1 _) (le_iff_rowLen_le.1 hb.1 _), le_min (h2 i) (hb.2 i)⟩⟩
  have hnc : ∀ {nu}, nu ∈ (mc3_pSet mu d).filter (IsOrdinaryHorizStrip b) →
      (∑ i ∈ Finset.range K, (L i + U i - nu.rowLen (i + 1))) + (mu.cells.card + d) =
        nu.rowLen 0 + ∑ i ∈ Finset.range K, (L i + U i) := fun {nu} hn => by
    have hc := cells_card_eq_sum_rowLen nu (colLen_zero_le_iff.2 fun j hj => by
      rcases j with _ | i
      · exact False.elim (Nat.not_succ_le_zero K hj)
      · exact Nat.eq_zero_of_le_zero ((h0 i (Nat.le_of_succ_le_succ hj)).2 ▸ ((hbn hn).2 i).2))
    rw [Finset.sum_range_succ', (mc3_mem_pSet.1 (Finset.mem_filter.1 hn).1).2] at hc
    rw [← hsub (fun i => nu.rowLen (i + 1)) fun i => ((hbn hn).2 i).2, hc]; ac_rfl
  let f (a : YoungDiagram) : ℕ → ℕ
    | 0 => max (mu.rowLen 0) (b.rowLen 0) + (a.cells.card + d - b.cells.card)
    | i + 1 => L i + U i - a.rowLen i
  have hf0 : ∀ (a : YoungDiagram) j, K + 1 ≤ j → f a j = 0 := fun _ j hj => by
    rcases j with _ | i
    · exact False.elim (Nat.not_succ_le_zero K hj)
    · obtain ⟨e1, e2⟩ := h0 i (Nat.le_of_succ_le_succ hj); dsimp only [f]; omega
  refine Finset.card_bij'
    (fun a ha => mc3_mk (f a) (antitone_nat_of_succ_le fun j => by
      rcases j with _ | i
      · have := hba ha 0; have : U 0 ≤ max (mu.rowLen 0) (b.rowLen 0) := min_le_max
        dsimp only [f]; omega
      · have := hba ha i; have := hba ha (i + 1); have : U (i + 1) ≤ L i := min_le_max
        dsimp only [f]; omega) (K + 1) (hf0 a))
    (fun nu hn => mc3_mk (fun i => L i + U i - nu.rowLen (i + 1)) (antitone_nat_of_succ_le fun i =>
      by have := (hbn hn).2 i; have := (hbn hn).2 (i + 1); have : U (i + 1) ≤ L i := min_le_max
         omega) K fun i hi => by obtain ⟨_, _⟩ := h0 i hi; omega)
    (fun a ha => ?_) (fun nu hn => ?_)
    (fun a ha => ext_rowLen fun i => by simp only [mc3_mk_rl, f]; have := (hba ha i).2; omega)
    fun nu hn => ext_rowLen fun j => ?_
  · have hlo : ∀ j, max (mu.rowLen j) (b.rowLen j) ≤ f a j := fun j => by
      rcases j with _ | i
      · dsimp only [f]; omega
      · have := (hba ha i).2; change L i ≤ L i + U i - a.rowLen i; omega
    have hhi : ∀ i, f a (i + 1) ≤ U i := fun i => by have := (hba ha i).1; dsimp only [f]; omega
    have hs := hsub a.rowLen fun i => (hba ha i).2
    rw [← cells_card_eq_sum_rowLen a (colLen_zero_le_iff.2 fun i hi =>
      Nat.eq_zero_of_le_zero ((h0 i hi).2 ▸ (hba ha i).2))] at hs
    refine Finset.mem_filter.2 ⟨mc3_mem_pSet.2 ⟨mc3_strip
      (fun j => by rw [mc3_mk_rl]; exact le_trans (le_max_left _ _) (hlo j))
      (fun i => by rw [mc3_mk_rl]; exact le_trans (hhi i) (min_le_left _ _)), ?_⟩,
      mc3_strip (fun j => by rw [mc3_mk_rl]; exact le_trans (le_max_right _ _) (hlo j))
        fun i => by rw [mc3_mk_rl]; exact le_trans (hhi i) (min_le_right _ _)⟩
    rw [mc3_mk_card, Finset.sum_range_succ']; dsimp only [f]
    have := (Finset.mem_filter.1 ha).2.2; omega
  · have h1 : ∀ i, L i + U i - nu.rowLen (i + 1) ≤ U i := fun i => by have := (hbn hn).2 i; omega
    have h2 : ∀ i, L i ≤ L i + U i - nu.rowLen (i + 1) := fun i => by have := (hbn hn).2 i; omega
    refine Finset.mem_filter.2 ⟨mc3_mem_subs.2 (mc3_strip
      (fun i => by rw [mc3_mk_rl]; exact le_trans (h1 i) (min_le_left _ _))
      fun i => by rw [mc3_mk_rl]; exact le_trans (le_max_left _ _) (h2 i)),
      mc3_strip (fun i => by rw [mc3_mk_rl]; exact le_trans (h1 i) (min_le_right _ _))
        (fun i => by rw [mc3_mk_rl]; exact le_trans (le_max_right _ _) (h2 i)), ?_⟩
    rw [mc3_mk_card]; have := (hbn hn).1; have := hnc hn; omega
  · rcases j with _ | i
    · rw [mc3_mk_rl]; dsimp only [f]; rw [mc3_mk_card]; have := (hbn hn).1; have := hnc hn; omega
    · simp only [mc3_mk_rl, f]; have := ((hbn hn).2 i).2; omega

private lemma schurPoly_bot (N : ℕ) : schurPoly N ⊥ = 1 := by
  let ft : Fintype { T : SemistandardYoungTableau ⊥ //
    ∀ i j, (i, j) ∈ (⊥ : YoungDiagram) → T i j < N } := Fintype.ofFinite (BoundedSSYT N ⊥)
  let t₀ : BoundedSSYT N ⊥ :=
    ⟨.highestWeight ⊥, fun _ _ h => False.elim (YoungDiagram.notMem_bot _ h)⟩
  unfold schurPoly; rw [@finsum_eq_sum_of_fintype _ _ _ ft,
    Finset.sum_eq_single_of_mem (s := @Finset.univ _ ft) t₀ (@Finset.mem_univ _ ft t₀)
      fun t _ h => False.elim (h (Subtype.ext (SemistandardYoungTableau.ext fun i j =>
        t.1.zeros (YoungDiagram.notMem_bot (i, j)))))]
  exact Finset.prod_empty

open scoped Classical in
private lemma mc3_schur_zero (mu : YoungDiagram) :
    schurPoly 0 mu = if mu = ⊥ then 1 else 0 := by
  split_ifs with h
  · exact h ▸ schurPoly_bot 0
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 fun e => h (YoungDiagram.ext e)
    exact finsum_eq_zero_of_forall_eq_zero fun T : BoundedSSYT 0 mu =>
      False.elim (Nat.not_lt_zero _ (T.2 p.1 p.2 hp))

open scoped Classical in
private lemma mc3_pieri_sum (N : ℕ) (mu : YoungDiagram) (d : ℕ) :
    (∑ᶠ nu : YoungDiagram, (if IsOrdinaryHorizStrip mu nu ∧ nu.cells.card = mu.cells.card + d
      then (1 : MvPolynomial ℕ ℤ) else 0) * schurPoly N nu) =
      ∑ nu ∈ mc3_pSet mu d, schurPoly N nu := by
  exact (finsum_eq_sum_of_support_subset _ fun _ h => not_imp_not.1
    (fun g => by rw [Function.notMem_support, if_neg (mt mc3_mem_pSet.2 g), zero_mul]) h).trans
    (Finset.sum_congr rfl fun _ h => by rw [if_pos (mc3_mem_pSet.1 h), one_mul])

open scoped Classical in
private lemma pieri_schurPoly (N : ℕ) (mu : YoungDiagram) (d : ℕ) :
    schurPoly N mu * schurPoly N (rectDiagram 1 d) =
      ∑ᶠ nu : YoungDiagram,
        (if IsOrdinaryHorizStrip mu nu ∧ nu.cells.card = mu.cells.card + d
          then (1 : MvPolynomial ℕ ℤ) else 0) * schurPoly N nu := by
  rw [mc3_pieri_sum]
  induction N generalizing mu d with
  | zero =>
    have hrd : rectDiagram 1 d = ⊥ ↔ d = 0 :=
      ⟨fun h => by simpa only [card_rectDiagram, one_mul, YoungDiagram.cells_bot,
        Finset.card_empty] using congrArg (·.cells.card) h,
       fun h => YoungDiagram.ext (Finset.card_eq_zero.1 (by rw [card_rectDiagram, h, mul_zero]))⟩
    simp only [mc3_schur_zero, hrd]
    by_cases h : mu = ⊥ ∧ d = 0
    · rw [if_pos h.1, if_pos h.2, one_mul, Finset.sum_eq_single_of_mem ⊥ (mc3_mem_pSet.2
        ⟨mc3_strip (fun _ => by rw [h.1]) fun i => by
          rw [h.1]; exact (⊥ : YoungDiagram).rowLen_anti _ _ (Nat.le_succ i),
          by rw [h.1, h.2, add_zero]⟩) fun _ _ g => if_neg g, if_pos rfl]
    · symm; rw [show (if mu = ⊥ then (1 : MvPolynomial ℕ ℤ) else 0) * (if d = 0 then 1 else 0) = 0
        by by_cases hm : mu = ⊥
           · rw [if_neg fun hd => h ⟨hm, hd⟩, mul_zero]
           · rw [if_neg hm, zero_mul]]
      refine Finset.sum_eq_zero fun nu hnu => if_neg fun hn => h ?_
      have hc := (mc3_mem_pSet.1 hnu).2; rw [hn, YoungDiagram.cells_bot, Finset.card_empty] at hc
      exact ⟨YoungDiagram.ext (Finset.card_eq_zero.1 (by omega)), by omega⟩
  | succ N ih =>
    let x : MvPolynomial ℕ ℤ := MvPolynomial.X N
    let P := mc3_pSet mu d; let A := mc3_subs mu
    let B := P.biUnion mc3_subs ∪ A.biUnion fun a => (Finset.range (d + 1)).biUnion (mc3_pSet a)
    let g (b : YoungDiagram) := schurPoly N b * x ^ (mu.cells.card + d - b.cells.card)
    have hsw : ∀ (S : Finset YoungDiagram) (R : YoungDiagram → YoungDiagram → Prop)
        [∀ y b, Decidable (R y b)], (∑ y ∈ S, ∑ b ∈ B, if R y b then g b else 0) =
          ∑ b ∈ B, ((S.filter (R · b)).card : MvPolynomial ℕ ℤ) * g b := fun _ _ _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul])
    have hrhs : (∑ nu ∈ P, schurPoly (N + 1) nu) =
        ∑ b ∈ B, ((P.filter (IsOrdinaryHorizStrip b)).card : MvPolynomial ℕ ℤ) * g b := by
      rw [← hsw]; refine Finset.sum_congr rfl fun nu hnu => ?_
      rw [mc3_schur_succ, (mc3_mem_pSet.1 hnu).2, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr (Finset.ext fun b => by
        simp only [Finset.mem_filter, mc3_mem_subs, iff_and_self]
        exact fun hb => Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨nu, hnu, mc3_mem_subs.2 hb⟩)) fun _ _ => rfl
    refine Eq.trans ?_ ((Finset.sum_congr rfl fun b _ => by rw [← mc3_fcard]).trans hrhs.symm)
    rw [mc3_schur_succ, mc3_schur_row, Finset.sum_mul,
      ← hsw (mc3_subs mu) fun a b => IsOrdinaryHorizStrip a b ∧ b.cells.card ≤ a.cells.card + d]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hma := Finset.card_le_card (mc3_mem_subs.1 ha).1
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r hr => show
        schurPoly N a * x ^ (mu.cells.card - a.cells.card) *
          (schurPoly N (rectDiagram 1 r) * x ^ (d - r)) =
        ∑ b ∈ B, if IsOrdinaryHorizStrip a b ∧ b.cells.card = a.cells.card + r then g b else 0 by
      have := Finset.mem_range.1 hr
      have hm : schurPoly N a * x ^ (mu.cells.card - a.cells.card) *
          (schurPoly N (rectDiagram 1 r) * x ^ (d - r)) = schurPoly N a *
          schurPoly N (rectDiagram 1 r) * x ^ (mu.cells.card + d - (a.cells.card + r)) := by
        rw [show mu.cells.card + d - (a.cells.card + r) =
          (mu.cells.card - a.cells.card) + (d - r) by omega, pow_add]
        simp only [mul_assoc, mul_left_comm (x ^ (mu.cells.card - a.cells.card))]
      rw [hm, ih a r, Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr (Finset.ext fun b => by
        simp only [Finset.mem_filter, mc3_mem_pSet, iff_and_self]
        exact fun hb => Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨a, ha, Finset.mem_biUnion.2 ⟨r, hr, mc3_mem_pSet.2 hb⟩⟩))
        fun b hb => by dsimp only [g]; rw [(Finset.mem_filter.1 hb).2.2], Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : IsOrdinaryHorizStrip a b ∧ b.cells.card ≤ a.cells.card + d
    · have := Finset.card_le_card h.1.1
      rw [if_pos h, Finset.sum_eq_single_of_mem (b.cells.card - a.cells.card)
        (Finset.mem_range.2 (by omega)) fun _ _ g => if_neg fun e => g (by omega),
        if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h]; exact Finset.sum_eq_zero fun _ hr =>
        if_neg fun e => h ⟨e.1, by have := Finset.mem_range.1 hr; omega⟩

open scoped Classical in
private lemma pieri_step_expansion (S : Finset YoungDiagram) (c : YoungDiagram → ℕ) (d : ℕ) :
    ∃ (S' : Finset YoungDiagram) (c' : YoungDiagram → ℕ),
      (∀ nu ∉ S', c' nu = 0) ∧
      (∀ nu : YoungDiagram, c' nu =
        ∑ mu ∈ S, if IsOrdinaryHorizStrip mu nu ∧ nu.cells.card = mu.cells.card + d then c mu
          else 0) ∧
      (∀ N : ℕ, (∑ mu ∈ S, (c mu : MvPolynomial ℕ ℤ) * schurPoly N mu) *
          schurPoly N (rectDiagram 1 d) =
        ∑ nu ∈ S', (c' nu : MvPolynomial ℕ ℤ) * schurPoly N nu) := by
  let S' := S.biUnion (mc3_pSet · d)
  let c' (nu : YoungDiagram) :=
    ∑ mu ∈ S, if IsOrdinaryHorizStrip mu nu ∧ nu.cells.card = mu.cells.card + d then c mu else 0
  refine ⟨S', c', fun _ hn => Finset.sum_eq_zero fun mu hm => if_neg fun h =>
    hn (Finset.mem_biUnion.2 ⟨mu, hm, mc3_mem_pSet.2 h⟩), fun _ => rfl, fun N => ?_⟩
  rw [Finset.sum_mul, Finset.sum_congr rfl fun mu hm => show
      (c mu : MvPolynomial ℕ ℤ) * schurPoly N mu * schurPoly N (rectDiagram 1 d) = ∑ nu ∈ S',
      (if IsOrdinaryHorizStrip mu nu ∧ nu.cells.card = mu.cells.card + d
        then (c mu : MvPolynomial ℕ ℤ) else 0) * schurPoly N nu by
    rw [mul_assoc, pieri_schurPoly, mc3_pieri_sum, Finset.mul_sum,
      ← Finset.sum_subset (fun _ h => Finset.mem_biUnion.2 ⟨mu, hm, h⟩) fun _ _ hn => by
        rw [if_neg (mt mc3_mem_pSet.2 hn), zero_mul]]
    exact Finset.sum_congr rfl fun _ h => by rw [if_pos (mc3_mem_pSet.1 h)], Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [← Finset.sum_mul, c', Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

private lemma expansion_of_finset {n : ℕ} (quot : Fin n → YoungDiagram)
    (S : Finset YoungDiagram) (c : YoungDiagram → ℕ) (hsupp : ∀ nu ∉ S, c nu = 0)
    (heq : ∀ N : ℕ, ∏ r : Fin n, schurPoly N (quot r) =
      ∑ nu ∈ S, (c nu : MvPolynomial ℕ ℤ) * schurPoly N nu) :
    IsSchurProductExpansion quot c := fun N =>
  (heq N).trans (finsum_eq_sum_of_support_subset _ fun nu => not_imp_not.1 fun hn => by
    rw [Function.notMem_support, hsupp nu hn, Nat.cast_zero, zero_mul]).symm

open scoped Classical in
private lemma pieri_two_oneRow_expansion (a b : ℕ) :
    let S : Finset YoungDiagram :=
      (Finset.range (min a b + 1)).image (fun j => twoRowDiagram (a + b - j) j)
    let c : YoungDiagram → ℕ := fun nu => if nu ∈ S then 1 else 0
    (∀ nu : YoungDiagram,
      (IsOrdinaryHorizStrip (rectDiagram 1 a) nu ∧ nu.cells.card = a + b) ↔ nu ∈ S) ∧
    (∀ j₁ j₂ : ℕ, j₁ ≤ min a b → j₂ ≤ min a b →
      twoRowDiagram (a + b - j₁) j₁ = twoRowDiagram (a + b - j₂) j₂ → j₁ = j₂) ∧
    (∀ N : ℕ, schurPoly N (rectDiagram 1 a) * schurPoly N (rectDiagram 1 b) =
      ∑ nu ∈ S, (c nu : MvPolynomial ℕ ℤ) * schurPoly N nu) := by
  intro S c
  have hiff : ∀ nu, (IsOrdinaryHorizStrip (rectDiagram 1 a) nu ∧ nu.cells.card = a + b) ↔
      nu ∈ S := fun nu => ⟨fun ⟨hs, hc⟩ => by
    have hr2 : ∀ i, 2 ≤ i → nu.rowLen i = 0 := fun i hi => by
      have h := hs.2 (i - 1)
      rw [show i - 1 + 1 = i by omega, rowLen_rectDiagram, if_neg (by omega)] at h; omega
    have hsum := cells_card_eq_sum_rowLen nu (colLen_zero_le_iff.2 hr2)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
    have : a ≤ nu.rowLen 0 := by
      simpa only [rowLen_rectDiagram, zero_lt_one, ↓reduceIte] using le_iff_rowLen_le.1 hs.1 0
    have : nu.rowLen 1 ≤ a := by
      simpa only [rowLen_rectDiagram, zero_lt_one, ↓reduceIte] using hs.2 0
    refine Finset.mem_image.2 ⟨nu.rowLen 1, Finset.mem_range.2 (by omega),
      (ext_rowLen fun i => ?_).symm⟩
    rw [rowLen_twoRowDiagram (by omega)]; rcases i with _ | _ | i
    · simp only [↓reduceIte]; omega
    · rfl
    · exact hr2 (i + 2) (by omega), fun hm => by
    rcases Finset.mem_image.1 hm with ⟨j, hj, rfl⟩; have := Finset.mem_range.1 hj
    have hba : j ≤ a + b - j := by omega
    refine ⟨mc3_strip (fun i => by
      rw [rowLen_rectDiagram, rowLen_twoRowDiagram hba]; split_ifs <;> omega) fun i => ?_,
      by rw [card_twoRowDiagram hba]; omega⟩
    rw [rowLen_rectDiagram, rowLen_twoRowDiagram hba]; rcases i with _ | i
    · simp only [zero_add, one_ne_zero, zero_lt_one, ↓reduceIte]; omega
    · rw [if_neg (by omega), if_neg (by omega)]; exact Nat.zero_le _⟩
  refine ⟨hiff, fun j₁ j₂ _ _ he => by
    simpa only [rowLen_twoRowDiagram (show j₁ ≤ a + b - j₁ by omega),
      rowLen_twoRowDiagram (show j₂ ≤ a + b - j₂ by omega), one_ne_zero, ↓reduceIte] using
      congrArg (·.rowLen 1) he, fun N => ?_⟩
  rw [pieri_schurPoly, mc3_pieri_sum, show mc3_pSet (rectDiagram 1 a) b = S from Finset.ext fun _ =>
    by simp only [mc3_mem_pSet, card_rectDiagram, one_mul, hiff]]
  exact Finset.sum_congr rfl fun _ h => by simp only [c, if_pos h, Nat.cast_one, one_mul]

open scoped Classical in
private lemma three_oneRow_expansion (q₀ m : ℕ) (hq : m ≤ q₀) :
    ∃ c : YoungDiagram → ℕ,
      (∀ N : ℕ, schurPoly N (rectDiagram 1 q₀) * schurPoly N (rectDiagram 1 m) *
          schurPoly N (rectDiagram 1 m) =
        ∑ᶠ nu : YoungDiagram, (c nu : MvPolynomial ℕ ℤ) * schurPoly N nu) ∧
      (∀ nu : YoungDiagram, c nu =
        ((Finset.range (m + 1)).filter (fun j =>
          IsOrdinaryHorizStrip (twoRowDiagram (q₀ + m - j) j) nu ∧
          nu.cells.card = q₀ + m + m)).card) := by
  have hp := pieri_two_oneRow_expansion q₀ m
  let S₂ := (Finset.range (min q₀ m + 1)).image fun j => twoRowDiagram (q₀ + m - j) j
  rcases pieri_step_expansion S₂ (fun nu => if nu ∈ S₂ then 1 else 0) m with ⟨_, c, hs, hv, hm⟩
  refine ⟨c, fun N => by
    rw [hp.2.2 N, hm N]; exact (finsum_eq_sum_of_support_subset _ fun nu => not_imp_not.1
      fun hn => by rw [Function.notMem_support, hs nu hn, Nat.cast_zero, zero_mul]).symm,
    fun nu => ?_⟩
  rw [hv nu, Finset.sum_image fun _ h1 _ h2 =>
    hp.2.1 _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 h1))
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2)), Nat.min_eq_right hq, Finset.card_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  have hmj : twoRowDiagram (q₀ + m - j) j ∈ S₂ :=
    Finset.mem_image_of_mem _ (by rwa [Nat.min_eq_right hq])
  simp only [if_pos hmj, card_twoRowDiagram (show j ≤ q₀ + m - j by omega),
    show q₀ + m - j + j + m = q₀ + m + m by omega]

private lemma mc3_beta_sort (lam : YoungDiagram) (L : ℕ) :
    (mc3_sort (betaSetAt lam L)).1.reverse = List.ofFn fun i : Fin L => betaFun lam L i.1 := by
  obtain ⟨hp, _, hm⟩ := (mc3_sort (betaSetAt lam L)).2
  have h1 := List.pairwise_reverse.2 hp
  have h2 : (List.ofFn fun i : Fin L => betaFun lam L i.1).Pairwise (· > ·) :=
    List.pairwise_ofFn.2 fun _ j h => betaFun_strictAnti h j.2
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm b a) (h1.imp le_of_lt)
    (h2.imp le_of_lt) ((List.perm_ext_iff_of_nodup (h1.imp ne_of_gt) (h2.imp ne_of_gt)).2 fun _ =>
      ?_)
  rw [List.mem_reverse, hm, List.mem_ofFn]
  simp only [betaSetAt, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, e⟩, fun ⟨i, e⟩ => ⟨i.1, i.2, e⟩⟩

private lemma mc3_beta_inj {mu lam : YoungDiagram} {L : ℕ} (hmu : mu.colLen 0 ≤ L)
    (hlam : lam.colLen 0 ≤ L) (h : betaSetAt mu L = betaSetAt lam L) : mu = lam :=
  ext_rowLen fun i => by
    by_cases hi : i < L
    · have e := congrArg (·[i]?) ((mc3_beta_sort mu L).symm.trans (h ▸ mc3_beta_sort lam L))
      simp only [List.getElem?_ofFn, dif_pos hi, Option.some.injEq, betaFun] at e
      exact Nat.add_right_cancel e
    · rw [colLen_zero_le_iff.1 hmu i (not_lt.1 hi), colLen_zero_le_iff.1 hlam i (not_lt.1 hi)]

private lemma mc3_div_mod {n k r : ℕ} (hr : r < n) :
    (k * n + r) / n = k ∧ (k * n + r) % n = r :=
  ⟨by rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add],
    by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩

private lemma mc3_ma_eq {n k₁ k₂ : ℕ} {r₁ r₂ : Fin n} (h : k₁ * n + r₁.1 = k₂ * n + r₂.1) :
    r₁ = r₂ ∧ k₁ = k₂ :=
  ⟨Fin.ext (by simpa only [(mc3_div_mod r₁.2).2, (mc3_div_mod r₂.2).2] using congrArg (· % n) h),
    by simpa only [(mc3_div_mod r₁.2).1, (mc3_div_mod r₂.2).1] using congrArg (· / n) h⟩

private lemma mc3_ma_inj {n : ℕ} (f : Fin n → ℕ) :
    Function.Injective fun r : Fin n => f r * n + r.1 := fun _ _ h => (mc3_ma_eq h).1

private lemma mc3_lt_ma {n k₁ r₁ k₂ r₂ : ℕ} (h1 : r₁ < n) (h2 : r₂ < n) :
    k₁ * n + r₁ < k₂ * n + r₂ ↔ k₁ < k₂ ∨ k₁ = k₂ ∧ r₁ < r₂ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases lt_trichotomy k₁ k₂ with hl | rfl | hg
    · exact Or.inl hl
    · exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_right n (show k₂ + 1 ≤ k₁ from hg); rw [add_mul, one_mul] at this
      omega
  · rcases h with hl | ⟨rfl, _⟩
    · have := Nat.mul_le_mul_right n (show k₁ + 1 ≤ k₂ from hl); rw [add_mul, one_mul] at this
      omega
    · omega

private lemma singleRowState_diagram {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℕ) :
    ∃! lam : YoungDiagram,
      lam.colLen 0 ≤ n ∧
      betaSetAt lam n = Finset.univ.image (fun r : Fin n => u r * n + r.1) := by
  let B := Finset.univ.image fun r : Fin n => u r * n + r.1
  let bs := (mc3_sort B).1.reverse
  have hpw : bs.Pairwise (· > ·) := List.pairwise_reverse.2 (mc3_sort B).2.1
  have hl : bs.length = n := by
    rw [List.length_reverse, (mc3_sort B).2.2.1, Finset.card_image_of_injective _ (mc3_ma_inj u),
      Finset.card_fin]
  have hgt : ∀ i d (h : i + d < bs.length), bs[i + d] + d ≤ bs[i] := fun i d => by
    induction d with
    | zero => exact fun _ => le_rfl
    | succ d ih =>
      intro h; have := ih (by omega)
      have := List.pairwise_iff_getElem.1 hpw (i + d) (i + (d + 1)) (by omega) h (by omega); omega
  have hge : ∀ i (hi : i < bs.length), n - 1 - i ≤ bs[i] := fun i _ => by
    have := hgt i (n - 1 - i) (by omega); have := hn; omega
  let rl (i : ℕ) := if hi : i < bs.length then bs[i] - (n - 1 - i) else 0
  have ha : Antitone rl := antitone_nat_of_succ_le fun i => by
    dsimp only [rl]; by_cases h1 : i + 1 < bs.length
    · rw [dif_pos h1, dif_pos (Nat.lt_of_succ_lt h1)]; have := hgt i 1 h1; omega
    · rw [dif_neg h1]; exact Nat.zero_le _
  have hK : ∀ i, n ≤ i → rl i = 0 := fun _ hi => dif_neg (by omega)
  let lam := mc3_mk rl ha n hK
  have hc : lam.colLen 0 ≤ n :=
    colLen_zero_le_iff.2 fun i hi => (mc3_mk_rl _ _ _ _ i).trans (hK _ hi)
  have hb : betaSetAt lam n = B := Finset.ext fun x => by
    have hmb : x ∈ B ↔ x ∈ bs := by rw [List.mem_reverse, (mc3_sort B).2.2.2]
    simp only [lam, rl, betaSetAt, betaFun, Finset.mem_image, Finset.mem_range, mc3_mk_rl, hmb,
      List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hl.symm ▸ hi, by
        have hi' : i < bs.length := hl.symm ▸ hi; rw [dif_pos hi'] at e; have := hge i hi'; omega⟩,
      fun ⟨i, hi, e⟩ => ⟨i, hl ▸ hi, by rw [dif_pos hi]; have := hge i hi; omega⟩⟩
  exact ⟨lam, ⟨hc, hb⟩, fun _ ⟨hc', hb'⟩ => mc3_beta_inj hc' hc (hb'.trans hb.symm)⟩

private lemma singleRowState_core_quot {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℕ)
    {lam : YoungDiagram} (hcol : lam.colLen 0 ≤ n)
    (hbeta : betaSetAt lam n = Finset.univ.image (fun r : Fin n => u r * n + r.1)) :
    HasEmptyNCore n lam ∧
    IsNQuotient n lam (fun r => rectDiagram 1 (u r)) ∧
    lam.cells.card = (∑ r : Fin n, u r) * n := by
  have hrq : ∀ r : Fin n, runnerQuotAt n lam n r.1 = {u r} := fun r => Finset.ext fun q => by
    simp only [runnerQuotAt, hbeta, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨?_, fun e => ⟨_, ⟨⟨r, rfl⟩, (mc3_div_mod r.2).2⟩, e ▸ (mc3_div_mod r.2).1⟩⟩
    rintro ⟨_, ⟨⟨r', rfl⟩, hm⟩, rfl⟩
    cases Fin.ext ((mc3_div_mod r'.2).2.symm.trans hm); exact (mc3_div_mod r.2).1
  have hc1 : lam.colLen 0 ≤ 1 * n := (one_mul n).symm ▸ hcol
  have hco := (hasEmptyNCore_iff_runners_at hn lam hc1).2 fun r hr => by
    rw [one_mul, hrq ⟨r, hr⟩, Finset.card_singleton]
  have hqu : IsNQuotient n lam (fun r => rectDiagram 1 (u r)) :=
    (isNQuotient_iff_at hn lam _ hc1).2 fun r => by
      rw [one_mul, hrq r, Finset.card_singleton]
      exact ⟨by simp only [betaSetAt, Finset.range_one, Finset.image_singleton, betaFun,
        Nat.sub_self, add_zero, rowLen_rectDiagram, zero_lt_one, ↓reduceIte],
        by rw [colLen_rectDiagram]; split_ifs <;> omega⟩
  refine ⟨hco, hqu, ?_⟩
  have h := (nakayama_abacus_core_quotient hn lam).2.2 _ hco hqu
  simp only [card_rectDiagram, one_mul] at h; rw [h, mul_comm]

private lemma mc3_row_gt {d : YoungDiagram} {n i : ℕ} (hi : i < n) :
    i = ((betaSetAt d n).filter (betaFun d n i < ·)).card := by
  rw [show (betaSetAt d n).filter (betaFun d n i < ·) = (Finset.range i).image (betaFun d n) from
    Finset.ext fun _ => by
      simp only [betaSetAt, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨j, hj, e⟩, hl⟩ => ⟨j, not_le.1 fun g => not_lt.2 ((eq_or_lt_of_le g).elim
          (· ▸ le_rfl) fun h => le_of_lt (betaFun_strictAnti h hj)) (e ▸ hl), e⟩,
        fun ⟨j, hj, e⟩ => ⟨⟨j, lt_trans hj hi, e⟩, e ▸ betaFun_strictAnti hj hi⟩⟩,
    Finset.card_image_of_injOn fun _ h1 _ h2 e => not_imp_not.1 (fun g => (lt_or_gt_of_ne g).elim
      (fun h => ne_of_gt (betaFun_strictAnti h (lt_trans (Finset.mem_range.1 h2) hi)))
      fun h => ne_of_lt (betaFun_strictAnti h (lt_trans (Finset.mem_range.1 h1) hi))) e,
    Finset.card_range]

private lemma mc3_or_st {n : ℕ} (hn : 1 ≤ n) (u v : Fin n → ℕ) (huv : ∀ r, u r ≤ v r)
    (bs : List ℕ) (hpw : bs.Pairwise (· < ·))
    (hm : ∀ b, b ∈ bs ↔ u ⟨b % n, Nat.mod_lt b hn⟩ < b / n ∧ b / n ≤ v ⟨b % n, Nat.mod_lt b hn⟩) :
    ∃ st : ℕ → Fin n → ℕ, st 0 = u ∧ st bs.length = v ∧
      (∀ s (hs : s < bs.length) r k, k ≤ st s r ↔ k ≤ v r ∧ (k ≤ u r ∨ k * n + r.1 < bs[s])) ∧
      ∀ s (hs : s < bs.length), let r₀ : Fin n := ⟨bs[s] % n, Nat.mod_lt _ hn⟩
        st s r₀ = bs[s] / n - 1 ∧ st (s + 1) r₀ = bs[s] / n ∧
        ∀ r, r ≠ r₀ → st (s + 1) r = st s r := by
  let st (s : ℕ) (r : Fin n) := if hs : s < bs.length then
    min (v r) (max (u r) (if r.1 < bs[s] % n then bs[s] / n else bs[s] / n - 1)) else v r
  have hmk : ∀ (r : Fin n) {k}, u r < k → k ≤ v r → k * n + r.1 ∈ bs :=
    fun r {k} h1 h2 => (hm _).2 (by
    obtain ⟨hd, hmd⟩ := mc3_div_mod r.2
    rw [show (⟨(k * n + r.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = r from Fin.ext hmd, hd]
    exact ⟨h1, h2⟩)
  have hdm : ∀ x, x / n * n + x % n = x := fun x => by rw [mul_comm, Nat.div_add_mod]
  have hle : ∀ s (hs : s < bs.length) r k,
      k ≤ st s r ↔ k ≤ v r ∧ (k ≤ u r ∨ k * n + r.1 < bs[s]) := fun s hs r k => by
    have : 0 < bs[s] / n := lt_of_le_of_lt (Nat.zero_le _) ((hm _).1 (List.getElem_mem hs)).1
    have hi : k * n + r.1 < bs[s] ↔ k ≤ if r.1 < bs[s] % n then bs[s] / n else bs[s] / n - 1 := by
      conv_lhs => rw [← hdm bs[s]]
      rw [mc3_lt_ma r.2 (Nat.mod_lt _ hn)]; split_ifs <;> omega
    simp only [st, dif_pos hs, le_min_iff, le_max_iff, hi]
  have hle1 : ∀ s (hs : s < bs.length) r k,
      k ≤ st (s + 1) r ↔ k ≤ v r ∧ (k ≤ u r ∨ k * n + r.1 ≤ bs[s]) := fun s hs r k => by
    have hpr : u r < k → k ≤ v r → (∀ h : s + 1 < bs.length, k * n + r.1 < bs[s + 1]) →
        k * n + r.1 ≤ bs[s] := fun h1 h2 h3 => by
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hmk r h1 h2); rw [← e]
      refine not_lt.1 (mt (mc3_pw_lt hpw hs hj).1 (not_lt.2 ?_))
      by_cases h4 : s + 1 < bs.length
      · exact Nat.lt_succ_iff.1 ((mc3_pw_lt hpw hj h4).1 (e ▸ h3 h4))
      · omega
    by_cases h1 : s + 1 < bs.length
    · rw [hle _ h1]
      exact ⟨fun ⟨hv, ho⟩ => ⟨hv, ho.elim Or.inl fun l =>
          (le_or_gt k (u r)).imp id fun hu => hpr hu hv fun _ => l⟩,
        fun ⟨hv, ho⟩ => ⟨hv, ho.imp id fun l => lt_of_le_of_lt l
          ((mc3_pw_lt hpw hs h1).2 (Nat.lt_succ_self s))⟩⟩
    · simp only [st, dif_neg h1]; exact ⟨fun hv => ⟨hv, (le_or_gt k (u r)).imp id fun hu =>
        hpr hu hv fun g => False.elim (h1 g)⟩, And.left⟩
  have heq : ∀ {a b : ℕ}, (∀ k, k ≤ a ↔ k ≤ b) → a = b := fun h =>
    le_antisymm ((h _).1 le_rfl) ((h _).2 le_rfl)
  refine ⟨st, funext fun r => heq fun k => ?_, funext fun _ => dif_neg (lt_irrefl _), hle,
    fun s hs => ?_⟩
  · by_cases h0 : 0 < bs.length
    · rw [hle 0 h0]; refine ⟨fun ⟨hv, ho⟩ => ho.elim id fun l => not_lt.1 fun hu => ?_,
        fun hu => ⟨le_trans hu (huv r), Or.inl hu⟩⟩
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hmk r hu hv)
      exact Nat.not_lt_zero j ((mc3_pw_lt hpw hj h0).1 (e.symm ▸ l))
    · simp only [st, dif_neg h0]
      exact ⟨fun hv => not_lt.1 fun hu => h0 (List.length_pos_of_mem (hmk r hu hv)),
        fun hu => le_trans hu (huv r)⟩
  · let r₀ : Fin n := ⟨bs[s] % n, Nat.mod_lt _ hn⟩; let q := bs[s] / n
    obtain ⟨huq, hqv⟩ : u r₀ < q ∧ q ≤ v r₀ := (hm _).1 (List.getElem_mem hs)
    have hbk : bs[s] = q * n + r₀.1 := (hdm bs[s]).symm
    change st s r₀ = q - 1 ∧ st (s + 1) r₀ = q ∧ ∀ r, r ≠ r₀ → st (s + 1) r = st s r
    refine ⟨heq fun k => by
        rw [hle s hs r₀ k, hbk, mc3_lt_ma r₀.2 r₀.2]; have : ¬ r₀.1 < r₀.1 := lt_irrefl _; omega,
      heq fun k => by
        rw [hle1 s hs r₀ k, hbk, Nat.add_le_add_iff_right,
          show (k * n ≤ q * n ↔ k ≤ q) from
            ⟨fun h => Nat.le_of_mul_le_mul_right h hn, fun h => Nat.mul_le_mul_right n h⟩]; omega,
      fun r hr => heq fun k => by
        have hne : k * n + r.1 ≠ bs[s] := fun e => hr (mc3_ma_eq (e.trans hbk)).1
        simp only [hle1 s hs, hle s hs, le_iff_lt_or_eq, hne, or_false]⟩

private lemma mc3_or_ht {n : ℕ} (hn : 1 ≤ n) (u v : Fin n → ℕ) (huv : ∀ r, u r ≤ v r)
    (s₀ s₁ : Fin n → ℕ) {nu₀ nu₁ : YoungDiagram} (hc₀ : nu₀.colLen 0 ≤ n) (hc₁ : nu₁.colLen 0 ≤ n)
    (hb₀ : betaSetAt nu₀ n = Finset.univ.image fun r : Fin n => s₀ r * n + r.1)
    (hb₁ : betaSetAt nu₁ n = Finset.univ.image fun r : Fin n => s₁ r * n + r.1)
    (r : Fin n) {k : ℕ} (hk : 1 ≤ k) (hs₀ : s₀ r = k - 1) (hs₁ : s₁ r = k)
    (hne : ∀ r', r' ≠ r → s₁ r' = s₀ r')
    (hle : ∀ r' m, m ≤ s₀ r' ↔ m ≤ v r' ∧ (m ≤ u r' ∨ m * n + r'.1 < k * n + r.1)) :
    (k * n + r.1 ∈ betaSetAt nu₁ n ∧ n ≤ k * n + r.1 ∧ k * n + r.1 - n ∉ betaSetAt nu₁ n ∧
      betaSetAt nu₀ n = insert (k * n + r.1 - n) ((betaSetAt nu₁ n).erase (k * n + r.1))) ∧
    let hr := (Finset.univ.filter fun r' : Fin n =>
      (r'.1 < r.1 ∧ k < u r') ∨ (r.1 < r'.1 ∧ k ≤ u r')).card
    let tr := (Finset.univ.filter fun r' : Fin n =>
      (r'.1 < r.1 ∧ k ≤ v r') ∨ (r.1 < r'.1 ∧ k - 1 ≤ v r')).card
    IsRibbonHead (nu₁.cells \ nu₀.cells) (hr, (k - 1) * n + r.1 + hr) ∧
    IsRibbonTail (nu₁.cells \ nu₀.cells) (tr, (k - 1) * n + r.1 + 1 + tr - n) := by
  have hnk : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  have hbn : k * n + r.1 - n = (k - 1) * n + r.1 := by rw [Nat.sub_mul, one_mul]; omega
  have hd : k * n + r.1 ∈ betaSetAt nu₁ n ∧ n ≤ k * n + r.1 ∧ k * n + r.1 - n ∉ betaSetAt nu₁ n ∧
      betaSetAt nu₀ n = insert (k * n + r.1 - n) ((betaSetAt nu₁ n).erase (k * n + r.1)) := by
    refine ⟨hb₁ ▸ Finset.mem_image.2 ⟨r, Finset.mem_univ _, by rw [hs₁]⟩, by omega,
      fun h => ?_, Finset.ext fun x => ?_⟩
    · rw [hb₁, hbn, Finset.mem_image] at h; rcases h with ⟨r', _, e⟩
      obtain ⟨rfl, hk'⟩ := mc3_ma_eq e; rw [hs₁] at hk'; omega
    · simp only [hb₀, hb₁, hbn, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      refine ⟨fun ⟨r', e⟩ => ?_, fun h => ?_⟩
      · subst e; by_cases hr : r' = r
        · exact Or.inl (by rw [hr, hs₀])
        · exact Or.inr ⟨fun e => hr (mc3_ma_eq e).1, r', by rw [hne r' hr]⟩
      · rcases h with rfl | ⟨g, r', rfl⟩
        · exact ⟨r, by rw [hs₀]⟩
        · exact ⟨r', by rw [hne r' fun e => g (by rw [e, hs₁])]⟩
  refine ⟨hd, ?_⟩; intro hr tr
  obtain ⟨i₀, i₁, hi01, hi₁, hf0, hf1, _, hh, ht⟩ :=
    skewRibbon_head_tail_of_betaDrop hn hc₁ hc₀ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  have hcnt : ∀ (f : Fin n → ℕ) (q : ℕ) (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q],
      f r = q → (∀ r', r'.1 < r.1 → (q + 1 ≤ f r' ↔ P r')) →
      (∀ r', r.1 < r'.1 → (q ≤ f r' ↔ Q r')) →
      ((Finset.univ.image fun r' : Fin n => f r' * n + r'.1).filter (q * n + r.1 < ·)).card =
        (Finset.univ.filter fun r' : Fin n => (r'.1 < r.1 ∧ P r') ∨ (r.1 < r'.1 ∧ Q r')).card := by
    intro f q P Q _ _ hfr hP hQ
    rw [Finset.filter_image, Finset.card_image_of_injective _ (mc3_ma_inj f)]
    refine congrArg Finset.card (Finset.ext fun r' => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mc3_lt_ma r.2 r'.2]
    rcases lt_trichotomy r'.1 r.1 with hl | he | hg
    · simp only [hl, not_lt.2 (le_of_lt hl), and_false, or_false, true_and, false_and,
        ← Nat.succ_le_iff, hP r' hl]
    · cases Fin.ext he; simp only [hfr, lt_self_iff_false, false_and, and_false, or_self]
    · simp only [hg, not_lt.2 (le_of_lt hg), false_and, false_or, true_and, and_true,
        ← le_iff_lt_or_eq, hQ r' hg]
  have e0 : i₀ = hr := (mc3_row_gt (lt_of_le_of_lt hi01 hi₁)).trans (by
    rw [hf0, hb₁]; exact hcnt s₁ k (fun r' => k < u r') (fun r' => k ≤ u r') hs₁
      (fun r' l => by
        rw [hne r' (fun e => l.ne (congrArg Fin.val e)), hle, mc3_lt_ma r'.2 r.2]
        have := huv r'; omega)
      fun r' g => by
        rw [hne r' (fun e => g.ne' (congrArg Fin.val e)), hle, mc3_lt_ma r'.2 r.2]
        have := huv r'; omega)
  have e1 : i₁ = tr := (mc3_row_gt hi₁).trans (by
    rw [hf1, hbn, hb₀]; exact hcnt s₀ (k - 1) (fun r' => k ≤ v r') (fun r' => k - 1 ≤ v r') hs₀
      (fun r' _ => by rw [Nat.sub_add_cancel hk, hle, mc3_lt_ma r'.2 r.2]; omega)
      fun r' _ => by rw [hle, mc3_lt_ma r'.2 r.2]; omega)
  dsimp only [betaFun] at hf0 hf1; rw [hbn] at hf1
  exact ⟨e0 ▸ (show nu₁.rowLen i₀ - 1 = (k - 1) * n + r.1 + i₀ by rw [Nat.sub_mul, one_mul]; omega)
    ▸ hh, e1 ▸ (show nu₀.rowLen i₁ = (k - 1) * n + r.1 + 1 + i₁ - n by omega) ▸ ht⟩

private lemma oneRowStrip_head_tail {n : ℕ} (hn : 1 ≤ n) (u v : Fin n → ℕ)
    (huv : ∀ r : Fin n, u r ≤ v r) {mu lam : YoungDiagram}
    (hmu_c : mu.colLen 0 ≤ n) (hlam_c : lam.colLen 0 ≤ n)
    (hmu_b : betaSetAt mu n = Finset.univ.image (fun r : Fin n => u r * n + r.1))
    (hlam_b : betaSetAt lam n = Finset.univ.image (fun r : Fin n => v r * n + r.1))
    (tiles : List (Finset (ℕ × ℕ))) (hstrip : IsHorizRibbonStrip n mu lam tiles) :
    let idxSet : Finset (Fin n × ℕ) :=
      (Finset.univ.product (Finset.range (Finset.univ.sup v + 1))).filter
        (fun rk => u rk.1 < rk.2 ∧ rk.2 ≤ v rk.1)
    let hRow (r : Fin n) (k : ℕ) : ℕ :=
      (Finset.univ.filter (fun r' : Fin n =>
        (r'.1 < r.1 ∧ k < u r') ∨ (r.1 < r'.1 ∧ k ≤ u r'))).card
    let tRow (r : Fin n) (k : ℕ) : ℕ :=
      (Finset.univ.filter (fun r' : Fin n =>
        (r'.1 < r.1 ∧ k ≤ v r') ∨ (r.1 < r'.1 ∧ k - 1 ≤ v r'))).card
    ∃ e : { p : Fin n × ℕ // p ∈ idxSet } ≃ { R : Finset (ℕ × ℕ) // R ∈ tiles },
      tiles.Nodup ∧
      ∀ x : { p : Fin n × ℕ // p ∈ idxSet },
        let r := x.1.1
        let k := x.1.2
        IsRibbonHead (e x).1 (hRow r k, (k - 1) * n + r.1 + hRow r k) ∧
        IsRibbonTail (e x).1 (tRow r k, (k - 2) * n + r.1 + 1 + tRow r k) ∨
        (k = 1 ∧ IsRibbonHead (e x).1 (hRow r 1, r.1 + hRow r 1) ∧
          IsRibbonTail (e x).1 (tRow r 1, r.1 + 1 + tRow r 1 - n)) := by
  intro idxSet hRow tRow
  have hidx : ∀ r k, (r, k) ∈ idxSet ↔ u r < k ∧ k ≤ v r := fun r k => by
    simp only [idxSet, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_univ, Finset.mem_range, true_and, and_iff_right_iff_imp]
    exact fun h => Nat.lt_succ_of_le (le_trans h.2 (Finset.le_sup (Finset.mem_univ r)))
  have hdm : ∀ x, x / n * n + x % n = x := fun x => by rw [mul_comm, Nat.div_add_mod]
  let bsS := idxSet.image fun p => p.2 * n + p.1.1
  obtain ⟨bs, hpw, _, hbs⟩ := mc3_sort bsS; have hnd : bs.Nodup := hpw.imp ne_of_lt
  have hmb : ∀ b, b ∈ bs ↔ u ⟨b % n, Nat.mod_lt b hn⟩ < b / n ∧
      b / n ≤ v ⟨b % n, Nat.mod_lt b hn⟩ := fun b => by
    rw [hbs, Finset.mem_image]
    refine ⟨?_, fun h => ⟨(⟨b % n, Nat.mod_lt b hn⟩, b / n), (hidx _ _).2 h, hdm b⟩⟩
    rintro ⟨⟨r, k⟩, hm, rfl⟩; obtain ⟨hd, hmd⟩ := mc3_div_mod r.2
    rwa [show (⟨(k * n + r.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = r from Fin.ext hmd, hd, ← hidx]
  obtain ⟨st, hst0, hstL, hle, hstep⟩ := mc3_or_st hn u v huv bs hpw hmb
  let nu (s : ℕ) := Classical.choose (singleRowState_diagram hn (st s)).exists
  have hnu : ∀ s, (nu s).colLen 0 ≤ n ∧ betaSetAt (nu s) n =
      Finset.univ.image fun r : Fin n => st s r * n + r.1 :=
    fun s => Classical.choose_spec (singleRowState_diagram hn (st s)).exists
  have hk1 : ∀ s (hs : s < bs.length), 1 ≤ bs[s] / n :=
    fun _ hs => lt_of_le_of_lt (Nat.zero_le _) ((hmb _).1 (List.getElem_mem hs)).1
  have hall := fun s (hs : s < bs.length) =>
    mc3_or_ht hn u v huv (st s) (st (s + 1)) (hnu s).1 (hnu (s + 1)).1 (hnu s).2 (hnu (s + 1)).2
      ⟨bs[s] % n, Nat.mod_lt _ hn⟩ (hk1 s hs) (hstep s hs).1 (hstep s hs).2.1 (hstep s hs).2.2
      fun r' m => by simpa only [hdm bs[s]] using hle s hs r' m
  let ct := List.ofFn fun s : Fin bs.length => (nu (s.1 + 1)).cells \ (nu s.1).cells
  have : tiles = ct := (horiz_ribbon_strip_unique_and_top_boundary hn mu lam).1 _ _ hstrip
    ((horizRibbonStrip_iff_inc_betas hn hlam_c ct).2 ⟨nu, bs, List.length_ofFn.symm, hpw,
      mc3_beta_inj (hnu 0).1 hmu_c ((hnu 0).2.trans (by rw [hst0, hmu_b])),
      mc3_beta_inj (hnu _).1 hlam_c ((hnu _).2.trans (by rw [hstL, hlam_b])),
      fun s _ => (hnu s).1,
      fun s hs => ⟨List.getElem_ofFn _, by simpa only [hdm bs[s]] using (hall s hs).1⟩⟩)
  subst this; have hcl : ct.length = bs.length := List.length_ofFn
  have hcnd : ct.Nodup := List.nodup_iff_injective_get.2 fun i j hij => by
    have hi : i.1 < bs.length := hcl ▸ i.2; have hj : j.1 < bs.length := hcl ▸ j.2
    have h1 := (hall i.1 hi).2.1; have h2 := (hall j.1 hj).2.1
    rw [show (nu (i.1 + 1)).cells \ (nu i.1).cells = (nu (j.1 + 1)).cells \ (nu j.1).cells by
      simpa only [ct, List.get_eq_getElem, List.getElem_ofFn] using hij] at h1
    have := (h1.2 _ h2.1); have := (h2.2 _ h1.1)
    have e : (bs[i.1] / n - 1) * n + bs[i.1] % n = (bs[j.1] / n - 1) * n + bs[j.1] % n := by
      dsimp only at *; omega
    rw [Nat.sub_mul, one_mul, Nat.sub_mul, one_mul] at e
    have := Nat.le_mul_of_pos_left n (hk1 i.1 hi); have := Nat.le_mul_of_pos_left n (hk1 j.1 hj)
    have := hdm bs[i.1]; have := hdm bs[j.1]; exact Fin.ext (hnd.getElem_inj_iff.1 (by omega))
  let eB : { p : Fin n × ℕ // p ∈ idxSet } ≃ { b // b ∈ bs } :=
    { toFun := fun x => ⟨x.1.2 * n + x.1.1.1, (hbs _).2 (Finset.mem_image_of_mem _ x.2)⟩
      invFun := fun b => ⟨(⟨b.1 % n, Nat.mod_lt _ hn⟩, b.1 / n), (hidx _ _).2 ((hmb _).1 b.2)⟩
      left_inv := fun ⟨⟨r, k⟩, _⟩ => Subtype.ext (Prod.ext
        (Fin.ext (mc3_div_mod (k := k) r.2).2) (mc3_div_mod (k := k) r.2).1)
      right_inv := fun b => Subtype.ext (hdm b.1) }
  let eS := eB.trans (mc3_nd_eq hnd).symm
  refine ⟨(eS.trans (finCongr hcl.symm)).trans (mc3_nd_eq hcnd), hcnd, fun x => ?_⟩
  set s := eS x; obtain ⟨hh, ht⟩ := (hall s.1 s.2).2
  have hbs_x : bs[s.1] = x.1.2 * n + x.1.1.1 :=
    congrArg Subtype.val ((mc3_nd_eq hnd).apply_symm_apply (eB x))
  obtain ⟨hd, hmd⟩ := mc3_div_mod (k := x.1.2) x.1.1.2
  rw [show (⟨bs[s.1] % n, Nat.mod_lt _ hn⟩ : Fin n) = x.1.1 from
      Fin.ext (show bs[s.1] % n = x.1.1.1 by rw [hbs_x, hmd]),
    show bs[s.1] / n = x.1.2 by rw [hbs_x, hd]] at hh ht
  rw [show ((eS.trans (finCongr hcl.symm)).trans (mc3_nd_eq hcnd) x).1 =
    (nu (s.1 + 1)).cells \ (nu s.1).cells from List.getElem_ofFn _]
  rcases eq_or_lt_of_le (show 1 ≤ x.1.2 from
    lt_of_le_of_lt (Nat.zero_le _) ((hidx _ _).1 x.2).1) with h1 | h2
  · rw [← h1, Nat.sub_self, zero_mul, zero_add] at hh ht; exact Or.inr ⟨h1.symm, hh, ht⟩
  · have hsub : ∀ c, (x.1.2 - 1) * n + c - n = (x.1.2 - 2) * n + c := fun _ => by
      rw [show x.1.2 - 1 = x.1.2 - 2 + 1 by omega, add_mul, one_mul]; omega
    exact Or.inl ⟨hh, by simpa only [add_assoc, hsub] using ht⟩
private lemma mc4_a {a b : YoungDiagram} : a ≤ b ↔ ∀ i, a.rowLen i ≤ b.rowLen i :=
  ⟨fun h _ => not_lt.1 fun l =>
    (YoungDiagram.mem_iff_lt_rowLen.1 (h (YoungDiagram.mem_iff_lt_rowLen.2 l))).false, fun h _ p =>
    YoungDiagram.mem_iff_lt_rowLen.2 ((YoungDiagram.mem_iff_lt_rowLen.1 p).trans_le (h _))⟩
private lemma mc4_k {n k} (h : 1 ≤ k) : (k - 1) * n + n = k * n := by
  simpa [Nat.add_mul] using congrArg (· * n) (Nat.sub_add_cancel h)
private lemma mc4_m {n k m} (hk : 1 ≤ k) (h : k < m) : (k - 1) * n + n ≤ (m - 1) * n :=
  (mc4_k hk).symm ▸ Nat.mul_le_mul_right n (Nat.le_sub_one_of_lt h)
private lemma mc4_x {x} (h : x ≤ 1) : x = 0 ∨ x = 1 := by omega
private lemma mc4_3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, _⟩ <;> [left; (right; left); (right; right); omega] <;> rfl
private lemma mc4_i {α} [DecidableEq α] (r : α) (s : Finset ℕ) : (s.image (Prod.mk r)).card = s.card
    :=
  Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
private lemma mc4_d {α} [DecidableEq α] {r t : α} (h : r ≠ t) (A B : Finset ℕ) :
    Disjoint (A.image (Prod.mk r)) (B.image (Prod.mk t)) := Finset.disjoint_left.2 fun _ a b => by
  rcases Finset.mem_image.1 a with ⟨_, _, rfl⟩; rcases Finset.mem_image.1 b with ⟨_, _, e⟩
  exact h (Prod.mk.inj e).1.symm
private noncomputable def mc4_S {n} (hn : 1 ≤ n) (u : Fin n → ℕ) :=
  (singleRowState_diagram hn u).exists.choose
private lemma mc4_q {n} (I : 1 ≤ n) (u : Fin n → ℕ) : HasEmptyNCore n (mc4_S I u) ∧ IsNQuotient n
    (mc4_S I u) fun r => rectDiagram 1 (u r) :=
  let ⟨a, b⟩ := (singleRowState_diagram I u).exists.choose_spec
  ⟨(singleRowState_core_quot I u a b).1, (singleRowState_core_quot I u a b).2.1⟩
open Finset in
private lemma mc4_0 {n} (hn : 1 ≤ n) : mc4_S hn 0 = ⊥ := by
  have b i : (⊥ : YoungDiagram).rowLen i = 0 := by
    rw [← rectDiagram_zero_right 0, rowLen_rectDiagram, if_neg (Nat.not_lt_zero i)]
  refine (singleRowState_diagram hn 0).unique (singleRowState_diagram hn 0).exists.choose_spec
    ⟨colLen_zero_le_iff.2 fun i _ => b i, ext fun x => ?_⟩
  simp only [betaSetAt, betaFun, b, Pi.zero_apply, zero_add, zero_mul, mem_image, mem_range,
    mem_univ, true_and]; exact ⟨fun _ => ⟨⟨x, by omega⟩, rfl⟩,
      fun ⟨r, _⟩ => ⟨n - 1 - r.1, by omega, by have := r.2; omega⟩⟩
private lemma mc4_o {a b} : IsOrdinaryHorizStrip (rectDiagram 1 a) (rectDiagram 1 b) ↔ a ≤ b := by
  simp only [IsOrdinaryHorizStrip, mc4_a, rowLen_rectDiagram]
  exact ⟨fun h => by simpa using h.1 0, fun h => by constructor <;> rintro (_ | _) <;> simp [h]⟩
private lemma mc4_s {n} (I : 1 ≤ n) (u v : Fin n → ℕ) (g) : (∃ t, IsHorizRibbonStrip n (mc4_S I u)
    (mc4_S I v) t ∧ t.length = g) ↔ (∀ r, u r ≤ v r) ∧ ∑ r, (v r - u r) = g := by
  rw [stanton_white_horiz_strip_iff I _ _ _ _ (mc4_q I v).1 (mc4_q I u).2 (mc4_q I v).2 g]
  simp only [(mc4_q I u).1, true_and, mc4_o, card_rectDiagram, one_mul]
private def mc4_C {n} (v : Fin n → ℕ) (g : YoungDiagram) :=
  { u : ℕ → Fin n → ℕ // u 0 = 0 ∧ (∀ a r, u a r ≤ u (a + 1) r) ∧
    (∀ a, ∑ r, (u (a + 1) r - u a r) = g.rowLen a) ∧ ∃ d, ∀ a, d ≤ a → u a = v }
private lemma mc4_M {n} {v : Fin n → ℕ} {g} (u : mc4_C v g) {a b} (h : a ≤ b) (r) : u.1 a r ≤ u.1 b
    r := by
  induction h with | refl => rfl | @step k _ ih => exact ih.trans (u.2.2.1 k r)
private lemma mc4_L {n} {v : Fin n → ℕ} {g} (u : mc4_C v g) (a r) : u.1 a r ≤ v r :=
  let ⟨d, h⟩ := u.2.2.2.2; by simpa [h _ (le_max_right a d)] using mc4_M u (le_max_left a d) r
private noncomputable def mc4_E {n} (I : 1 ≤ n) {v : Fin n → ℕ} {lam g} (hc : HasEmptyNCore n lam)
    (V : IsNQuotient n lam fun r => rectDiagram 1 (v r)) : mc4_C v g ≃ RibbonTableau n lam g :=
  let bq := (empty_core_quotient_bijection I).1
  let hx (u : mc4_C v g) a := (mc4_s I (u.1 a) (u.1 (a + 1)) _).2 ⟨u.2.2.1 a, u.2.2.2.1 a⟩
  let mk (u : mc4_C v g) : RibbonTableau n lam g := ⟨fun a => (hx u a).choose, mc4_S I ∘ u.1,
    by simp [u.2.1, mc4_0], fun a => (hx u a).choose_spec.symm, let ⟨d, h⟩ := u.2.2.2.2
    ⟨d, fun a l => by simp [← u.2.2.2.1 a, h a l, h _ (Nat.le_succ_of_le l)],
      by simp [h d le_rfl, ((bq _).unique ⟨hc, V⟩ (mc4_q I v)).symm]⟩⟩
  have ce {m l t} : IsHorizRibbonStrip n m l t → l.cells = t.foldl (· ∪ ·) m.cells :=
    fun ⟨nu, h0, U, hr, _⟩ => by
      suffices ∀ j ≤ t.length, (nu j).cells = (t.take j).foldl (· ∪ ·) m.cells by
        simpa [U] using this _ le_rfl
      intro j; induction j with | zero => simp [h0] | succ j ih =>
        intro X; rcases hr ⟨j, X⟩ with ⟨ht, hle, _⟩
        rw [List.take_add_one, List.getElem?_eq_getElem X, Option.toList_some, List.foldl_append,
          List.foldl_cons, List.foldl_nil, ← ih (Nat.le_of_lt X),
          show t[j] = t.get ⟨j, X⟩ from rfl, ht,
          Finset.union_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hle)]
  have qr {l} {x y : Fin n → ℕ} (a : IsNQuotient n l fun r => rectDiagram 1 (x r))
      (b : IsNQuotient n l fun r => rectDiagram 1 (y r)) : x = y := funext fun r => by
    simpa [rowLen_rectDiagram] using congrArg (·.rowLen 0)
      (congrFun ((nakayama_abacus_core_quotient I _).2.1.unique a b) r)
  Equiv.ofBijective mk ⟨fun u1 u2 he => Subtype.ext (funext fun a => by
    induction a with | zero => rw [u1.2.1, u2.2.1] | succ k ih =>
      have s1 : IsHorizRibbonStrip n _ _ ((mk u1).1 k) := (hx u1 k).choose_spec.1
      rw [ih, congrFun (congrArg Subtype.val he) k] at s1
      exact qr (YoungDiagram.ext ((ce s1).trans (ce (hx u2 k).choose_spec.1).symm) ▸
        (mc4_q I _).2) (mc4_q I _).2), fun T => by
    rcases T.2 with ⟨sh, h0, hl, d, hd, J⟩; have ge a (h : d ≤ a) : sh a = lam := by
      induction h with | refl => exact J | @step k U ih =>
        rcases (hl k).2 with ⟨_, n0, nl, _, _⟩; rw [(hl k).1, hd k U] at nl; rw [← nl, n0, ih]
    let P l := HasEmptyNCore n l ∧ ∃ w : Fin n → ℕ, IsNQuotient n l fun r => rectDiagram 1 (w r)
    have ds k : k ≤ d → P (sh (d - k)) := by
      induction k with | zero => exact fun _ => ⟨J.symm ▸ hc, v, J.symm ▸ V⟩ | succ k ih =>
        intro U; rcases ih (Nat.le_of_lt U) with ⟨c', _, hw⟩
        rcases (nakayama_abacus_core_quotient I (sh (d - (k + 1)))).2.1.exists with ⟨qm, O⟩
        rcases (stanton_white_horiz_strip_iff I _ _ _ _ c' O hw _).1
          ⟨_, (show d - (k + 1) + 1 = d - k by omega) ▸ (hl _).2, (hl _).1⟩ with ⟨cm, st, _⟩
        refine ⟨cm, fun r => (qm r).rowLen 0, ?_⟩; convert O using 1; ext r : 1
        refine ext_rowLen fun i => ?_; rw [rowLen_rectDiagram]; rcases i with _ | i; · simp
        exact (by simpa [rowLen_rectDiagram] using mc4_a.1 (st r).1 (i + 1) : _ = 0).symm
    have ha a : P (sh a) := if h : a ≤ d then Nat.sub_sub_self h ▸ ds (d - a) (d.sub_le a)
      else (ge a (Nat.le_of_not_le h)).symm ▸ ⟨hc, v, V⟩
    have uq a := (ha a).2.choose_spec
    have sw a := (stanton_white_horiz_strip_iff I _ _ _ _ (ha (a + 1)).1 (uq a) (uq (a + 1)) _).1
      ⟨T.1 a, (hl a).2, (hl a).1⟩
    let u : mc4_C v g := ⟨fun a => (ha a).2.choose, qr (uq 0) (h0.symm ▸ mc4_0 I ▸ (mc4_q I 0).2),
      fun a r => mc4_o.1 ((sw a).2.1 r), fun a => by simpa [card_rectDiagram] using (sw a).2.2,
      d, fun a h => qr (uq a) ((ge a h).symm ▸ V)⟩
    have se a : mc4_S I (u.1 a) = sh a := (bq _).unique (mc4_q I _) ⟨(ha a).1, uq a⟩
    exact ⟨u, Subtype.ext (funext fun a => (horiz_ribbon_strip_unique_and_top_boundary I _ _).1
      _ _ (hx u a).choose_spec.1 (by rw [se a, se (a + 1)]; exact (hl a).2))⟩⟩
open Finset in
private def mc4_h {n} (u : Fin n → ℕ) (r : Fin n) (k) :=
  (univ.filter fun q : Fin n => (q.1 < r.1 ∧ k < u q) ∨ (r.1 < q.1 ∧ k ≤ u q)).card
open Finset in
private def mc4_t {n} (v : Fin n → ℕ) (r : Fin n) (k) :=
  (univ.filter fun q : Fin n => (q.1 < r.1 ∧ k ≤ v q) ∨ (r.1 < q.1 ∧ k - 1 ≤ v q)).card
open Finset in
private lemma mc4_N {n} (w : Fin n → ℕ) (r k) : mc4_h w r k < n ∧ mc4_t w r k < n :=
  have f P [DecidablePred P] (h : ¬ P r) : (univ.filter P).card < n := (card_lt_card
    (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun e => h (mem_filter.1
      (e.symm ▸ mem_univ r)).2⟩)).trans_eq (by simp)
  ⟨f _ (by simp), f _ (by simp)⟩
open Finset in
private lemma mc4_g {n} (r : Fin n) : (univ.filter fun q : Fin n => r.1 < q.1).card = n - 1 - r.1 :=
  (card_bij (fun q _ => q.1) (fun q h => mem_Ioo.2 ⟨(mem_filter.1 h).2, q.2⟩)
    (fun _ _ _ _ => Fin.ext) fun j h => ⟨⟨j, (mem_Ioo.1 h).2⟩,
      mem_filter.2 ⟨mem_univ _, (mem_Ioo.1 h).1⟩, rfl⟩).trans (by simp; omega)
open Finset in
private def mc4_I {n} (v : Fin n → ℕ) := (univ ×ˢ Icc 1 (univ.sup v)).filter fun p => p.2 ≤ v p.1
open Finset in
private lemma mc4_p {n} {v : Fin n → ℕ} {p} : p ∈ mc4_I v ↔ 1 ≤ p.2 ∧ p.2 ≤ v p.1 := by
  simp only [mc4_I, mem_filter, mem_product, mem_univ, mem_Icc, true_and]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (le_sup (f := v) (mem_univ _))⟩, h.2⟩⟩
private noncomputable def mc4_l {n} (u : ℕ → Fin n → ℕ) (p : Fin n × ℕ) :=
  open scoped Classical in if h : ∃ a, p.2 ≤ u (a + 1) p.1 then Nat.find h else 0
private lemma mc4_b {n} {v : Fin n → ℕ} {g} (u : mc4_C v g) {p} (hp : p ∈ mc4_I v) : u.1 (mc4_l u.1
    p) p.1 < p.2 ∧ p.2 ≤ u.1 (mc4_l u.1 p + 1) p.1 := by
  classical rcases u.2.2.2.2 with ⟨d, hd⟩
  have x : ∃ a, p.2 ≤ u.1 (a + 1) p.1 := ⟨d, (hd _ d.le_succ).symm ▸ (mc4_p.1 hp).2⟩
  rw [show mc4_l u.1 p = Nat.find x from dif_pos x]; refine ⟨?_, Nat.find_spec x⟩
  rcases eq_or_ne (Nat.find x) 0 with z | nz; · rw [z, u.2.1]; exact (mc4_p.1 hp).1
  have h := Nat.pos_of_ne_zero nz
  exact not_le.1 (by simpa [Nat.sub_add_cancel h] using Nat.find_min x (Nat.sub_lt h Nat.one_pos))
private lemma mc4_e {n} {v : Fin n → ℕ} {g} (u : mc4_C v g) {p} (hp : p ∈ mc4_I v) (a) : mc4_l u.1 p
    = a ↔ u.1 a p.1 < p.2 ∧ p.2 ≤ u.1 (a + 1) p.1 :=
  let s := mc4_b u hp; ⟨(· ▸ s), fun ⟨x, y⟩ => not_ne_iff.1 fun e => (lt_or_gt_of_ne e).elim
    (fun h => not_lt.2 (s.2.trans (mc4_M u h _)) x) fun h => not_lt.2 (y.trans (mc4_M u h _)) s.1⟩
private noncomputable def mc4_y {n} (m : ReadingMode) (u : ℕ → Fin n → ℕ) (p : Fin n × ℕ) :=
  let s := mc4_l u p; let h := mc4_h (u s) p.1 p.2; let t := mc4_t (u (s + 1)) p.1 p.2
  let b := (p.2 - 1) * n + p.1.1
  match m with
  | .colTail => (b + 1 + t, n - t) | .colHead => (b + h, n - h) | .rowHead => (n - h, b + h)
  | .rowTail => (n - t, b + 1 + t) | .diag => (p.2, p.1.1)
private def mc4_H (x y : ℕ × ℕ) := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2
private def mc4_G (x y : ℕ × ℕ) := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2
private def mc4_W (m : ReadingMode) {n} (v : Fin n → ℕ) (u : ℕ → Fin n → ℕ) :=
  open scoped Classical in ∀ a th,
    ((mc4_I v).filter fun p => mc4_G th (mc4_y m u p) ∧ mc4_l u p = a + 1).card ≤
    ((mc4_I v).filter fun p => mc4_G th (mc4_y m u p) ∧ mc4_l u p = a).card
open Finset in
private lemma mc4_6 (m : ReadingMode) {n} (O : 1 ≤ n) {v : Fin n → ℕ} {lam g} (hc : HasEmptyNCore n
    lam) (A : IsNQuotient n lam fun r => rectDiagram 1 (v r)) : yamanouchiCard m n lam g = Nat.card
    { u : mc4_C v g // mc4_W m v u.1 } := by
  classical
  let dF (x y : Fin n → ℕ) := (univ ×ˢ range (univ.sup y + 1)).filter
    fun p => x p.1 < p.2 ∧ p.2 ≤ y p.1
  have Z {x y : Fin n → ℕ} (xy : ∀ r, x r ≤ y r) t (hs : IsHorizRibbonStrip n (mc4_S O x)
      (mc4_S O y) t) : ∃ e : { p // p ∈ dF x y } ≃ { R // R ∈ t }, ∀ z,
        IsRibbonHead (e z).1 (mc4_h x z.1.1 z.1.2, (z.1.2 - 1) * n + z.1.1.1 +
          mc4_h x z.1.1 z.1.2) ∧ IsRibbonTail (e z).1 (mc4_t y z.1.1 z.1.2,
          (z.1.2 - 1) * n + z.1.1.1 + 1 + mc4_t y z.1.1 z.1.2 - n) := by
    have sx := (singleRowState_diagram O x).exists.choose_spec
    have sy := (singleRowState_diagram O y).exists.choose_spec
    rcases oneRowStrip_head_tail O x y xy sx.1 sy.1 sx.2 sy.2 t hs with ⟨e, _, ht⟩
    refine ⟨e, fun ⟨⟨r, k⟩, hx⟩ => ?_⟩; have k1 : 1 ≤ k := Nat.zero_lt_of_lt (mem_filter.1 hx).2.1
    rcases ht ⟨(r, k), hx⟩ with ⟨a, b⟩ | ⟨rfl, a, b⟩
    · change IsRibbonHead _ (mc4_h x r k, _) at a; change IsRibbonTail _ (mc4_t y r k, _) at b
      rcases eq_or_lt_of_le k1 with rfl | k2
      · have : mc4_h x r 1 ≤ mc4_t y r 1 := card_le_card fun q h => mem_filter.2 ⟨mem_univ _,
          (mem_filter.1 h).2.imp (fun s => ⟨s.1, (Nat.le_of_lt s.2).trans (xy q)⟩)
            fun s => ⟨s.1, Nat.zero_le _⟩⟩
        have c : (1 - 2) * n + r.1 + 1 + mc4_t y r 1 ≤ (1 - 1) * n + r.1 + mc4_h x r 1 :=
          (a.2 _ b.1).2; simp only [Nat.reduceSub, zero_mul, zero_add] at c; omega
      · have := mc4_k (n := n) (Nat.sub_pos_of_lt k2); rw [show k - 1 - 1 = k - 2 by omega] at this
        exact ⟨a, by dsimp only; rwa [show (k - 1) * n + r.1 + 1 + mc4_t y r k - n =
          (k - 2) * n + r.1 + 1 + mc4_t y r k by omega]⟩
    · exact ⟨by simpa [mc4_h] using a, by simpa [mc4_t] using b⟩
  have tg w (r : Fin n) {k} (hk : 1 ≤ k) : n ≤ (k - 1) * n + r.1 + 1 + mc4_t w r k := by
    rcases eq_or_lt_of_le hk with rfl | l
    · have : n - 1 - r.1 ≤ mc4_t w r 1 := mc4_g r ▸ card_le_card fun q h =>
        mem_filter.2 ⟨mem_univ _, Or.inr ⟨(mem_filter.1 h).2, Nat.zero_le _⟩⟩
      have := r.2; omega
    · have : n ≤ (k - 1) * n := by simpa using Nat.mul_le_mul_right n (Nat.sub_pos_of_lt l)
      omega
  have sl {a b : Fin n × ℕ} (ha : 1 ≤ a.2) (h : a.2 < b.2) :
      (a.2 - 1) * n + a.1.1 < (b.2 - 1) * n + b.1.1 := by
    have := mc4_m (n := n) ha h; have := a.1.2; omega
  have K {R p q} (a : IsRibbonHead R p) (b : IsRibbonHead R q) : p = q :=
    Prod.ext (le_antisymm (a.2 _ b.1).1 (b.2 _ a.1).1) (le_antisymm (b.2 _ a.1).2 (a.2 _ b.1).2)
  have tu {R p q} (a : IsRibbonTail R p) (b : IsRibbonTail R q) : p = q :=
    Prod.ext (le_antisymm (b.2 _ a.1).1 (a.2 _ b.1).1) (le_antisymm (a.2 _ b.1).2 (b.2 _ a.1).2)
  suffices ∀ u : mc4_C v g, IsModeYamanouchi m (mc4_E O hc A u) ↔ mc4_W m v u.1 from
    Nat.card_congr (Equiv.subtypeEquiv (mc4_E O hc A).symm fun T => by
      simpa using this ((mc4_E O hc A).symm T))
  intro u; set T := mc4_E O hc A u; let L := mc4_l u.1; let Y := mc4_y m u.1
  rcases exists_unique_reading_list m O T with ⟨it, ⟨P, I⟩, J⟩; have B a := Z (u.2.2.1 a) (T.1 a)
    ((mc4_s O (u.1 a) (u.1 (a + 1)) _).2 ⟨u.2.2.1 a, u.2.2.2.1 a⟩).choose_spec.1
  let X a := (B a).choose; let M s := dF (u.1 s) (u.1 (s + 1))
  have N {p} (U : p ∈ mc4_I v) : p ∈ M (L p) := let s := mc4_b u U
    mem_filter.2 ⟨mem_product.2 ⟨mem_univ _,
      mem_range.2 (Nat.lt_succ_of_le (s.2.trans (le_sup (f := u.1 _) (mem_univ _))))⟩, s⟩
  have ei : ∀ {a b s t}, s = t → ∀ (x : a ∈ M s) (y : b ∈ M t),
      (X s ⟨a, x⟩).1 = (X t ⟨b, y⟩).1 → a = b := by
    rintro _ _ _ _ rfl _ _ h; exact congrArg Subtype.val ((X _).injective (Subtype.ext h))
  have ee : ∀ {p s t}, s = t → ∀ (x : p ∈ M s) (y : p ∈ M t),
      (s, (X s ⟨p, x⟩).1) = (t, (X t ⟨p, y⟩).1) := by rintro _ _ _ rfl _ _; rfl
  let f : { p // p ∈ mc4_I v } ≃ { x // x ∈ it } := Equiv.ofBijective
    (fun p => ⟨(L p.1, (X _ ⟨p.1, N p.2⟩).1), (I _ _).2 (X _ _).2⟩)
    ⟨fun _ _ e => Subtype.ext (ei (congrArg (·.1.1) e) _ _ (congrArg (·.1.2) e)),
     fun ⟨⟨s, R⟩, hx⟩ => by
      rcases (X s).surjective ⟨R, (I s R).1 hx⟩ with ⟨⟨p, U⟩, hR⟩; have hf := (mem_filter.1 U).2
      have V := mc4_p.2 ⟨Nat.zero_lt_of_lt hf.1, hf.2.trans (mc4_L u (s + 1) p.1)⟩
      exact ⟨⟨p, V⟩, Subtype.ext ((ee ((mc4_e u V s).2 hf) (N V) U).trans
        (Prod.ext rfl (congrArg Subtype.val hR)))⟩⟩
  have pr (x y : { p // p ∈ mc4_I v }) : ReadingPrecedes m (f x).1.2 (f y).1.2 ↔
      mc4_H (Y x.1) (Y y.1) := by
    have h1' := (B _).choose_spec ⟨x.1, N x.2⟩; have h2' := (B _).choose_spec ⟨y.1, N y.2⟩
    have k1' := (mc4_p.1 x.2).1; have k2' := (mc4_p.1 y.2).1; dsimp only [L] at h1' h2'
    change ReadingPrecedes m ((B _).choose ⟨x.1, N x.2⟩).1 ((B _).choose ⟨y.1, N y.2⟩).1 ↔ _
    dsimp only [L]; have := (mc4_N (u.1 (mc4_l u.1 x.1)) x.1.1 x.1.2).1
    have := (mc4_N (u.1 (mc4_l u.1 y.1)) y.1.1 y.1.2).1
    have := (mc4_N (u.1 (mc4_l u.1 x.1 + 1)) x.1.1 x.1.2).2
    have := (mc4_N (u.1 (mc4_l u.1 y.1 + 1)) y.1.1 y.1.2).2
    have := tg (u.1 (mc4_l u.1 x.1 + 1)) x.1.1 k1'; have := tg (u.1 (mc4_l u.1 y.1 + 1)) y.1.1 k2'
    cases m <;> simp only [Y, ReadingPrecedes, mc4_y, mc4_H]
    case colTail | rowTail =>
      exact ⟨fun ⟨_, _, a, b, h⟩ => by rw [tu a h1'.2, tu b h2'.2] at h; omega,
        fun h => ⟨_, _, h1'.2, h2'.2, by omega⟩⟩
    case colHead | rowHead =>
      exact ⟨fun ⟨_, _, a, b, h⟩ => by rw [K a h1'.1, K b h2'.1] at h; omega,
        fun h => ⟨_, _, h1'.1, h2'.1, by omega⟩⟩
    case diag =>
      refine ⟨fun ⟨_, _, a, b, h⟩ => by_contra fun g => ?_,
        fun h => ⟨_, _, h1'.1, h2'.1, Or.inl ?_⟩⟩
      · rw [K a h1'.1, K b h2'.1] at h; dsimp only at h; rcases (by omega : y.1.2 < x.1.2 ∨
          x.1.2 = y.1.2 ∧ y.1.1.1 ≤ x.1.1.1) with l | ⟨e, r⟩; · have := sl k2' l; omega
        rcases eq_or_lt_of_le r with r | _ <;>
          [rw [show x.1 = y.1 from Prod.ext (Fin.ext r.symm) e] at h; rw [e] at h] <;> omega
      · rcases h with l | ⟨e, _⟩ <;> [have := sl k1' l; rw [e]] <;> dsimp only <;> omega
  clear Z tg sl K tu; have pw := List.pairwise_iff_getElem.1 P
  have gf x (h : x ∈ it) : (f (f.symm ⟨x, h⟩)).1 = x := congrArg Subtype.val (f.apply_symm_apply _)
  have nd : it.Nodup := List.nodup_iff_injective_getElem.2 fun i j e => not_ne_iff.1 fun ne =>
    readingPrecedes_irrefl m it[j].2 ((lt_or_gt_of_ne ne).elim
      (fun h => by have p := pw i j i.2 j.2 h; dsimp only at e; rwa [e] at p)
      fun h => by have p := pw j i j.2 i.2 h; dsimp only at e; rwa [e] at p)
  have C i (Q : i < it.length) b : ((it.drop i).map Prod.fst).count b = ((mc4_I v).filter
      fun p => mc4_G (Y (f.symm ⟨it[i], List.getElem_mem Q⟩).1) (Y p) ∧ L p = b).card := by
    have e0 := gf it[i] (List.getElem_mem Q)
    rw [show ((it.drop i).map Prod.fst).count b = ((it.drop i).filter (·.1 == b)).toFinset.card by
      rw [List.toFinset_card_of_nodup ((nd.sublist (List.drop_sublist i it)).filter _),
        List.count, List.countP_map, List.countP_eq_length_filter]; rfl]
    refine card_bij (fun x hx => (f.symm ⟨x, List.drop_subset i it
        (List.mem_of_mem_filter (List.mem_toFinset.1 hx))⟩).1) (fun x hx => ?_)
      (fun _ _ _ _ e => by simpa using congrArg (fun z => (f z).1) (Subtype.ext e)) fun p U => ?_
    · rcases List.mem_filter.1 (List.mem_toFinset.1 hx) with ⟨hd, hb⟩
      have eq := gf x (List.drop_subset i it hd)
      rcases List.getElem_of_mem hd with ⟨j, hj, gj⟩; rw [List.getElem_drop] at gj
      refine mem_filter.2 ⟨(f.symm _).2, ?_, (congrArg Prod.fst eq).trans (beq_iff_eq.1 hb)⟩
      rcases eq_or_ne j 0 with rfl | _
      · have se : (⟨it[i], List.getElem_mem Q⟩ : { z // z ∈ it }) =
            ⟨x, List.drop_subset i it hd⟩ := Subtype.ext (by simpa only [add_zero] using gj)
        rw [se]; exact Or.inr ⟨rfl, le_rfl⟩
      · have l := pw i (i + j) Q (by rw [List.length_drop] at hj; omega) (by omega)
        rw [← e0, gj, ← eq, pr] at l; exact l.imp id fun h => ⟨h.1, Nat.le_of_lt h.2⟩
    · rcases mem_filter.1 U with ⟨V, le, lb⟩
      rcases List.getElem_of_mem (f ⟨p, V⟩).2 with ⟨k, hk, gk⟩
      have ik : i ≤ k := not_lt.1 fun l => by
        have r := pw k i hk Q l; rw [gk, ← e0, pr] at r; simp only [mc4_H, mc4_G] at r le; omega
      have he : (it.drop i)[k - i]'(by rw [List.length_drop]; omega) = (f ⟨p, V⟩).1 := by
        simp [Nat.add_sub_cancel' ik, gk]
      exact ⟨_, List.mem_toFinset.2 (List.mem_filter.2 ⟨he ▸ List.getElem_mem _, beq_iff_eq.2 lb⟩),
        congrArg Subtype.val (f.symm_apply_apply _)⟩
  refine ⟨fun ⟨l, h1, h2, hw⟩ a th => ?_, fun H => ⟨it, P, I, fun s ⟨pre, U⟩ a => ?_⟩⟩
  · cases J l ⟨h1, h2⟩
    by_cases hA : ((mc4_I v).filter fun p => mc4_G th (Y p)).Nonempty
    · rcases exists_min_image _ (fun p => toLex (Y p)) hA with ⟨q, hq', V⟩
      rcases mem_filter.1 hq' with ⟨sq, tq⟩
      rcases List.getElem_of_mem (f ⟨q, sq⟩).2 with ⟨i, Q, gi⟩
      have le := hw _ ⟨(it.take i).map Prod.fst, by rw [← List.map_append, List.take_append_drop]⟩ a
      rw [C i Q (a + 1), C i Q a,
        show f.symm ⟨it[i], _⟩ = ⟨q, sq⟩ from f.injective (by simp [gi])] at le
      have fe b : filter (fun p => mc4_G th (Y p) ∧ L p = b) (mc4_I v) =
          filter (fun p => mc4_G (Y q) (Y p) ∧ L p = b) (mc4_I v) := filter_congr fun p s =>
        and_congr_left fun _ => ⟨fun z =>
          (Prod.Lex.le_iff (x := toLex (Y q)) (y := toLex (Y p))).1 (V p (mem_filter.2 ⟨s, z⟩)),
          fun z => by simp only [mc4_G] at tq z ⊢; omega⟩
      rwa [fe (a + 1), fe a]
    · have fe b : filter (fun p => mc4_G th (Y p) ∧ L p = b) (mc4_I v) = ∅ :=
        filter_eq_empty_iff.2 fun p s h => hA ⟨p, mem_filter.2 ⟨s, h.1⟩⟩
      rw [fe (a + 1), fe a]
  · rw [show s = (it.drop pre.length).map Prod.fst by rw [List.map_drop, ← U, List.drop_left]]
    exact if h : pre.length < it.length then by rw [C _ h (a + 1), C _ h a]; exact H a _
      else by simp [List.drop_of_length_le (not_lt.1 h)]
open Finset in
private lemma mc4_B (m : ReadingMode) {n} {v : Fin n → ℕ} {u} (a th) (S1 S0 : Finset _) (hc :
    S0.card < S1.card) (h1 : ∀ p ∈ S1, p ∈ mc4_I v ∧ mc4_G th (mc4_y m u p) ∧ mc4_l u p = a + 1) (h0
    : ∀ p ∈ mc4_I v, mc4_G th (mc4_y m u p) → mc4_l u p = a → p ∈ S0) : ¬ mc4_W m v u := by
  classical exact fun y => not_lt.2 ((card_le_card fun p h => mem_filter.2 ⟨(h1 p h).1, (h1 p h).2⟩
    ).trans ((y a th).trans (card_le_card fun p h =>
      let ⟨s, g, l⟩ := mem_filter.1 h; h0 p s g l))) hc
private lemma mc4_O (m : ReadingMode) {n} {v : Fin n → ℕ} {u a q} (hq : q ∈ mc4_I v) (hl : mc4_l u q
    = a + 1) (ht : ∀ p ∈ mc4_I v, mc4_l u p = a → mc4_H (mc4_y m u p) (mc4_y m u q)) : ¬ mc4_W m v u
    :=
  mc4_B m a (mc4_y m u q) {q} ∅ (by simp)
    (fun _ h => by rw [Finset.mem_singleton.1 h]; exact ⟨hq, Or.inr ⟨rfl, le_rfl⟩, hl⟩)
    fun p s g l => by have := ht p s l; simp only [mc4_G, mc4_H] at g this; omega
private def mc4_u {n} (v w : Fin n → ℕ) (a : ℕ) := if a = 0 then 0 else if a = 1 then w else v
private def mc4_c {n} {v : Fin n → ℕ} {a b} (ba : b ≤ a) (hv : ∑ r, v r = a + b) (w : Fin n → ℕ) (hw
    : ∀ r, w r ≤ v r) (sw : ∑ r, w r = a) : mc4_C v (twoRowDiagram a b) :=
  ⟨mc4_u v w, rfl, fun i r => by rcases i with _ | _ | _ <;> simp [mc4_u, hw r], fun i => by
    rw [rowLen_twoRowDiagram ba]
    rcases i with _ | _ | _ <;> simp [mc4_u, Finset.sum_tsub_distrib, hw, hv, sw],
    2, fun i _ => by rcases i with _ | _ | _ <;> [omega; omega; rfl]⟩
private lemma mc4_2 {n} {v w : Fin n → ℕ} {p} (hp : p ∈ mc4_I v) : mc4_l (mc4_u v w) p = if p.2 ≤ w
    p.1 then 0 else 1 := by
  classical split_ifs with h
  · exact (dif_pos ⟨0, h⟩).trans (Nat.le_zero.1 (Nat.find_min' _ h))
  · have x : ∃ a, p.2 ≤ mc4_u v w (a + 1) p.1 := ⟨1, (mc4_p.1 hp).2⟩
    exact (dif_pos x).trans (le_antisymm (Nat.find_min' x (mc4_p.1 hp).2)
      (Nat.pos_of_ne_zero fun z => h (by have s := Nat.find_spec x; rwa [z] at s)))
open scoped Classical in
open Finset in
private lemma mc4_U (m : ReadingMode) {n} (v w : Fin n → ℕ) : mc4_W m v (mc4_u v w) ↔ ∀ th, ((mc4_I
    v).filter fun p => mc4_G th (mc4_y m (mc4_u v w) p) ∧ ¬ p.2 ≤ w p.1).card ≤ ((mc4_I v).filter
    fun p => mc4_G th (mc4_y m (mc4_u v w) p) ∧ p.2 ≤ w p.1).card := by
  have fc a (Q : Fin n × ℕ → Prop) (h : ∀ p : Fin n × ℕ, (if p.2 ≤ w p.1 then 0 else 1) = a ↔ Q p)
      (P : Fin n × ℕ → Prop) : filter (fun p => P p ∧ mc4_l (mc4_u v w) p = a) (mc4_I v) =
      filter (fun p => P p ∧ Q p) (mc4_I v) :=
    filter_congr fun p s => and_congr_right fun _ => mc4_2 s ▸ h p
  have e0 := fc 0 (fun p => p.2 ≤ w p.1) fun p => by by_cases h : p.2 ≤ w p.1 <;> simp [h]
  have e1 := fc 1 (fun p => ¬ p.2 ≤ w p.1) fun p => by by_cases h : p.2 ≤ w p.1 <;> simp [h]
  refine ⟨fun H th => by have h0 := H 0 th; rw [e0, e1] at h0; convert h0, fun H a th => ?_⟩
  rcases a with _ | a; · rw [e0, e1]; convert H th
  simp [fc (a + 2) (fun _ => False) fun p => by by_cases h : p.2 ≤ w p.1 <;> simp [h]]
open Finset in
private lemma mc4_K {n} {v w : Fin n → ℕ} (hw : ∀ r, w r ≤ v r) : ((mc4_I v).filter fun p => p.2 ≤ w
    p.1).card = ∑ r, w r ∧ ((mc4_I v).filter fun p => ¬ p.2 ≤ w p.1).card = ∑ r, v r - ∑ r, w r :=
    by
  have go (f : Fin n → ℕ) (hf : ∀ r, f r ≤ v r) :
      ((mc4_I v).filter fun p => p.2 ≤ f p.1).card = ∑ r, f r := by
    rw [show filter _ (mc4_I v) = univ.biUnion fun r => (Icc 1 (f r)).image (Prod.mk r) from
      ext fun ⟨r, k⟩ => by
        simp only [mem_filter, mc4_p, mem_biUnion, mem_univ, mem_image, mem_Icc, Prod.mk.injEq,
          true_and]; exact ⟨fun h => ⟨r, k, ⟨h.1.1, h.2⟩, rfl, rfl⟩,
            fun ⟨_, _, h, rfl, rfl⟩ => ⟨⟨h.1, h.2.trans (hf r)⟩, h.2⟩⟩,
      card_biUnion fun _ _ _ _ h => mc4_d h _ _]
    exact sum_congr rfl fun r _ => (mc4_i r _).trans (by simp)
  have cv := (filter_true_of_mem fun _ s => (mc4_p.1 s).2) ▸ go v fun _ => le_rfl
  refine ⟨go w hw, ?_⟩; rw [show filter _ (mc4_I v) = mc4_I v \ filter (fun p => p.2 ≤ w p.1)
      (mc4_I v) from ext fun _ => by simp only [mem_filter, mem_sdiff]; exact
        ⟨fun h => ⟨h.1, (h.2 ·.2)⟩, fun h => ⟨h.1, (h.2 ⟨h.1, ·⟩)⟩⟩,
    card_sdiff_of_subset (filter_subset _ _), cv, go w hw]
open scoped Classical in
open Finset in
private lemma mc4_X (m : ReadingMode) {n} {v w : Fin n → ℕ} (B : ℕ) (G : Finset (Fin n × ℕ))
    (hc : ((mc4_I v).filter fun p => ¬ p.2 ≤ w p.1).card ≤ G.card)
    (h1 : ∀ p ∈ mc4_I v, ¬ p.2 ≤ w p.1 → (mc4_y m (mc4_u v w) p).1 ≤ B)
    (h0 : ∀ p ∈ G, p ∈ mc4_I v ∧ p.2 ≤ w p.1 ∧ B < (mc4_y m (mc4_u v w) p).1) :
    mc4_W m v (mc4_u v w) := (mc4_U m v w).2 fun th => if h : B < th.1 then by
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun p s ⟨g, l⟩ => by
      have := h1 p s l; simp only [mc4_G] at g; omega)]; exact Nat.zero_le _
  else ((card_le_card fun _ x => mem_filter.2 ⟨(mem_filter.1 x).1, (mem_filter.1 x).2.2⟩).trans
    hc).trans (card_le_card fun p x => let ⟨s, l, _⟩ := h0 p x
      mem_filter.2 ⟨s, Or.inl (by omega), l⟩)
private lemma mc4_z {n} (r : Fin n) {k} (hk : 1 ≤ k) : mc4_h (0 : Fin n → ℕ) r k = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ => by simp; omega)
private def mc4_Q (m ex : ℕ) (i : Fin 3) := if i = 0 then m + ex else m
private def mc4_T (m ex : ℕ) :=
  { d : Fin 3 → ℕ // (∀ i, d i ≤ mc4_Q m ex i) ∧ d 0 + d 1 + d 2 = m + 1 }
private lemma mc4_P {m ex} (d : mc4_T m ex) : d.1 0 ≤ m + ex ∧ d.1 1 ≤ m ∧ d.1 2 ≤ m ∧ d.1 0 + d.1 1
    + d.1 2 = m + 1 :=
  ⟨d.2.1 0, d.2.1 1, d.2.1 2, d.2.2⟩
private def mc4_r {n} (hn : 3 ≤ n) (i : Fin 3) : Fin n := ⟨n - 3 + i.1, by have := i.2; omega⟩
private lemma mc4_J {n} (hn : 3 ≤ n) {r : Fin n} (h : n - 3 ≤ r.1) : ∃ i, r = mc4_r hn i :=
  ⟨⟨r.1 - (n - 3), by have := r.2; omega⟩, Fin.ext (by dsimp [mc4_r]; omega)⟩
private def mc4_f {n} (w : Fin 3 → ℕ) (r : Fin n) :=
  if r.1 = n - 3 then w 0 else if r.1 = n - 2 then w 1 else if r.1 = n - 1 then w 2 else 0
private lemma mc4_F {n} (hn : 3 ≤ n) (w : Fin 3 → ℕ) (i) : mc4_f w (mc4_r hn i) = w i := by
  rcases mc4_3 i with rfl | rfl | rfl <;> (dsimp [mc4_f, mc4_r]; split_ifs <;> first | rfl | omega)
private lemma mc4_Z {n} (w : Fin 3 → ℕ) {r : Fin n} (h : r.1 < n - 3) : mc4_f w r = 0 := by
  dsimp [mc4_f]; split_ifs <;> first | rfl | omega
open Finset in
private lemma mc4_n {n} (I : 3 ≤ n) (f : Fin n → ℕ) (z : ∀ r : Fin n, r.1 < n - 3 → f r = 0) : ∑ r,
    f r = f (mc4_r I 0) + f (mc4_r I 1) + f (mc4_r I 2) := by
  rw [← sum_subset (subset_univ {mc4_r I 0, mc4_r I 1, mc4_r I 2}) fun r _ h => z r (by
      simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff, mc4_r] at h; have := r.2; omega),
    sum_insert (by simp [mc4_r, Fin.ext_iff]), sum_insert (by simp [mc4_r, Fin.ext_iff]),
    sum_singleton, add_assoc]
private lemma mc4_j {n m ex} (hn : 3 ≤ n) {p : Fin n × ℕ} (hp : p ∈ mc4_I (mc4_f (mc4_Q m ex))) : ∃
    i, p.1 = mc4_r hn i ∧ 1 ≤ p.2 ∧ p.2 ≤ mc4_Q m ex i :=
  let ⟨k1, kv⟩ := mc4_p.1 hp
  let ⟨i, e⟩ := mc4_J hn (not_lt.1 fun l => by rw [mc4_Z _ l] at kv; omega)
  ⟨i, e, k1, by rwa [e, mc4_F hn] at kv⟩
private def mc4_w (m ex : ℕ) (d : Fin 3 → ℕ) (i) := mc4_Q m ex i - d i
private lemma mc4_4 {n m ex} (hn : 3 ≤ n) (hex : ex ≤ 1) (hm : 2 - ex ≤ m) (d : mc4_T m ex) : m + 1
    ≤ m + ex + m - 1 ∧ ∑ r : Fin n, mc4_f (mc4_Q m ex) r = m + ex + m - 1 + (m + 1) ∧ (∀ r : Fin n,
    mc4_f (mc4_w m ex d.1) r ≤ mc4_f (mc4_Q m ex) r) ∧ ∑ r : Fin n, mc4_f (mc4_w m ex d.1) r = m +
    ex + m - 1 := by
  have sf f : ∑ r : Fin n, mc4_f f r = f 0 + f 1 + f 2 := by
    rw [mc4_n hn _ fun _ => mc4_Z _]; simp only [mc4_F hn]
  have := mc4_P d; exact ⟨by omega, by rw [sf]; change m + ex + m + m = _; omega,
    fun _ => by dsimp [mc4_f, mc4_w]; split_ifs <;> simp,
    by rw [sf]; change m + ex - d.1 0 + (m - d.1 1) + (m - d.1 2) = _; omega⟩
open Finset in
private lemma mc4_5 {n : ℕ} (I : 3 ≤ n) (w : Fin 3 → ℕ) (i : Fin 3) {k : ℕ} (hk : 1 ≤ k) : mc4_t
    (mc4_f w) (mc4_r I i) k ≤ 2 ∧ (mc4_t (mc4_f w) (mc4_r I i) k = 2 ↔ ∀ j : Fin 3, j ≠ i → k ≤ w j
    + if i.1 < j.1 then 1 else 0) := by
  let P (j : Fin 3) := k ≤ w j + if i.1 < j.1 then 1 else 0
  rw [mc4_t, show filter _ univ = ((univ.erase i).filter P).image (mc4_r I) from ext fun r => by
      simp only [mem_filter, mem_image, mem_erase, mem_univ, true_and, and_true]
      refine ⟨fun h => ?_, fun ⟨j, ⟨ne, le⟩, e⟩ => ?_⟩
      · rcases mc4_J I (not_lt.1 fun l => h.elim (fun x => by rw [mc4_Z w l] at x; omega)
          fun x => by dsimp [mc4_r] at x; omega) with ⟨j, rfl⟩
        rw [mc4_F I] at h; dsimp [mc4_r] at h
        exact ⟨j, ⟨Fin.ne_of_val_ne (by omega), by dsimp [P]; split_ifs <;> omega⟩, rfl⟩
      · subst e; have := Fin.val_ne_of_ne ne; rw [mc4_F I]; dsimp [mc4_r, P] at le ⊢
        split_ifs at le <;> omega,
    card_image_of_injective _ fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))]
  have ce : ((univ : Finset (Fin 3)).erase i).card = 2 := by simp
  have s := filter_subset P (univ.erase i)
  exact ⟨ce ▸ card_le_card s, fun c j h => ((@mem_filter _ P _ _ _).1 (by
      rw [eq_of_subset_of_card_le s (ce.trans c.symm).le]; exact mem_erase.2 ⟨h, mem_univ j⟩)).2,
    fun h => (congrArg card (filter_true_of_mem fun j x => h j (mem_erase.1 x).1)).trans ce⟩
private lemma mc4_v {n m ex : ℕ} (hn : 3 ≤ n) (hex : ex ≤ 1) (i : Fin 3) {k : ℕ} (k1 : 1 ≤ k) (kv :
    k ≤ mc4_Q m ex i) : mc4_t (mc4_f (mc4_Q m ex)) (mc4_r hn i) k = 2 :=
  (mc4_5 hn _ i k1).2.2 fun j hj => by
    rcases mc4_3 i with rfl | rfl | rfl <;> rcases mc4_3 j with rfl | rfl | rfl <;>
      simp [mc4_Q] at hj kv ⊢ <;> omega
open Finset in
private lemma mc4_Y {n m ex : ℕ} (O : 3 ≤ n) (J : ex ≤ 1) (hm : 2 - ex ≤ m) (d : mc4_T m ex) :
    let v := mc4_f (n := n) (mc4_Q m ex); let u := mc4_u v (mc4_f (mc4_w m ex d.1))
    ¬ mc4_W .colTail v u ∧ ¬ mc4_W .colHead v u ∧ ¬ mc4_W .diag v u ∧
      (mc4_W .rowHead v u ↔ d.1 (if ex = 0 then 2 else 0) = 0) := by
  classical
  intro v u; have pd := mc4_P d; have m1 : 1 ≤ m := by omega
  have : n ≤ m * n := by simpa using Nat.mul_le_mul_right n m1
  have mn : (m + 1) * n = m * n + n := by rw [Nat.add_mul, one_mul]
  have Q (i : Fin 3) {k} (hk : 1 ≤ k) : (k - 1) * n + (mc4_r O i).1 + 3 = k * n + i.1 := by
    have := mc4_k (n := n) hk; dsimp [mc4_r]; omega
  let I (i : Fin 3) : Fin n × ℕ := (mc4_r O i, mc4_Q m ex i)
  have U i : 1 ≤ (I i).2 := by dsimp [I, mc4_Q]; split_ifs <;> omega
  have Z i : I i ∈ mc4_I v := mc4_p.2 ⟨U i, (mc4_F O (mc4_Q m ex) i).symm.le⟩
  have P i (h : 1 ≤ d.1 i) : mc4_l u (I i) = 1 := (mc4_2 (Z i)).trans
    (if_neg (by have := U i; dsimp [I] at this ⊢; rw [mc4_F, mc4_w]; omega))
  have K {p} (X : p ∈ mc4_I v) (hl : mc4_l u p = 0) : ∃ i, p.1 = mc4_r O i ∧
      p.2 ≤ mc4_Q m ex i - d.1 i ∧ (p.2 - 1) * n + p.1.1 + 3 = p.2 * n + i.1 ∧
      (mc4_y .colTail u p).1 ≤ p.2 * n + i.1 ∧ mc4_h (u 0) p.1 p.2 = 0 := by
    rcases mc4_j O X with ⟨i, er, D, _⟩; have := (mc4_5 O (mc4_w m ex d.1) i D).1
    have h := (mc4_2 (w := mc4_f (mc4_w m ex d.1)) X).symm.trans hl; rw [er, mc4_F, mc4_w] at h
    exact ⟨i, er, not_lt.1 fun g => (by rw [if_neg (not_le_of_gt g)] at h; cases h), er ▸ Q i D,
      by have := Q i D; have : mc4_t (u 1) (mc4_r O i) p.2 ≤ 2 := (mc4_5 O (mc4_w m ex d.1) i D).1
         simp only [mc4_y, hl, zero_add, er]; omega,
      mc4_z _ D⟩
  let c : Fin 3 := if ex = 0 then 2 else 0
  have V (hc : d.1 c = 0) (i : Fin 3) (A : i ≠ c) {k} (_ : k ≤ m) :
      1 ≤ mc4_h (u 1) (mc4_r O i) k := card_pos.2 ⟨mc4_r O c, mem_filter.2 ⟨mem_univ _, by
    have := Fin.val_ne_of_ne A; change (_ ∧ _ < mc4_f _ _) ∨ (_ ∧ _ ≤ mc4_f _ _)
    rw [mc4_F, mc4_w, hc, Nat.sub_zero]; clear K P Z U Q
    rcases mc4_x J with rfl | rfl <;> (dsimp [mc4_r, mc4_Q, c] at *; omega)⟩⟩
  have rt md (N : 1 ≤ d.1 c) (Y : md = .colHead ∨ md = .rowHead ∨
      ex = 1 ∧ (md = .colTail ∨ md = .diag)) : ¬ mc4_W md v u := by
    have M := P c N; have kc := Q c (U c)
    have L : mc4_h (u 1) (I c).1 (I c).2 = 0 := card_eq_zero.2 (filter_eq_empty_iff.2
      fun r _ h => by
        change (_ ∧ _ < mc4_f _ r) ∨ (_ ∧ _ ≤ mc4_f _ r) at h
        by_cases l : r.1 < n - 3; · rw [mc4_Z _ l] at h; have := U c; omega
        rcases mc4_J O (not_lt.1 l) with ⟨j, rfl⟩; rw [mc4_F] at h; clear V K P Z U Q M kc
        rcases mc4_x J with rfl | rfl <;> rcases mc4_3 j with rfl | rfl | rfl <;>
          (dsimp [I, mc4_r, mc4_w, mc4_Q, c] at h; omega))
    refine mc4_O md (Z c) M fun p X hl => ?_
    rcases K X hl with ⟨j, _, C, kp, ct, h0⟩; have := j.2; clear V K P Z
    have lt : p.2 * n + j.1 < (I c).2 * n + c.1 ∧ p.2 ≤ m := by
      by_cases e : j = c
      · subst e; have := mc4_k (n := n) (U c); have le : p.2 ≤ (I c).2 - 1 := by dsimp [I]; omega
        have := Nat.mul_le_mul_right n le
        exact ⟨by omega, le.trans (by dsimp [I, mc4_Q, c]; split_ifs <;> omega)⟩
      · have pm : p.2 ≤ m := by dsimp [mc4_Q, c] at C e; split_ifs at C e <;> omega
        have := Nat.mul_le_mul_right n pm; have := Fin.val_ne_of_ne e
        exact ⟨by rcases mc4_x J with rfl | rfl <;> (dsimp [I, mc4_Q, c] at *; omega), pm⟩
    have := lt.1; rcases Y with rfl | rfl | ⟨rfl, rfl | rfl⟩
    · exact Or.inl (by simp only [mc4_y, hl, M, h0, L]; dsimp only [I] at *; omega)
    · dsimp only [I] at *; simp only [mc4_y, hl, M, h0, L]; exact Or.inr ⟨rfl, by omega⟩
    · have tr : mc4_t (u (1 + 1)) (I c).1 (I c).2 = 2 := mc4_v O J c (U c) le_rfl
      have := Nat.mul_le_mul_right n lt.2; simp only [mc4_y, M, tr]
      have hc0 : c = 0 := if_neg one_ne_zero; rw [hc0] at kc tr ⊢
      exact Or.inl (by change (mc4_y .colTail u p).1 < _
                       simp only [I, mc4_Q, ↓reduceIte, Fin.val_zero] at kc ⊢; omega)
    · exact Or.inl (Nat.lt_succ_of_le lt.2)
  have rp md (q : Fin 3) (dx : ∀ x ≠ q, 1 ≤ d.1 x) (q1 : ex = 1 → q = 0)
      (Y : md = .colTail ∨ md = .diag ∨ md = .colHead ∧ q = c ∧ d.1 c = 0) : ¬ mc4_W md v u := by
    clear rt; let th := match md with
      | .colTail => (m * n + ex, 0) | .colHead => (m * n + ex - 2, 0) | _ => (m, n - 3 + ex)
    refine mc4_B md 0 th ((univ.erase q).image I) {I q}
      (by rw [card_image_of_injective _ fun _ _ e => Fin.ext (Nat.add_left_cancel
            (congrArg (·.1.1) e))]; simp) (fun _ h => ?_)
      fun p X hg hl => mem_singleton.2 (by_contra fun np => ?_)
    · rcases mem_image.1 h with ⟨x, hx, rfl⟩; have B := (mem_erase.1 hx).1
      have px : (I x).2 = m ∧ ex ≤ x.1 := by
        rcases mc4_x J with rfl | rfl
        · exact ⟨by dsimp [I, mc4_Q]; split_ifs <;> rfl, Nat.zero_le _⟩
        · exact ⟨if_neg fun z => B (z.trans (q1 rfl).symm),
            Nat.pos_of_ne_zero (Fin.val_ne_of_ne (q1 rfl ▸ B))⟩
      have := Q x m1; have lx := P x (dx x B); refine ⟨Z x, ?_, lx⟩
      rcases Y with rfl | rfl | ⟨rfl, rfl, hc⟩
      · have tr : mc4_t (u (1 + 1)) (I x).1 (I x).2 = 2 := mc4_v O J x (U x) le_rfl
        simp only [th, mc4_y, mc4_G, lx, tr]; rw [px.1]; have := px.2; dsimp only [I]; omega
      · exact Or.inr ⟨px.1.symm, by dsimp [mc4_y, th, I, mc4_r]; omega⟩
      · have := V hc x B le_rfl; simp only [th, mc4_y, mc4_G, lx, px.1]; dsimp only [I]; omega
    · rcases K X hl with ⟨j, er, C, _, _, h0⟩; have := j.2; clear V K Z U Q
      have lt : p.2 < mc4_Q m ex j := lt_of_le_of_ne (C.trans (Nat.sub_le _ _)) fun ek => by
        have ep : p = I j := Prod.ext er ek
        have := P j (dx j fun e => np (e ▸ ep)); rw [ep] at hl; omega
      have : p.2 * n + j.1 < m * n + ex ∧ (p.2 < m ∨ p.2 = m ∧ j.1 < ex) := by
        clear P dx np; by_cases h : j = 0 ∧ ex = 1
        · rcases h with ⟨rfl, rfl⟩; have pm : p.2 ≤ m := by dsimp [mc4_Q] at lt; omega
          have := Nat.mul_le_mul_right n pm; have : (0 : Fin 3).1 = 0 := rfl; omega
        · have pm : p.2 ≤ m - 1 := by dsimp [mc4_Q] at lt; split_ifs at lt <;> omega
          have := mc4_k (n := n) m1; have := Nat.mul_le_mul_right n pm; omega
      rcases Y with rfl | rfl | ⟨rfl, _⟩ <;> [skip; simp only [mc4_y, er, mc4_r] at hg;
        simp only [mc4_y, hl, h0] at hg] <;> (simp only [th, mc4_G] at hg; omega)
  by_cases N : 1 ≤ d.1 c
  · have cd md (h : md = .colTail ∨ md = .diag) := (mc4_x J).elim
      (fun e => rp md (if 1 ≤ d.1 0 then 1 else 0) (fun x hx => by
        rcases mc4_3 x with rfl | rfl | rfl <;>
          (dsimp [c] at N; rw [if_pos e] at N; split_ifs at hx <;> omega))
        (fun _ => by omega) (h.imp_right Or.inl)) fun e => rt md N (Or.inr (Or.inr ⟨e, h⟩))
    exact ⟨cd _ (Or.inl rfl), rt _ N (Or.inl rfl), cd _ (Or.inr rfl),
      fun h => (rt _ N (Or.inr (Or.inl rfl)) h).elim,
      fun h => absurd h (by dsimp only [c] at N; omega)⟩
  · have z : d.1 c = 0 := by omega
    have g md := rp md c (fun x hx => by rcases mc4_x J with rfl | rfl <;>
        (rcases mc4_3 x with rfl | rfl | rfl <;> (dsimp [c] at z hx; omega)))
      fun e => by simp [c, e]
    refine ⟨g _ (Or.inl rfl), g _ (Or.inr (Or.inr ⟨rfl, rfl, z⟩)), g _ (Or.inr (Or.inl rfl)),
      fun _ => z, fun _ => ?_⟩; clear g rp rt K P Z U Q
    rcases mc4_4 (n := n) O J hm d with ⟨_, sv, hw, sw⟩; rcases mc4_K hw with ⟨c0, c1⟩
    exact mc4_X .rowHead (n - 1) ((mc4_I v).filter fun p => p.2 ≤ mc4_f (mc4_w m ex d.1) p.1)
      (by rw [c0, c1, sv, sw]; omega) (fun p X hl => by
        rcases mc4_j O X with ⟨i, er, _, kv⟩; change (mc4_y .rowHead u p).1 ≤ _
        rw [mc4_y, (mc4_2 X).trans (if_neg hl), er]; rw [er, mc4_F, mc4_w] at hl
        have A : i ≠ c := fun e => hl (by rw [e, z, Nat.sub_zero]; exact e ▸ kv)
        have := V z i A (k := p.2) (by dsimp [mc4_Q, c] at kv A; split_ifs at kv A <;> omega)
        dsimp only; omega)
      fun p x => let ⟨s, l⟩ := mem_filter.1 x; ⟨s, l, by
        change _ < (mc4_y .rowHead u p).1; have hz : mc4_h (u 0) p.1 p.2 = 0 :=
          mc4_z p.1 (mc4_p.1 s).1; rw [mc4_y, (mc4_2 s).trans (if_pos l), hz]; dsimp only; omega⟩
private def mc4_A (m ex : ℕ) (d : Fin 3 → ℕ) : Prop :=
  if ex = 0 then 3 * (d 1 + d 2) ≤ m + 1 ∨ 3 * (d 0 + d 2) ≤ m ∨ 3 * (d 0 + d 1) ≤ m - 1
  else 3 * (d 1 + d 2) ≤ m - 1 ∨ 3 * (d 0 + d 2) ≤ m + 1 ∨ 3 * (d 0 + d 1) ≤ m
open Finset in
private lemma mc4_R {n m ex : ℕ} (J : 3 ≤ n) (V : ex ≤ 1) (hm : 2 - ex ≤ m) (d : mc4_T m ex) :
    mc4_W .rowTail (mc4_f (n := n) (mc4_Q m ex))
      (mc4_u (mc4_f (mc4_Q m ex)) (mc4_f (mc4_w m ex d.1))) ↔ mc4_A m ex d.1 := by
  classical
  have pd := mc4_P d; let v := mc4_f (n := n) (mc4_Q m ex); let w := mc4_w m ex d.1
  let I := mc4_f (n := n) w; let u := mc4_u v I
  rcases mc4_4 (n := n) J V hm d with ⟨ba, sv, hw, sw⟩; rcases mc4_K hw with ⟨c0, Z⟩
  rw [sw] at c0 Z; rw [sv, Nat.add_sub_cancel_left] at Z
  let X := (mc4_I v).filter fun p => p.2 ≤ I p.1
  let U := X.filter fun p => mc4_t I p.1 p.2 = 2
  have P {p} (s : p ∈ mc4_I v) : mc4_t v p.1 p.2 = 2 ∧ mc4_t I p.1 p.2 ≤ 2 :=
    let ⟨i, e, O, kv⟩ := mc4_j J s; ⟨e ▸ mc4_v J V i O kv, e ▸ (mc4_5 J w i O).1⟩
  have hi : mc4_W .rowTail v u ↔ U.card ≤ m + ex - 2 := by
    have : (X \ U).card = m + ex + m - 1 - U.card ∧ U.card ≤ m + ex + m - 1 :=
      ⟨(card_sdiff_of_subset (filter_subset _ X)).trans (by rw [c0]),
        c0 ▸ card_le_card (filter_subset _ X)⟩
    rw [show U.card ≤ m + ex - 2 ↔ m + 1 ≤ (X \ U).card by omega]
    refine ⟨fun H => ?_, fun hge => mc4_X .rowTail (n - 2) (X \ U) (Z.symm ▸ hge)
      (fun p s l => by rw [mc4_y, (mc4_2 (w := I) s).trans (if_neg l)]; have := (P s).1
                       change n - mc4_t v p.1 p.2 ≤ _; omega) fun p x => by
        rcases mem_sdiff.1 x with ⟨p0, nz⟩; rcases mem_filter.1 p0 with ⟨s, l⟩
        have := lt_of_le_of_ne (P s).2 fun e => nz (mem_filter.2 ⟨p0, e⟩); exact ⟨s, l, by
          rw [mc4_y, (mc4_2 s).trans (if_pos l)]; change _ < _ - mc4_t I _ _; omega⟩⟩
    rcases exists_min_image ((mc4_I v).filter fun p => ¬ p.2 ≤ I p.1)
      (fun p => (p.2 - 1) * n + p.1.1 + 3) (card_pos.1 (by rw [Z]; omega)) with ⟨q, qF, mn⟩
    rcases mem_filter.1 qF with ⟨qS, lq⟩; rw [← Z]
    refine ((card_le_card fun x hx => ?_).trans ((mc4_U .rowTail v I).1 H
      (n - 2, (q.2 - 1) * n + q.1.1 + 3))).trans (card_le_card fun p hp => ?_)
    · rcases mem_filter.1 hx with ⟨xS, lx⟩; have := mn x hx
      have t : mc4_t (mc4_u v I (1 + 1)) x.1 x.2 = 2 := (P xS).1
      have l1 := (mc4_2 (v := v) (w := I) xS).trans (if_neg lx)
      exact mem_filter.2 ⟨xS, Or.inr ⟨by simp [mc4_y, l1, t], by simp [mc4_y, l1, t]; omega⟩, lx⟩
    · rcases mem_filter.1 hp with ⟨pS, hg, N⟩
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨pS, N⟩, fun hz => ?_⟩
      rcases mc4_j J pS with ⟨A, ep, O, _⟩; rcases mc4_j J qS with ⟨iq, eq, _, _⟩
      have := A.2; have l0 := (mc4_2 (v := v) (w := I) pS).trans (if_pos N)
      have L : mc4_t (mc4_u v I 1) p.1 p.2 = 2 := (mem_filter.1 hz).2
      simp only [mc4_y, mc4_G, l0, zero_add, L] at hg; rw [ep, eq] at hg
      dsimp only [mc4_r] at hg; change p.2 ≤ mc4_f w p.1 at N; change ¬ q.2 ≤ mc4_f w q.1 at lq
      rw [ep, mc4_F] at N; rw [eq, mc4_F] at lq
      have hj := (mc4_5 J w A O).2.1 (ep ▸ L); clear H mn P Z c0 sw hw sv ba
      rcases (if e : iq = A then Or.inl (by subst e; omega) else by
        have := hj iq e; split_ifs at this <;> omega : p.2 < q.2 ∨ p.2 = q.2 ∧ A.1 < iq.1)
        with l | ⟨e, _⟩ <;> [have := mc4_m (n := n) O l; rw [e] at hg] <;> omega
  let Y (i : Fin 3) := min (w 0) (min (w 1 + if i.1 < 1 then 1 else 0)
    (w 2 + if i.1 < 2 then 1 else 0))
  have ci i k : k ≤ Y i ↔ k ≤ w i ∧ ∀ j : Fin 3, j ≠ i → k ≤ w j + if i.1 < j.1 then 1 else 0 := by
    dsimp only [Y]; rw [le_min_iff, le_min_iff, show (k ≤ w i ∧ ∀ j : Fin 3, j ≠ i →
        k ≤ w j + if i.1 < j.1 then 1 else 0) ↔ ∀ j : Fin 3, k ≤ w j + if i.1 < j.1 then 1 else 0
      from ⟨fun ⟨a, b⟩ j => if h : j = i then by subst h; simpa using a else b j h,
        fun h => ⟨by simpa using h i, fun j _ => h j⟩⟩]
    exact ⟨fun ⟨a, b, c⟩ j => by
        rcases mc4_3 j with rfl | rfl | rfl <;> [simpa using a; exact b; exact c],
      fun h => ⟨by simpa using h 0, h 1, h 2⟩⟩
  have cZ : U.card = Y 0 + Y 1 + Y 2 := by
    rw [show U = univ.biUnion fun i => (Icc 1 (Y i)).image (Prod.mk (mc4_r J i)) from
      ext fun ⟨r, k⟩ => by
        simp only [U, X, mem_filter, mem_biUnion, mem_univ, mem_image, mem_Icc, Prod.mk.injEq,
          true_and]; exact ⟨fun ⟨⟨s, l⟩, L⟩ => by
          rcases mc4_j J s with ⟨i, e, O, _⟩; have Q : r = mc4_r J i := e
          exact ⟨i, k, ⟨O, (ci i k).2 ⟨by change k ≤ mc4_f w r at l; rwa [Q, mc4_F] at l,
            (mc4_5 J w i O).2.1 (Q ▸ L)⟩⟩, Q.symm, rfl⟩,
          fun ⟨i, _, ⟨O, kc⟩, Q, rfl⟩ => by
            rcases Q with rfl; rcases (ci i k).1 kc with ⟨kw, hj⟩
            exact ⟨⟨mc4_p.2 ⟨O, by dsimp [v]; rw [mc4_F]; exact kw.trans (Nat.sub_le _ _)⟩,
              by dsimp [I]; rwa [mc4_F]⟩, (mc4_5 J w i O).2.2 hj⟩⟩,
      card_biUnion fun _ _ _ _ h => mc4_d (fun e => h (Fin.ext (Nat.add_left_cancel
        (congrArg Fin.val e)))) _ _, show (univ : Finset (Fin 3)) = {0, 1, 2} from
        eq_univ_of_card _ rfl, sum_insert (by simp), sum_insert (by simp), sum_singleton, add_assoc]
    simp only [mc4_i, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hi, cZ]; set x := m + ex - d.1 0; set y := m - d.1 1; set z := m - d.1 2; set K := m + ex
  have M (a b c : ℕ) : min a (min b c) ≤ a ∧ min a (min b c) ≤ b ∧ min a (min b c) ≤ c ∧
      (∀ q, q ≤ a → q ≤ b → q ≤ c → q ≤ min a (min b c)) :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), fun _ p q r => le_min p (le_min q r)⟩
  change min x (min (y + 1) (z + 1)) + min x (min y (z + 1)) + min x (min y z) ≤ K - 2 ↔ _
  have m0 := M x (y + 1) (z + 1); have m1 := M x y (z + 1); have m2 := M x y z
  clear M cZ Y ci hi P U X Z c0 sw hw sv ba u I w v J
  refine ⟨fun _ => by_contra fun g => ?_, fun h => ?_⟩
  · have : K ≤ 3 * x + 1 ∧ K ≤ 3 * y + 2 ∧ K ≤ 3 * z + 3 := by
      rcases mc4_x V with rfl | rfl <;> (dsimp [mc4_A] at g; omega)
    have := m0.2.2.2 ((K + 1) / 3) (by omega) (by omega) (by omega)
    have := m1.2.2.2 (K / 3) (by omega) (by omega) (by omega)
    have := m2.2.2.2 ((K - 1) / 3) (by omega) (by omega) (by omega); omega
  · rcases (by rcases mc4_x V with rfl | rfl <;> (dsimp [mc4_A] at h; omega) :
      3 * x + 2 ≤ K ∨ 3 * y + 3 ≤ K ∨ 3 * z + 4 ≤ K) with _ | _ | _ <;> omega
open Finset in
private lemma mc4_D {m ex : ℕ} (J : ex ≤ 1) (hm : 2 - ex ≤ m) : Nat.card (mc4_T m ex) = (m + 3) * (m
    + 2) / 2 - (3 - ex) ∧ Nat.card { d : mc4_T m ex // d.1 (if ex = 0 then 2 else 0) = 0 } = m ∧
    Nat.card { d : mc4_T m ex // mc4_A m ex d.1 } = m * (m + 7) / 6 - (1 - ex) := by
  classical
  let I t := (range (t + 1) ×ˢ range (t + 1)).filter fun p => 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ t
  have O {t} {p : ℕ × ℕ} : p ∈ I t ↔ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ t := by
    simp only [I, mem_filter, mem_product, mem_range]; omega
  have Q t : (I (t + 1)).card = (I t).card + t + 2 := by
    rw [show I (t + 1) = I t ∪ (range (t + 2)).image fun i => (i, t + 1 - i) from ext fun p => by
        simp only [mem_union, O, mem_image, mem_range, Prod.ext_iff]
        exact ⟨fun h => if l : p.1 + p.2 ≤ t then Or.inl ⟨h.1, l⟩
          else Or.inr ⟨p.1, by omega, rfl, by omega⟩, by rintro (h | ⟨_, _, rfl, _⟩) <;> omega⟩,
      card_union_of_disjoint (disjoint_left.2 fun _ a b => by
        rcases mem_image.1 b with ⟨_, _, rfl⟩; have := O.1 a; omega),
      card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).1, card_range, add_assoc]
  have Z t : (I t).card = (t + 2) * (t + 1) / 2 - 1 := by
    suffices 2 * ((I t).card + 1) = (t + 2) * (t + 1) by omega
    induction t with | zero => simp [I] | succ t ih =>
      rw [Q, show (t + 3) * (t + 2) = (t + 2) * (t + 1) + 2 * (t + 2) by
        rw [mul_comm (t + 2) (t + 1), ← Nat.add_mul]]; omega
  have c6 : (I ((m + 1) / 3)).card + (I (m / 3)).card + (I ((m - 1) / 3)).card =
      m * (m + 7) / 6 - 1 ∧ 1 ≤ m * (m + 7) / 6 := by
    let F k := (I ((k + 2) / 3)).card + (I ((k + 1) / 3)).card + (I (k / 3)).card
    have go k : 6 * (F k + 1) + (if k % 3 = 0 then 2 else 0) = (k + 1) * (k + 8) := by
      induction k with | zero => simp [F, Z] | succ k ih =>
        have s : F (k + 1) = F k + k / 3 + 2 := by
          dsimp only [F]; rw [Nat.add_div_right k (by omega : 0 < 3), Q,
            show k + 1 + 1 = k + 2 from rfl]; omega
        have e : (k + 1 + 1) * (k + 1 + 8) = (k + 1) * (k + 8) + 2 * k + 10 := by
          rw [show k + 1 + 8 = k + 8 + 1 by omega, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
          omega
        rw [s, e]; generalize F k = a, (k + 1) * (k + 8) = b at ih ⊢; clear s e Z Q F O I
        split_ifs at ih ⊢ <;> omega
    have h := go (m - 1); dsimp only [F] at h
    rw [show m - 1 + 2 = m + 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ m),
      show m - 1 + 8 = m + 7 by omega] at h
    generalize (I ((m + 1) / 3)).card + (I (m / 3)).card + (I ((m - 1) / 3)).card = a at h ⊢
    clear go Z Q F O I; split_ifs at h <;> exact ⟨by omega, by omega⟩
  let U (p : ℕ × ℕ) (i : Fin 3) := if i = 0 then p.1 else if i = 1 then p.2 else m + 1 - p.1 - p.2
  have ef (d : mc4_T m ex) : U (d.1 0, d.1 1) = d.1 := funext fun i => by
    have := d.2.2; rcases mc4_3 i with rfl | rfl | rfl <;> first | rfl | (dsimp [U]; omega)
  let B x := if x = 0 then ((I (m + 1)).erase (0, m + 1)).erase (m + 1, 0)
    else (I (m + 1)).erase (0, m + 1)
  have V {x p} (hx : x ≤ 1) :
      p ∈ B x ↔ p.1 ≤ m + x ∧ p.2 ≤ m ∧ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m + 1 := by
    rcases mc4_x hx with rfl | rfl <;>
      (simp only [B, ↓reduceIte, one_ne_zero, mem_erase, O, ne_eq, Prod.ext_iff]; omega)
  have fB (P : (Fin 3 → ℕ) → Prop) : Nat.card { d : mc4_T m ex // P d.1 } =
      ((B ex).filter fun p => P (U p)).card := (Nat.card_congr
    ⟨fun ⟨d, h⟩ => ⟨(d.1 0, d.1 1), mem_filter.2 ⟨(V J).2 (by have := mc4_P d; omega),
      (ef d).symm ▸ h⟩⟩, fun ⟨p, h⟩ =>
      ⟨⟨U p, fun i => by have := (V J).1 (mem_filter.1 h).1
                         rcases mc4_3 i with rfl | rfl | rfl <;> (dsimp [U, mc4_Q]; omega),
        by have := (V J).1 (mem_filter.1 h).1; dsimp [U]; omega⟩, (mem_filter.1 h).2⟩,
     fun _ => Subtype.ext (Subtype.ext (ef _)),
     fun ⟨_, _⟩ => Subtype.ext (Prod.ext rfl (by simp only [U, one_ne_zero, ↓reduceIte]))⟩).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
  have u0 a b c (h : a ≤ m + 1 ∧ b ≤ m + 1 ∧ c ≤ m + 1 ∧ a + b + c = 3 * m) :
      ((B 0).filter fun p => 3 * (p.2 + (m + 1 - p.1 - p.2)) ≤ a ∨
        3 * (p.1 + (m + 1 - p.1 - p.2)) ≤ b ∨ 3 * (p.1 + p.2) ≤ c).card =
      (I (a / 3)).card + (I (b / 3)).card + (I (c / 3)).card := by
    let Y (p : ℕ × ℕ) := (m + 1 - p.1 - p.2, p.1); let X (p : ℕ × ℕ) := (p.1, m + 1 - p.1 - p.2)
    have dj r g (hg : ∀ p : ℕ × ℕ, p.1 + p.2 ≤ m + 1 → (g p).1 + (g p).2 = m + 1 - p.2)
        (_ : r / 3 + c / 3 ≤ m) : Disjoint ((I (r / 3)).image g) (I (c / 3)) :=
      disjoint_left.2 fun _ x y => by
        rcases mem_image.1 x with ⟨p, s, rfl⟩; have := O.1 s; have := O.1 y
        have := hg p (by omega); omega
    rw [show filter _ (B 0) = (I (a / 3)).image Y ∪ (I (b / 3)).image X ∪ I (c / 3) from
      ext fun ⟨x, y⟩ => by
        simp only [mem_filter, V (Nat.zero_le 1), mem_union, mem_image, O, Y, X, Prod.mk.injEq]
        exact ⟨by rintro ⟨_, l | l | l⟩ <;> [exact Or.inl (Or.inl ⟨(y, m + 1 - x - y), by omega⟩);
            exact Or.inl (Or.inr ⟨(x, m + 1 - x - y), by omega⟩); exact Or.inr (by omega)],
          by rintro ((⟨⟨_, _⟩, _, rfl, rfl⟩ | ⟨⟨_, _⟩, _, rfl, rfl⟩) | _) <;> omega⟩,
      card_union_of_disjoint (disjoint_union_left.2 ⟨dj a Y (fun _ _ => by dsimp [Y]; omega)
        (by omega), dj b X (fun _ _ => by dsimp [X]; omega) (by omega)⟩),
      card_union_of_disjoint (disjoint_left.2 fun _ x y => by
        rcases mem_image.1 x with ⟨_, s, rfl⟩; rcases mem_image.1 y with ⟨_, t, e⟩
        have := O.1 s; have := O.1 t; simp only [Y, X, Prod.mk.injEq] at e; omega),
      card_image_of_injOn fun ⟨_, _⟩ s ⟨_, _⟩ t e => by
        have := O.1 s; have := O.1 t; simp only [Y, Prod.mk.injEq] at e ⊢; omega,
      card_image_of_injOn fun ⟨_, _⟩ s ⟨_, _⟩ t e => by
        have := O.1 s; have := O.1 t; simp only [X, Prod.mk.injEq] at e ⊢; omega]
  refine ⟨((Nat.card_congr ⟨fun d => (⟨d, trivial⟩ : { d : mc4_T m ex // True }), Subtype.val,
      fun _ => rfl, fun _ => rfl⟩).trans ((fB fun _ => True).trans
      (congrArg card (a₂ := B ex) (ext fun _ => by simp only [mem_filter, and_true])))).trans (by
    have z1 : #(I (m + 1)) = (m + 3) * (m + 2) / 2 - 1 := Z (m + 1)
    rcases mc4_x J with rfl | rfl <;> simp only [B, ↓reduceIte, one_ne_zero] <;>
      [rw [card_erase_of_mem (by simp [O]), card_erase_of_mem (by simp [O]), z1];
       rw [card_erase_of_mem (by simp [O]), z1]] <;> omega),
    (fB fun f => f (if ex = 0 then 2 else 0) = 0).trans ?_, (fB (mc4_A m ex)).trans ?_⟩
  all_goals have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by omega)
  all_goals have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
  · let g i := if ex = 0 then (i, m + 1 - i) else (0, i)
    refine (congrArg card (ext fun ⟨x, y⟩ => ?_)).trans
      ((card_image_of_injective (Icc 1 m) (f := g) fun _ _ e => by
        dsimp [g] at e; split_ifs at e <;>
          [exact (Prod.mk.inj e).1; exact (Prod.mk.inj e).2]).trans (by simp))
    rcases mc4_x J with rfl | rfl <;> (simp only [mem_filter, V J, U, g, h20, h21, ↓reduceIte,
      one_ne_zero, mem_image, mem_Icc, Prod.mk.injEq]; exact
      ⟨fun _ => ⟨if x = 0 then y else x, by split_ifs <;> omega, by split_ifs <;> omega⟩,
        fun ⟨_, _, _, _⟩ => by omega⟩)
  · rcases mc4_x J with rfl | rfl
    · exact (congrArg card (filter_congr fun p _ => by
        simp only [mc4_A, U, ↓reduceIte, one_ne_zero, h20, h21])).trans
        ((u0 (m + 1) m (m - 1) (by omega)).trans c6.1)
    rw [congrArg card (show filter (fun p => mc4_A m 1 (U p)) (B 1) = insert (m + 1, 0)
        (filter (fun p => 3 * (p.2 + (m + 1 - p.1 - p.2)) ≤ m - 1 ∨
          3 * (p.1 + (m + 1 - p.1 - p.2)) ≤ m + 1 ∨ 3 * (p.1 + p.2) ≤ m) (B 0)) from ext fun _ => by
      simp only [mem_insert, mem_filter, V (Nat.zero_le 1), V J, mc4_A, one_ne_zero,
        h20, h21, ↓reduceIte, U, Prod.ext_iff]; omega),
      card_insert_of_notMem (by simp [V (Nat.zero_le 1)]), u0 _ _ _ (by omega)]; omega
open Finset in
private lemma threeRunner_exact_yamanouchi {n m ex : ℕ} (hn : 3 ≤ n) (hex : ex ≤ 1)
    (hm : 2 - ex ≤ m) :
    let q₀ := m + ex
    let v : Fin n → ℕ := fun r =>
      if r.1 = n - 3 then q₀ else if r.1 = n - 2 ∨ r.1 = n - 1 then m else 0
    let lam : YoungDiagram := if ex = 0 then rectDiagram 3 (m * n) else extinctionShape n m
    let gam : YoungDiagram := twoRowDiagram (q₀ + m - 1) (m + 1)
    let quot : Fin n → YoungDiagram := fun r => rectDiagram 1 (v r)
    HasEmptyNCore n lam ∧
    IsNQuotient n lam quot ∧
    lam.cells.card = (3 * m + ex) * n ∧
    (∃ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c ∧ c gam = m - 1 + ex) ∧
    Nat.card (RibbonTableau n lam gam) = (m + 3) * (m + 2) / 2 - (3 - ex) ∧
    yamanouchiCard .colTail n lam gam = 0 ∧
    yamanouchiCard .colHead n lam gam = 0 ∧
    yamanouchiCard .diag n lam gam = 0 ∧
    yamanouchiCard .rowHead n lam gam = m ∧
    yamanouchiCard .rowTail n lam gam = m * (m + 7) / 6 - (1 - ex) := by
  classical
  intro q₀ v lam gam quot; have n1 : 1 ≤ n := by omega
  let v' := mc4_f (n := n) (mc4_Q m ex); have ve : v = v' := funext fun r => by
    dsimp [v, v', mc4_f, mc4_Q, q₀]; split_ifs <;> first | rfl | omega
  have mn : (m + 1) * n = m * n + n := by rw [Nat.add_mul, one_mul]
  have be : m * n + 1 ≤ (m + 1) * n - 2 := by omega
  have cl : lam.colLen 0 ≤ n := colLen_zero_le_iff.2 fun i hi => by
    rcases mc4_x hex with rfl | rfl
    · rw [show lam = rectDiagram 3 (m * n) from if_pos rfl, rowLen_rectDiagram]
      split_ifs <;> omega
    · rw [show lam = extinctionShape n m from if_neg one_ne_zero, extinctionShape,
        rowLen_threeRowDiagram be le_rfl]
      rcases i with _ | _ | _ | _ <;> [omega; omega; omega; rfl]
  have hb : betaSetAt lam n = univ.image fun r : Fin n => v r * n + r.1 := ext fun x => by
    simp only [betaSetAt, betaFun, mem_image, mem_range, mem_univ, true_and]
    have vz {r : Fin n} (l : r.1 < n - 3) : v r = 0 := ve ▸ mc4_Z _ l
    have vr j : v (mc4_r hn j) = mc4_Q m ex j := ve ▸ mc4_F hn _ j; rcases mc4_x hex with rfl | rfl
    · have bf i (hi : i < n) : lam.rowLen i + (n - 1 - i) =
          v ⟨n - 1 - i, by omega⟩ * n + (n - 1 - i) := by
        simp only [lam, ↓reduceIte, rowLen_rectDiagram]; split_ifs with l
        · rcases mc4_J hn (r := ⟨n - 1 - i, by omega⟩) (by dsimp; omega) with ⟨j, e⟩
          rw [e, vr]; rcases mc4_3 j with rfl | rfl | rfl <;> rfl
        · rw [vz (by dsimp; omega), zero_mul]
      exact ⟨fun ⟨i, hi, e⟩ => ⟨_, (bf i hi).symm.trans e⟩, fun ⟨r, e⟩ => ⟨n - 1 - r.1, by omega,
        (bf _ (by omega)).trans (by
          have hr := r.2
          have hfe : (⟨n - 1 - (n - 1 - r.1), by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
          rw [hfe, ← e]; omega)⟩⟩
    · have rl i : lam.rowLen i = if i = 0 then m * n + n - 2 else if i = 1 then m * n + 1
          else if i = 2 then m * n + 1 else 0 := by
        dsimp only [lam, extinctionShape]
        rw [if_neg one_ne_zero, rowLen_threeRowDiagram be le_rfl, mn]
      refine ⟨fun ⟨i, hi, e⟩ => ?_, fun ⟨r, e⟩ => ?_⟩
      · rw [rl] at e; rcases i with _ | _ | _ | i <;> [refine ⟨mc4_r hn 0, ?_⟩;
          refine ⟨mc4_r hn 2, ?_⟩; refine ⟨mc4_r hn 1, ?_⟩;
          exact ⟨⟨n - 1 - (i + 3), by omega⟩,
            by rw [vz (r := ⟨n - 1 - (i + 3), by omega⟩) (by dsimp; omega), zero_mul, zero_add]
               simp only [if_neg (by omega : i + 3 ≠ 0), if_neg (by omega : i + 3 ≠ 1),
                 if_neg (by omega : i + 3 ≠ 2), zero_add] at e; exact e⟩]
        all_goals rw [vr, ← e]; dsimp [mc4_Q, mc4_r]; omega
      · have := r.2; rw [← e]; by_cases l : r.1 < n - 3
        · exact ⟨n - 1 - r.1, by omega,
            by rw [rl, if_neg (by omega), if_neg (by omega), if_neg (by omega), vz l]; omega⟩
        rcases mc4_J hn (not_lt.1 l) with ⟨j, rfl⟩; rw [vr]; rcases mc4_3 j with rfl | rfl | rfl <;>
          [refine ⟨0, ?_, ?_⟩; refine ⟨2, ?_, ?_⟩; refine ⟨1, ?_, ?_⟩]
        all_goals first | omega | (rw [rl]; dsimp [mc4_Q, mc4_r]; omega)
  rcases singleRowState_core_quot n1 v cl hb with ⟨hc, hq, cd⟩; clear cl hb mn be
  have sv : ∑ r, v r = 3 * m + ex := by
    rw [ve, mc4_n hn _ fun _ => mc4_Z _]; simp only [mc4_F hn]; dsimp [mc4_Q]; omega
  have ba : m + 1 ≤ q₀ + m - 1 := by dsimp [q₀]; omega
  have sc : ∃ c, IsSchurProductExpansion quot c ∧ c gam = m - 1 + ex := by
    rcases three_oneRow_expansion q₀ m (m.le_add_right ex) with ⟨c, ce, cv⟩
    refine ⟨c, fun N => ?_, ?_⟩
    · rw [← ce N, ← prod_subset (subset_univ {mc4_r hn 0, mc4_r hn 1, mc4_r hn 2}) fun r _ h => by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff, mc4_r] at h; have := r.2
          simp [quot, ve, v', mc4_Z _ (by omega : r.1 < n - 3), rectDiagram_zero_right,
            schurPoly_bot], prod_insert (by simp [mc4_r, Fin.ext_iff]),
        prod_insert (by simp [mc4_r, Fin.ext_iff]), prod_singleton]
      simp only [quot, ve, v', mc4_F hn, ← mul_assoc]; rfl
    · clear ce hc hq cd sv
      rw [cv gam, show filter _ _ = Icc 1 (m - 1 + ex) from ext fun j => by
        simp only [mem_filter, mem_range, mem_Icc, IsOrdinaryHorizStrip, mc4_a, gam,
          card_twoRowDiagram ba, show q₀ + m - 1 + (m + 1) = q₀ + m + m by dsimp [q₀]; omega,
          and_true]; refine ⟨fun ⟨_, a, b⟩ => ?_, fun _ => ⟨by omega, ?_⟩⟩
        · have bj : j ≤ q₀ + m - j := by dsimp [q₀]; omega
          have x := a 0; have y := b 0; simp only [rowLen_twoRowDiagram bj, rowLen_twoRowDiagram ba,
            ↓reduceIte] at x y; dsimp [q₀] at x y; omega
        · have bj : j ≤ q₀ + m - j := by dsimp [q₀]; omega
          constructor <;> rintro (_ | _ | _) <;> simp only [rowLen_twoRowDiagram bj,
            rowLen_twoRowDiagram ba, ↓reduceIte, one_ne_zero, Nat.add_eq_zero_iff, and_false,
            Nat.reduceEqDiff] <;> (dsimp only [q₀] at *; omega), Nat.card_Icc]; omega
  have uz (u : mc4_C v' gam) {r : Fin n} (l : r.1 < n - 3) : u.1 1 r = 0 :=
    Nat.eq_zero_of_le_zero (by have h := mc4_L u 1 r; dsimp [v'] at h; rwa [mc4_Z _ l] at h)
  have s0 (u : mc4_C v' gam) : ∑ r, u.1 1 r = q₀ + m - 1 := by
    simpa [u.2.1, gam, rowLen_twoRowDiagram ba] using u.2.2.2.1 0
  let eC : mc4_T m ex ≃ mc4_C v' gam :=
    ⟨fun d => let h := mc4_4 (n := n) hn hex hm d; mc4_c h.1 h.2.1 _ h.2.2.1 h.2.2.2,
     fun u => ⟨fun i => mc4_Q m ex i - u.1 1 (mc4_r hn i), fun _ => Nat.sub_le _ _, by
      have b i : u.1 1 (mc4_r hn i) ≤ mc4_Q m ex i := by
        have h := mc4_L u 1 (mc4_r hn i); dsimp [v'] at h; rwa [mc4_F hn] at h
      have := (mc4_n hn _ fun _ => uz u).symm.trans (s0 u)
      have := b 0; have := b 1; have := b 2; clear b s0 uz sc hc hq cd
      dsimp [mc4_Q, q₀] at *; omega⟩,
     fun d => Subtype.ext (funext fun i => by
      change _ - mc4_f _ _ = _; rw [mc4_F]; exact Nat.sub_sub_self (d.2.1 i)),
     fun u => Subtype.ext (funext fun a => by
      rcases a with _ | _ | a; · exact u.2.1.symm
      · funext r; change mc4_f _ r = _
        by_cases l : r.1 < n - 3; · exact (mc4_Z _ l).trans (uz u l).symm
        rcases mc4_J hn (not_lt.1 l) with ⟨i, rfl⟩; have b := mc4_L u 1 (mc4_r hn i)
        dsimp [v'] at b; rw [mc4_F] at b ⊢; exact Nat.sub_sub_self b
      · have h1 := u.2.2.2.1 1; have := sum_le_sum fun r (_ : r ∈ univ) => u.2.2.1 1 r
        rw [sum_tsub_distrib _ fun r _ => u.2.2.1 1 r, s0 u] at h1
        simp only [gam, rowLen_twoRowDiagram ba, one_ne_zero, ↓reduceIte] at h1
        have hz : ∑ r, (v' r - u.1 2 r) = 0 := by
          rw [sum_tsub_distrib _ fun r _ => mc4_L u 2 r, show ∑ r, v' r = _ from ve ▸ sv]
          dsimp [q₀] at *; omega
        exact funext fun r => le_antisymm (by
          have : v' r - u.1 2 r = 0 := sum_eq_zero_iff.1 hz r (mem_univ r)
          have := mc4_L u 2 r; have h2 : v' r ≤ u.1 2 r := by omega
          exact h2.trans (mc4_M u (Nat.le_add_left 2 a) r)) (mc4_L u _ r))⟩
  have hq' : IsNQuotient n lam fun r => rectDiagram 1 (v' r) := ve ▸ hq
  have yc md (P : mc4_T m ex → Prop) (hP : ∀ d, mc4_W md v' (eC d).1 ↔ P d) :
      yamanouchiCard md n lam gam = Nat.card { d : mc4_T m ex // P d } :=
    (mc4_6 md n1 hc hq').trans (Nat.card_congr (Equiv.subtypeEquiv eC.symm fun u => by
      simpa using hP (eC.symm u)))
  have y0 md (h : ∀ d, ¬ mc4_W md v' (eC d).1) : yamanouchiCard md n lam gam = 0 :=
    (yc md _ fun d => iff_false_intro (h d)).trans Nat.card_of_isEmpty
  rcases mc4_D hex hm with ⟨d1, d2, d3⟩
  exact ⟨hc, hq, sv ▸ cd, sc, (Nat.card_congr (eC.trans (mc4_E n1 hc hq')).symm).trans d1,
    y0 _ fun d => (mc4_Y hn hex hm d).1, y0 _ fun d => (mc4_Y hn hex hm d).2.1,
    y0 _ fun d => (mc4_Y hn hex hm d).2.2.1, (yc _ _ fun d => (mc4_Y hn hex hm d).2.2.2).trans d2,
    (yc _ _ (mc4_R hn hex hm)).trans d3⟩
private def mc4_V {n} (r1 r2 : Fin n) (a b r) := if r = r1 then a else if r = r2 then b else 0
private def mc4_9 {n} (r1 r2 : Fin n) (a b j) :=
  mc4_V r1 r2 (if a ≤ b then a - j else a) (if a ≤ b then b else b - j)
private lemma mc4_8 {n} {r1 r2 : Fin n} {a b g} (u : mc4_C (mc4_V r1 r2 a b) g) (t q) (x : q ≠ r1)
    (y : q ≠ r2) : u.1 t q = 0 := Nat.eq_zero_of_le_zero (by simpa [mc4_V, x, y] using mc4_L u t q)
open Finset in
private lemma mc4_1 {n} {J I : Fin n} (ne : J ≠ I) (f : Fin n → ℕ) (z : ∀ q, q ≠ J → q ≠ I → f q =
    0) : ∑ r, f r = f J + f I := by
  classical rw [← sum_subset (subset_univ {J, I}) fun q _ h => by
    simp only [mem_insert, mem_singleton, not_or] at h; exact z q h.1 h.2, sum_pair ne]
open Finset in
private lemma mc4_7 {n} {I J : Fin n} (O : I.1 < J.1) {w : Fin n → ℕ} (U : ∀ q, q ≠ I → q ≠ J → w q
    = 0) {k} (hk : 1 ≤ k) : mc4_h w I k = (if k ≤ w J then 1 else 0) ∧ mc4_h w J k = (if k < w I
    then 1 else 0) ∧ mc4_t w I k = (if k = 1 then n - 1 - I.1 else if k - 1 ≤ w J then 1 else 0) ∧
    mc4_t w J k = (if k = 1 then n - 1 - J.1 else 0) + if k ≤ w I then 1 else 0 := by
  classical
  have go (a b : Fin n) (P : _ → Prop) [DecidablePred P] (na : ¬ P a)
      (no : ∀ q, q ≠ a → q ≠ b → ¬ P q) : (univ.filter P).card = if P b then 1 else 0 := by
    have e : univ.filter P = if P b then {b} else ∅ := ext fun q => by
      by_cases y : q = b; · split_ifs with h <;> simp [y, h]
      have : ¬ P q := if x : q = a then x ▸ na else no q x y; split_ifs <;> simp [y, this]
    rw [e]; split_ifs <;> simp
  have nl := not_lt_of_gt O; dsimp only [mc4_h, mc4_t]
  have g1 P [DecidablePred P] (na : ¬ P I) (no : ∀ q, w q = 0 → ¬ P q) :=
    go I J P na fun q x y => no q (U q x y)
  have g2 P [DecidablePred P] (na : ¬ P J) (no : ∀ q, w q = 0 → ¬ P q) :=
    go J I P na fun q x y => no q (U q y x)
  refine ⟨(g1 (fun q => q.1 < I.1 ∧ k < w q ∨ I.1 < q.1 ∧ k ≤ w q) (by simp)
      fun _ z => by rw [z]; omega).trans (by by_cases h : k ≤ w J <;> simp [h, O, nl]),
    (g2 (fun q => q.1 < J.1 ∧ k < w q ∨ J.1 < q.1 ∧ k ≤ w q) (by simp)
      fun _ z => by rw [z]; omega).trans (by by_cases h : k < w I <;> simp [h, O, nl]),
    ?_, ?_⟩
  · rcases eq_or_ne k 1 with rfl | k1
    · rw [if_pos rfl, ← mc4_g I]; exact congrArg card (filter_congr fun q _ => by
        simpa using fun l g => absurd g
          (by rw [U q (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]; omega))
    · rw [if_neg k1]
      exact (g1 (fun q => q.1 < I.1 ∧ k ≤ w q ∨ I.1 < q.1 ∧ k - 1 ≤ w q) (by simp)
        fun _ z => by rw [z]; omega).trans
        (by by_cases h : k - 1 ≤ w J <;> simp [h, O, nl])
  · rcases eq_or_ne k 1 with rfl | k1
    · rw [if_pos rfl, show (filter _ univ).card = ((if 1 ≤ w I then {I} else ∅) ∪
          univ.filter fun q : Fin n => J.1 < q.1).card from congrArg card (ext fun q => by
        simp only [mem_filter, mem_union, mem_univ, true_and, Nat.sub_self, zero_le, and_true]
        by_cases x : q = I; · split_ifs with h <;> simp [x, h, O, nl]
        have nq : q ∉ (if 1 ≤ w I then ({I} : Finset _) else ∅) := by split_ifs <;> simp [x]
        rw [or_iff_right nq]; exact ⟨fun h => h.resolve_left fun ⟨l, g⟩ => by
          rw [U q x (Fin.ne_of_val_ne l.ne)] at g; omega, Or.inr⟩), ← mc4_g J]
      split_ifs <;> [rw [card_union_of_disjoint (by simp; omega), card_singleton, add_comm]; simp]
    · rw [if_neg k1, zero_add]
      exact (g2 (fun q => q.1 < J.1 ∧ k ≤ w q ∨ J.1 < q.1 ∧ k - 1 ≤ w q) (by simp)
        fun _ z => by rw [z]; omega).trans
        (by by_cases h : k ≤ w I <;> simp [h, O, nl])
open Finset in
private lemma mc4_2B {n} {O I : Fin n} (L : O.1 < I.1) {a b g} (u : mc4_C (mc4_V O I a b) g) {s} (s1
    : 1 ≤ s) (hB : 1 ≤ u.1 (s + 1) I) (ab : u.1 (s + 1) O = u.1 (s + 1) I ∧ u.1 s I < u.1 (s + 1) I
    ∨ u.1 (s + 1) O = u.1 (s + 1) I + 1 ∧ u.1 s O < u.1 (s + 1) O) : ¬ mc4_W .rowTail (mc4_V O I a
    b) u.1 := by
  have := I.2; have P := Nat.sub_add_cancel s1; have := u.2.2.1 s O; have := u.2.2.1 s I
  set A := u.1 (s + 1) O; set B := u.1 (s + 1) I; set V := u.1 s O; set J := u.1 s I
  let mk x y z w : Finset (Fin n × ℕ) := (Ioc x y).image (Prod.mk O) ∪ (Ioc z w).image (Prod.mk I)
  have Z x y z w : (mk x y z w).card = y - x + (w - z) := by
    rw [card_union_of_disjoint (mc4_d (Fin.ne_of_val_ne L.ne) _ _), mc4_i, mc4_i]; simp
  have Y {p} (h : p ∈ mk V A J B) : p ∈ mc4_I (mc4_V O I a b) ∧ mc4_l u.1 p = s := by
    rcases mem_union.1 h with h | h <;> rcases mem_image.1 h with ⟨_, X, rfl⟩ <;>
      rcases mem_Ioc.1 X with ⟨x, y⟩ <;>
      (have m : (_, _) ∈ mc4_I _ := mc4_p.2 ⟨Nat.zero_lt_of_lt x, y.trans (mc4_L u (s + 1) _)⟩
       exact ⟨m, (mc4_e u m s).2 ⟨x, y⟩⟩)
  have K {x z} {p} (U : p ∈ mc4_I (mc4_V O I a b)) (hl : mc4_l u.1 p = s - 1)
      (h1 : p.1 = O → x < p.2) (h2 : p.1 = I → z < p.2) : p ∈ mk x V z J := by
    rcases p with ⟨r, k⟩; have Q : k ≤ u.1 s r := P ▸ ((mc4_e u U (s - 1)).1 hl).2
    by_cases e : r = O
    · cases e; exact mem_union_left _ (mem_image_of_mem _ (mem_Ioc.2 ⟨h1 rfl, Q⟩))
    rcases (by_contra fun y => by have := (mc4_p.1 U).1; rw [mc4_8 u s r e y] at Q; omega :
      r = I) with rfl; exact mem_union_right _ (mem_image_of_mem _ (mem_Ioc.2 ⟨h2 rfl, Q⟩))
  by_cases h0 : V = 0 ∨ J = 0 ∧ A = B + 1
  · exact mc4_B .rowTail (s - 1) (0, 0) (mk V A J B) (mk 0 V 0 J) (by rw [Z, Z]; omega)
      (fun _ h => ⟨(Y h).1, by simp [mc4_G]; omega, (Y h).2.trans P.symm⟩)
      fun _ h _ l => K h l (fun _ => (mc4_p.1 h).1) fun _ => (mc4_p.1 h).1
  by_cases z2 : J = 0
  · refine mc4_B .rowTail (s - 1) (I.1, n + 1) ((Ioc J B).image (Prod.mk I)) (mk 1 V 0 J)
      (by rw [Z, mc4_i]; simp; omega) (fun _ U => ?_) fun p U hg hl =>
        K U hl (fun M => not_le.1 fun k1 => ?_) fun _ => (mc4_p.1 U).1
    · rcases Y (mem_union_right _ U) with ⟨hm, hl⟩; rcases mem_image.1 U with ⟨k, X, rfl⟩
      rcases mem_Ioc.1 X with ⟨_, _⟩; refine ⟨hm, ?_, hl.trans P.symm⟩; simp only [mc4_y, mc4_G, hl]
      rw [(mc4_7 L (mc4_8 u (s + 1)) (k := k) (by omega)).2.2.2, if_pos (by omega : k ≤ A)]
      clear Y K Z; split_ifs <;>
        [omega; (have := Nat.mul_le_mul_right n (by omega : 1 ≤ k - 1); omega)]
    · simp only [mc4_y, mc4_G, hl, P, M, le_antisymm k1 (mc4_p.1 U).1,
        (mc4_7 L (mc4_8 u s) le_rfl).2.2.1, ↓reduceIte] at hg; omega
  let t := min (V * n + O.1 + 2) (J * n + I.1 + 2)
  have ht : (t ≤ V * n + O.1 + 2 ∧ t ≤ J * n + I.1 + 2) ∧
      (t = V * n + O.1 + 2 ∨ t = J * n + I.1 + 2) :=
    ⟨⟨min_le_left _ _, min_le_right _ _⟩, min_choice _ _⟩
  clear_value t; have p1 : 1 ≤ V := by omega
  have : n ≤ V * n ∧ n ≤ J * n := ⟨by simpa using Nat.mul_le_mul_right n p1,
    by simpa using Nat.mul_le_mul_right n (by omega : 1 ≤ J)⟩
  refine mc4_B .rowTail (s - 1) (n - 1, t) (mk V A J B) (mk (J + 1) V V J)
    (by rw [Z, Z]; omega) (fun p U => ⟨(Y U).1, ?_, (Y U).2.trans P.symm⟩)
    fun p U hg hl => ?_
  · have hl := (Y U).2; clear Y K Z
    rcases mem_union.1 U with h | h <;> rcases mem_image.1 h with ⟨k, X, rfl⟩ <;>
      rcases mem_Ioc.1 X with ⟨_, _⟩ <;> simp only [mc4_y, mc4_G, hl] <;>
      [rw [(mc4_7 L (mc4_8 u (s + 1)) (by omega)).2.2.1, if_neg (by omega),
        if_pos (by omega : k - 1 ≤ B)]; rw [(mc4_7 L (mc4_8 u (s + 1)) (by omega)).2.2.2,
        if_neg (by omega), if_pos (by omega : k ≤ A)]] <;>
      [have := Nat.mul_le_mul_right n (by omega : V ≤ k - 1);
       have := Nat.mul_le_mul_right n (by omega : J ≤ k - 1)] <;> omega
  · have X := (mc4_p.1 U).1; have Q : p.2 ≤ u.1 s p.1 := P ▸ ((mc4_e u U (s - 1)).1 hl).2
    have ts := (mc4_7 L (mc4_8 u s) X).2.2; simp only [mc4_y, mc4_G, hl, P] at hg
    refine K U hl (fun M => not_le.1 fun kl => ?_) fun M => not_le.1 fun kl => ?_
    all_goals clear Y K Z; rw [M] at hg Q
    · rw [ts.1] at hg; rcases eq_or_ne p.2 1 with e | e; · simp [e] at hg; omega
      rw [if_neg e, if_pos (by omega : p.2 - 1 ≤ J)] at hg
      have : (p.2 - 1) * n + n ≤ V * n := by simpa using mc4_m (n := n) X (Nat.lt_succ_of_le Q)
      have := Nat.mul_le_mul_right n (by omega : p.2 - 1 ≤ J); omega
    · rw [ts.2] at hg; rcases eq_or_ne p.2 1 with e | e
      · rw [e, if_pos rfl, if_pos p1] at hg; omega
      rw [if_neg e, if_pos kl] at hg
      have : (p.2 - 1) * n + n ≤ V * n := by simpa using mc4_m (n := n) X (Nat.lt_succ_of_le kl)
      have : (p.2 - 1) * n + n ≤ J * n := by simpa using mc4_m (n := n) X (Nat.lt_succ_of_le Q)
      omega
private lemma mc4_2L (m : ReadingMode) {n} {I J : Fin n} (Z : I.1 < J.1) {a b g} (u : mc4_C (mc4_V I
    J a b) g) (hy : mc4_W m (mc4_V I J a b) u.1) : (a ≤ b → u.1 1 J = b) ∧ (b < a → u.1 1 I = a) :=
    by
  have := J.2; let v := mc4_V I J a b; have v1 : v I = a := if_pos rfl
  have B : v J = b := (if_neg (Fin.ne_of_val_ne Z.ne')).trans (if_pos rfl)
  have A (P : Prop) [Decidable P] : (if P then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have F {r k} (s : (r, k) ∈ mc4_I v) : r = I ∨ r = J := (eq_or_ne r I).imp_right fun x =>
    by_contra fun y => by have := mc4_p.1 s; simp [v, mc4_V, x, y] at this; omega
  have go O M (vM : v O = M) (N : O = J ∧ a ≤ b ∨ O = I ∧ b < a) : u.1 1 O = M :=
    by_contra fun _ => by
      have : u.1 1 O ≤ M := vM ▸ mc4_L u 1 O
      have p0 : (O, M) ∈ mc4_I v := mc4_p.2 ⟨by omega, vM.symm.le⟩
      set s := mc4_l u.1 (O, M); have hs : u.1 s O < M ∧ M ≤ u.1 (s + 1) O := mc4_b u p0
      have s1 : 1 ≤ s := not_lt.1 fun h => by
        have := hs.2; rw [Nat.lt_one_iff.1 h, zero_add] at this; omega
      have E := Nat.sub_add_cancel s1; have ls : mc4_l u.1 (O, M) = s := rfl
      have := (mc4_L u (s + 1) I).trans_eq v1; have := (mc4_L u (s + 1) J).trans_eq B
      have U := (mc4_7 Z (mc4_8 u (s + 1)) (k := M) (by omega)).2.2
      by_cases G : m = .rowTail ∧ 2 ≤ M ∧ mc4_t (u.1 (s + 1)) O M = 1
      · rcases G with ⟨rfl, _, C⟩; rcases N with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          [rw [U.2, if_neg (by omega), zero_add] at C; rw [U.1, if_neg (by omega)] at C] <;>
          split_ifs at C <;> exact mc4_2B Z u s1 (by omega) (by omega) hy
      refine mc4_O m p0 E.symm (fun ⟨X, k⟩ L hl => ?_) hy
      rcases mc4_p.1 L with ⟨Q, kv⟩; have ku : k ≤ u.1 s X := E ▸ ((mc4_e u L (s - 1)).1 hl).2
      dsimp only at Q kv ku; have := X.2; have b1 : mc4_h (u.1 (s - 1)) X k ≤ 1 := by
        have t := mc4_7 Z (mc4_8 u (s - 1)) Q
        rcases F L with e | e <;> cases e <;> [rw [t.1]; rw [t.2.1]] <;> exact A _
      have K : (2 ≤ k → mc4_t (u.1 s) X k ≤ 1) ∧
          (k = 1 → X.1 + 1 + mc4_t (u.1 s) X 1 ≤ n + 1) := by
        have t := (mc4_7 Z (mc4_8 u s) Q).2.2; rcases F L with e | e <;> cases e
        · exact ⟨fun _ => by rw [t.1, if_neg (by omega)]; exact A _,
            fun e => by subst e; rw [t.1, if_pos rfl]; omega⟩
        · exact ⟨fun _ => by rw [t.2, if_neg (by omega), zero_add]; exact A _,
            fun e => by subst e; have := A (1 ≤ u.1 s I); rw [t.2, if_pos rfl]; omega⟩
      have h0 : mc4_h (u.1 s) O M = 0 := by
        have t := mc4_7 Z (mc4_8 u s) (k := M) (by omega)
        have := (mc4_L u s I).trans_eq v1; have := (mc4_L u s J).trans_eq B
        rcases N with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [t.2.1]; rw [t.1]] <;> exact if_neg (by omega)
      have Y : k < M ∨ O = J ∧ X = I ∧ k = M ∧ M ≤ u.1 (s + 1) I := by
        rcases N with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases F L with e | e <;> cases e
        · have := u.2.2.1 s I
          exact (lt_or_eq_of_le (by omega)).imp_right (⟨rfl, rfl, ·, by omega⟩)
        all_goals left; first | exact ku.trans_lt hs.1 | (rw [B] at kv; omega)
      clear F A hy ku kv L p0; rcases eq_or_ne M 1 with rfl | H
      · rcases Y.resolve_left (by omega) with ⟨er, V, ek, h1⟩; cases er; cases V; cases ek
        have D : mc4_t (u.1 s) I 1 = n - 1 - I.1 :=
          (mc4_7 Z (mc4_8 u s) le_rfl).2.2.1.trans (if_pos rfl)
        have C : mc4_t (u.1 (s + 1)) J 1 = n - J.1 := by rw [U.2, if_pos rfl, if_pos h1]; omega
        have ls' : mc4_l u.1 (J, 1) = s := ls; clear Y K U G hs N
        cases m <;> simp only [mc4_y, mc4_H, hl, ls', E, Nat.sub_self, zero_mul, zero_add,
          add_zero, Nat.sub_zero, D, C, h0]
        · exact Or.inl (by omega)
        · exact if z : I.1 + mc4_h (u.1 (s - 1)) I 1 = J.1 then Or.inr ⟨z, by omega⟩
            else Or.inl (by omega)
        · exact if z : mc4_h (u.1 (s - 1)) I 1 = 0 then Or.inr ⟨by omega, by omega⟩
            else Or.inl (by omega)
        · exact if z : I.1 + 1 = J.1 then Or.inr ⟨by omega, by omega⟩ else Or.inl (by omega)
        · exact Or.inr ⟨trivial, Z⟩
      · have := Nat.mul_le_mul_right n (by omega : 1 ≤ M - 1)
        cases m <;> simp only [mc4_y, mc4_H, hl, ls, E]
        · rcases Y with l | ⟨rfl, V, rfl, h1⟩
          · rcases eq_or_ne k 1 with rfl | _ <;> [have := K.2 rfl;
              (have := K.1 (by omega); have := mc4_m (n := n) Q l)] <;> omega
          · cases V; have := K.1 (by omega); rw [U.2, if_neg H, if_pos h1]; omega
        · rw [h0]; rcases Y with l | ⟨rfl, V, rfl, _⟩ <;>
            [have := mc4_m (n := n) Q l; cases V] <;> omega
        · rw [h0]; rcases Y with l | ⟨rfl, V, rfl, _⟩ <;>
            [have := mc4_m (n := n) Q l; cases V] <;> omega
        · have D : mc4_t (u.1 (s + 1)) O M = 0 := by_contra fun nz => G ⟨rfl, by omega, by
            rcases N with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [U.2, if_neg H, zero_add] at nz ⊢;
              rw [U.1, if_neg H] at nz ⊢] <;> (split_ifs at nz ⊢ <;> omega)⟩
          have l := Y.resolve_right fun ⟨e, _, _, h⟩ => by simp [e, U.2, H, h] at D
          rw [D]; have := mc4_m (n := n) Q l; clear G U Y N
          rcases eq_or_ne k 1 with rfl | _ <;> [(have := K.2 rfl; have := (mc4_N (u.1 s) X 1).2);
            have := K.1 (by omega)] <;> omega
        · rcases Y with _ | ⟨rfl, V, rfl, _⟩ <;> [omega; (cases V; omega)]
  exact ⟨fun h => go J b B (Or.inl ⟨rfl, h⟩), fun h => go I a v1 (Or.inr ⟨rfl, h⟩)⟩
private lemma mc4_2U (m : ReadingMode) {n} {J I : Fin n} (hr : J.1 < I.1) {a b g} (u : mc4_C (mc4_V
    J I a b) g) (hy : mc4_W m (mc4_V J I a b) u.1) : g.rowLen 1 ≤ min a b ∧ g = twoRowDiagram (a + b
    - g.rowLen 1) (g.rowLen 1) ∧ u.1 = mc4_u (mc4_V J I a b) (mc4_9 J I a b (g.rowLen 1)) := by
  have := I.2; have ne : J ≠ I := Fin.ne_of_val_ne hr.ne; let v := mc4_V J I a b
  have Z : v J = a := if_pos rfl; have Y : v I = b := (if_neg ne.symm).trans (if_pos rfl)
  have hl := mc4_2L m hr u hy; have K s (hs : 2 ≤ s) : u.1 s = v := by
    have sm rs rl (pr : rs = J ∧ rl = I ∧ a ≤ b ∨ rs = I ∧ rl = J ∧ b < a)
        (l1 : u.1 1 rl = v rl) : u.1 2 rs = v rs := by_contra fun _ => by
      set M := v rs; have U t (X : 1 ≤ t) : u.1 t rl = v rl :=
        le_antisymm (mc4_L u t rl) (l1 ▸ mc4_M u X rl)
      have X {t k} (t1 : 1 ≤ t) (V : 1 ≤ k) (P : k ≤ M) : mc4_h (u.1 t) rs k = 1 ∧
          (2 ≤ k → mc4_t (u.1 t) rs k = 1) ∧ 1 ≤ mc4_t (u.1 t) rs k ∧
          (k = 1 → rs.1 + mc4_t (u.1 t) rs k ≤ n) := by
        have x := mc4_7 hr (mc4_8 u t) V; have el := U t t1
        rcases pr with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rw [el] at x
        · have : k ≤ a := P.trans_eq Z; simp only [Y, x.1, x.2.2.1, if_pos (by omega : k ≤ b),
            if_pos (by omega : k - 1 ≤ b)]
          exact ⟨trivial, fun _ => if_neg (by omega), by split_ifs <;> omega,
            fun e => by simp [e]; omega⟩
        · have : k ≤ b := P.trans_eq Y; simp only [Z, x.2.1, x.2.2.2, if_pos (by omega : k < a),
            if_pos (by omega : k ≤ a)]
          exact ⟨trivial, fun _ => by rw [if_neg (by omega), zero_add], by omega,
            fun e => by simp [e]; omega⟩
      have : u.1 2 rs ≤ M := mc4_L u 2 rs; have p0 : (rs, M) ∈ mc4_I v := mc4_p.2 ⟨by omega, le_rfl⟩
      set q := mc4_l u.1 (rs, M); have : u.1 q rs < M ∧ M ≤ u.1 (q + 1) rs := mc4_b u p0
      have : 2 ≤ q := not_lt.1 fun _ => by have := mc4_M u (by omega : q + 1 ≤ 2) rs; omega
      have qa : q - 1 + 1 = q := by omega
      refine mc4_O m p0 qa.symm (fun ⟨O, k⟩ hp lp => ?_) hy
      have V := (mc4_p.1 hp).1; have Q := (mc4_e u hp (q - 1)).1 lp; dsimp at V Q; rw [qa] at Q
      rcases (by_contra fun x => if y : O = rl then by
          rw [y, U (q - 1) (by omega), U q (by omega)] at Q; omega
        else by rcases pr with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> [rw [mc4_8 u q O x y] at Q;
          rw [mc4_8 u q O y x] at Q] <;> omega : O = rs) with rfl
      have P : k < M := by omega
      have dq := (X (t := q) (by omega) V P.le).2; have lq : mc4_l u.1 (O, M) = q := rfl
      have d0 := (X (t := q) (by omega) (by omega) le_rfl).1
      have dp := (X (t := q - 1) (by omega) V P.le).1
      have d1 := (X (t := q + 1) (by omega) (by omega) le_rfl).2.1 (by omega)
      have := mc4_m (n := n) V P; have := Nat.mul_le_mul_right n (by omega : 1 ≤ M - 1)
      have := (mc4_N (u.1 q) O k).2; have := O.2; clear X U pr hl hy
      have : (k - 1) * n + O.1 + mc4_t (u.1 q) O k ≤ (M - 1) * n + O.1 := by
        rcases eq_or_lt_of_le V with rfl | l <;> [have := dq.2.2 rfl; rw [dq.1 l]] <;> omega
      have := dq.2.1; cases m <;> simp only [mc4_y, mc4_H, lp, lq, qa] <;>
        [rw [d1]; rw [d0]; rw [dp]; rw [d1]; skip] <;> omega
    refine funext fun r => le_antisymm (mc4_L u s r) ((?_ : v r ≤ u.1 2 r).trans (mc4_M u hs r))
    by_cases x : r = J
    · cases x; exact (le_or_gt a b).elim
        (fun h => (sm J I (Or.inl ⟨rfl, rfl, h⟩) ((hl.1 h).trans Y.symm)).ge)
        fun h => Z.le.trans ((hl.2 h).ge.trans (u.2.2.1 1 J))
    by_cases y : r = I
    · cases y; exact (le_or_gt a b).elim
        (fun h => Y.le.trans ((hl.1 h).ge.trans (u.2.2.1 1 I)))
        fun h => (sm I J (Or.inr ⟨rfl, rfl, h⟩) ((hl.2 h).trans Z.symm)).ge
    simp [v, mc4_V, x, y]
  have st t : u.1 (t + 1) J - u.1 t J + (u.1 (t + 1) I - u.1 t I) = g.rowLen t :=
    (mc4_1 ne _ fun q x y => by simp [mc4_8 u t q x y, mc4_8 u (t + 1) q x y]).symm.trans
      (u.2.2.2.1 t)
  have : u.1 1 J + u.1 1 I = g.rowLen 0 := by simpa [u.2.1] using st 0
  have := (mc4_L u 1 J).trans_eq Z; have := (mc4_L u 1 I).trans_eq Y
  have : a - u.1 1 J + (b - u.1 1 I) = g.rowLen 1 := by simpa [K 2 le_rfl, Z, Y] using st 1
  have e1 : u.1 1 = mc4_9 J I a b (g.rowLen 1) ∧ g.rowLen 1 ≤ min a b :=
    ⟨funext fun r => by
      dsimp [mc4_9, mc4_V]; by_cases x : r = J
      · cases x; rw [if_pos rfl]; split_ifs with h <;>
          [have := hl.1 h; have := hl.2 (by omega)] <;> omega
      rw [if_neg x]; by_cases y : r = I
      · cases y; rw [if_pos rfl]; split_ifs with h <;>
          [have := hl.1 h; have := hl.2 (by omega)] <;> omega
      exact (mc4_8 u 1 r x y).trans (if_neg y).symm,
     by rcases le_or_gt a b with h | h <;> [have := hl.1 h; have := hl.2 h] <;> omega⟩
  exact ⟨e1.2, ext_rowLen fun i => by
    rw [rowLen_twoRowDiagram (by omega)]; rcases i with _ | _ | i <;> [simp; simp;
      simp [← st (i + 2), K _ (Nat.le_add_left 2 i), K _ (Nat.le_add_left 2 _)]]; omega,
    funext fun | 0 => u.2.1 | 1 => e1.1 | t + 2 => K _ (Nat.le_add_left 2 t)⟩
open Finset in
private lemma mc4_2C (m : ReadingMode) {n : ℕ} {J I : Fin n} (N : J.1 < I.1) {a b j : ℕ} (hj : j ≤
    min a b) : ∃ u : mc4_C (mc4_V J I a b) (twoRowDiagram (a + b - j) j), mc4_W m (mc4_V J I a b)
    u.1 := by
  classical
  have := I.2; have ne : J ≠ I := Fin.ne_of_val_ne N.ne
  let v := mc4_V J I a b; let w := mc4_9 J I a b j; let u := mc4_u v w
  have Q : v J = a := if_pos rfl; have P : v I = b := (if_neg ne.symm).trans (if_pos rfl)
  have V : w J = if a ≤ b then a - j else a := if_pos rfl
  have X : w I = if a ≤ b then b else b - j := (if_neg ne.symm).trans (if_pos rfl)
  have C q (x : q ≠ J) (y : q ≠ I) : v q = 0 := by simp [v, mc4_V, x, y]
  have B q (x : q ≠ J) (y : q ≠ I) : w q = 0 := by simp [w, mc4_9, mc4_V, x, y]
  have M {p} (s : p ∈ mc4_I v) (gt : ¬ p.2 ≤ w p.1) : p.1 = if a ≤ b then J else I := by
    have U := (mc4_p.1 s).2; by_cases x : p.1 = J
    · rw [x, Q] at U; rw [x, V] at gt; rw [x]; split_ifs at gt ⊢ <;> omega
    by_cases y : p.1 = I
    · rw [y, P] at U; rw [y, X] at gt; rw [y]; split_ifs at gt ⊢ <;> omega
    have := (mc4_p.1 s).1; rw [C _ x y] at U; omega
  refine ⟨mc4_c (by omega) (by rw [mc4_1 ne v C, Q, P]; omega) w
    (fun _ => by dsimp [v, w, mc4_9, mc4_V]; split_ifs <;> simp)
    (by rw [mc4_1 ne w B, V, X]; split_ifs <;> omega), (mc4_U m v w).2 fun th => ?_⟩
  let f (p : Fin n × ℕ) : Fin n × ℕ := if a ≤ b then (I, p.2) else (J, p.2 + 1)
  refine card_le_card_of_injOn f (fun ⟨r, k⟩ hp => ?_) fun _ h1 _ h2 e =>
    Prod.ext ((M (mem_filter.1 h1).1 (mem_filter.1 h1).2.2).trans
      (M (mem_filter.1 h2).1 (mem_filter.1 h2).2.2).symm)
      (by dsimp [f] at e; split_ifs at e <;> have := (Prod.mk.inj e).2 <;> omega)
  rcases mem_filter.1 hp with ⟨D, hg, gt⟩; rcases mc4_p.1 D with ⟨Y, U⟩
  have A := M D gt; dsimp only at Y gt U A; have := mc4_k (n := n) Y
  have l1 : mc4_l u (r, k) = 1 := (mc4_2 D).trans (if_neg gt)
  suffices ∃ q, f (r, k) = q ∧ q ∈ mc4_I v ∧ q.2 ≤ w q.1 ∧ mc4_h (u 1) r k = 1 ∧
      mc4_t (u 1) q.1 q.2 < mc4_t (u 2) r k ∧
      (k - 1) * n + r.1 + mc4_t (u 2) r k ≤ (q.2 - 1) * n + q.1.1 + mc4_t (u 1) q.1 q.2 ∧
      (r.1 < q.1.1 ∧ k = q.2 ∨ k < q.2) by
    rcases this with ⟨q, eq, qm, O, hr1, _, _, hd⟩; rw [eq]; refine mem_filter.2 ⟨qm, ?_, O⟩
    have l0 : mc4_l u q = 0 := (mc4_2 qm).trans (if_pos O); have := (mc4_N (u 2) r k).2
    have h0 : mc4_h (u 0) q.1 q.2 = 0 := mc4_z q.1 (mc4_p.1 qm).1; have := r.2; clear M C B eq f
    have : (k - 1) * n + r.1 < (q.2 - 1) * n + q.1.1 := by
      rcases hd with ⟨_, _⟩ | l <;> [omega; (have := mc4_m (n := n) Y l; omega)]
    suffices mc4_H (mc4_y m u (r, k)) (mc4_y m u q) by
      change mc4_G th (mc4_y m u (r, k)) at hg; change mc4_G th (mc4_y m u q)
      simp only [mc4_G, mc4_H] at hg this ⊢; omega
    have e2 : 1 + 1 = 2 := rfl; have := (mc4_N (u 1) q.1 q.2).2
    cases m <;> simp only [mc4_y, mc4_H, l1, l0, zero_add, e2] <;>
      [skip; rw [hr1, h0]; rw [hr1, h0]; skip; skip] <;> omega
  have tv := (mc4_7 N C Y).2.2; have hw := mc4_7 N B Y; clear M hg D l1; by_cases Z : a ≤ b
  · rw [if_pos Z] at A V X; cases A; rw [Q] at U; rw [V] at gt
    have O : k ≤ w I := X.symm ▸ U.trans Z
    have K : mc4_t (u 2) J k = if k = 1 then n - 1 - J.1 else 1 :=
      tv.1.trans (by rw [P]; split_ifs <;> omega)
    have L : mc4_t (u 1) I k = if k = 1 then n - 1 - I.1 else 0 :=
      hw.2.2.2.trans (by rw [V, if_neg gt, add_zero])
    exact ⟨(I, k), if_pos Z, mc4_p.2 ⟨Y, P.symm ▸ U.trans Z⟩, O, hw.1.trans (if_pos O),
      by dsimp only; rw [K, L]; split_ifs <;> omega,
      by dsimp only; rw [K, L]; split_ifs <;> omega, Or.inl ⟨N, rfl⟩⟩
  · rw [if_neg Z] at A V X; cases A; rw [P] at U; rw [X] at gt
    have O : k + 1 ≤ w J := V.symm ▸ (by omega : k + 1 ≤ a)
    have K : mc4_t (u 2) I k = (if k = 1 then n - 1 - I.1 else 0) + 1 :=
      tv.2.trans (by rw [Q, if_pos (by omega : k ≤ a)])
    have L : mc4_t (u 1) J (k + 1) = 0 := ((mc4_7 N B k.succ_pos).2.2.1).trans
      (by rw [if_neg (by omega), X, if_neg (by omega)])
    exact ⟨(J, k + 1), if_neg Z, mc4_p.2 ⟨k.succ_pos, Q ▸ V.symm ▸ O⟩, O,
      hw.2.1.trans (if_pos O), by dsimp only; rw [K, L]; omega,
      by dsimp only; rw [K, L, Nat.add_sub_cancel]; split_ifs <;> omega, Or.inr k.lt_succ_self⟩
open scoped Classical in
/-- For `n ≥ 2`, `yamanouchiCard` on two single-row runners agrees with Pieri multiplication. -/
theorem yamanouchi_two_one_row_runners_eq (mode : ReadingMode) {n : ℕ} (hn : 2 ≤ n)
    (r₁ r₂ : Fin n) (hr : r₁.1 < r₂.1) (a b : ℕ)
    (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot)
    (hqr : ∀ r : Fin n, quot r =
      if r = r₁ then rectDiagram 1 a else if r = r₂ then rectDiagram 1 b else ⊥) :
    (∃ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c ∧
      ∀ gamma : YoungDiagram, c gamma =
        if ∃ j ≤ min a b, gamma = twoRowDiagram (a + b - j) j then 1 else 0) ∧
    ∀ (c : YoungDiagram → ℕ), IsSchurProductExpansion quot c →
      ∀ gamma : YoungDiagram, yamanouchiCard mode n lam gamma = c gamma := by
  classical
  have := r₂.2; have ne : r₁ ≠ r₂ := Fin.ne_of_val_ne hr.ne
  let S := (Finset.range (min a b + 1)).image fun j => twoRowDiagram (a + b - j) j
  let c0 : YoungDiagram → ℕ := fun nu => if nu ∈ S then 1 else 0
  have he : IsSchurProductExpansion quot c0 := expansion_of_finset quot S c0 (fun _ h => if_neg h)
    fun N => by rw [← (pieri_two_oneRow_expansion a b).2.2 N,
      ← Finset.prod_subset (Finset.subset_univ {r₁, r₂}) fun r _ h => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        simp [hqr r, h.1, h.2, schurPoly_bot], Finset.prod_pair ne]; simp [hqr r₁, hqr r₂, ne.symm]
  have hc0 g : c0 g = if ∃ j ≤ min a b, g = twoRowDiagram (a + b - j) j then 1 else 0 := by
    simp only [c0, S, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, eq_comm]
  refine ⟨⟨c0, he, hc0⟩, fun c hc gamma => ?_⟩
  have hv : IsNQuotient n lam fun r => rectDiagram 1 (mc4_V r₁ r₂ a b r) := by
    convert hq using 1; ext r : 1; simp only [mc4_V, hqr r]
    split_ifs <;> simp [rectDiagram_zero_right]
  rw [schur_expansion_unique hc he, hc0, mc4_6 mode (by omega) hcore hv]; split_ifs with hg
  · rcases hg with ⟨j, hj, rfl⟩; rcases mc4_2C mode hr hj (a := a) with ⟨u0, hu0⟩
    have : Unique { u : mc4_C (mc4_V r₁ r₂ a b) _ // mc4_W mode _ u.1 } :=
      ⟨⟨⟨u0, hu0⟩⟩, fun ⟨u, hu⟩ => Subtype.ext (Subtype.ext
        ((mc4_2U mode hr u hu).2.2.trans (mc4_2U mode hr u0 hu0).2.2.symm))⟩
    exact Nat.card_unique
  · exact @Nat.card_of_isEmpty _ ⟨fun ⟨u, hu⟩ =>
      let ⟨hj, e, _⟩ := mc4_2U mode hr u hu; hg ⟨_, hj, e⟩⟩
private lemma mc5_huniq {R : Finset (ℕ × ℕ)} {p q : ℕ × ℕ}
    (hp : IsRibbonHead R p) (hq : IsRibbonHead R q) : p = q := by
  have := hp.2 q hq.1; have := hq.2 p hp.1; exact Prod.ext (by omega) (by omega)

private lemma mc5_bot_rl (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
  rw [← rectDiagram_zero_right 0, rowLen_rectDiagram]; split_ifs <;> rfl

private lemma mc5_beta_bot (L : ℕ) : betaSetAt ⊥ L = Finset.range L := by
  ext x; simp only [betaSetAt, betaFun, mc5_bot_rl, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨_, _, h⟩ => by omega, fun _ => ⟨L - 1 - x, by omega, by omega⟩⟩

private lemma mc5_yd_of_beta : ∀ {L : ℕ} (S : Finset ℕ), S.card = L →
    ∃ mu : YoungDiagram, mu.colLen 0 ≤ L ∧ betaSetAt mu L = S
  | 0, S, hc => ⟨⊥, colLen_zero_le_iff.2 fun i _ => mc5_bot_rl i, by
      rw [Finset.card_eq_zero.1 hc, mc5_beta_bot]; rfl⟩
  | L + 1, S, hc => by
    classical
    set m := S.max' (Finset.card_pos.1 (by omega))
    have hm : m ∈ S := S.max'_mem _
    have hlt : ∀ x ∈ S.erase m, x < m := fun x hx =>
      lt_of_le_of_ne (S.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    have hLm : L ≤ m := by
      have := Finset.card_le_card (s := S.erase m) (t := Finset.range m)
        fun x hx => Finset.mem_range.2 (hlt x hx)
      rw [Finset.card_erase_of_mem hm, Finset.card_range] at this; omega
    rcases mc5_yd_of_beta (L := L) (S.erase m) (by rw [Finset.card_erase_of_mem hm, hc]; rfl) with
      ⟨u, hcu, hbu⟩
    have hr0 : ∀ i, u.rowLen i ≤ m - L := fun i => by
      by_cases hi : i < L
      · have h := hlt (betaFun u L 0) (by
          rw [← hbu]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
        unfold betaFun at h
        exact le_trans (u.rowLen_anti 0 i (Nat.zero_le i)) (by omega)
      · simp [colLen_zero_le_iff.1 hcu i (by omega)]
    let mu : YoungDiagram :=
      ⟨(Finset.range (m - L)).image (0, ·) ∪ u.cells.image (fun p => (p.1 + 1, p.2)),
        fun a b hba ha => by
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha ⊢
          rcases hba with ⟨h1, h2⟩
          rcases ha with ⟨j, hj, rfl⟩ | ⟨q, hq, rfl⟩
          · exact Or.inl ⟨b.2, by omega, Prod.ext (by omega) rfl⟩
          · rcases hb : b.1 with _ | k
            · have := hr0 q.1; have := u.mem_iff_lt_rowLen.1 hq
              exact Or.inl ⟨b.2, by omega, Prod.ext hb.symm rfl⟩
            · exact Or.inr ⟨(k, b.2), u.isLowerSet (show (k, b.2) ≤ q from ⟨by omega, h2⟩) hq,
                Prod.ext hb.symm rfl⟩⟩
    have hrl : ∀ i, mu.rowLen i = if i = 0 then m - L else u.rowLen (i - 1) := fun i => by
      have hmem : ∀ j, (i, j) ∈ mu ↔ j < (if i = 0 then m - L else u.rowLen (i - 1)) := fun j => by
        change (i, j) ∈ mu.cells ↔ _
        rcases i with _ | k <;> simp [mu, Prod.ext_iff, YoungDiagram.mem_iff_lt_rowLen]
      set t := if i = 0 then m - L else u.rowLen (i - 1)
      exact le_antisymm
        (by by_contra; have := (hmem t).1 (mu.mem_iff_lt_rowLen.2 (by omega)); omega)
        (by by_cases t = 0; · omega
            · have := mu.mem_iff_lt_rowLen.1 ((hmem (t - 1)).2 (by omega)); omega)
    refine ⟨mu, colLen_zero_le_iff.2 fun i hi => by
      rw [hrl, if_neg (by omega), colLen_zero_le_iff.1 hcu _ (by omega)], ?_⟩
    rw [← Finset.insert_erase hm, ← hbu]
    ext x
    simp only [betaSetAt, betaFun, hrl, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨i, hi, hx⟩ => ?_, fun hx => ?_⟩
    · rcases i with _ | k
      · exact Or.inl (by simp at hx; omega)
      · exact Or.inr ⟨k, by omega, by simp at hx; omega⟩
    · rcases hx with rfl | ⟨k, hk, rfl⟩
      · exact ⟨0, by omega, by simp; omega⟩
      · exact ⟨k + 1, by omega, by simp; omega⟩

private lemma mc5_strip2 {n : ℕ} (hn1 : 1 ≤ n) {u w : YoungDiagram} (b₁ b₂ L : ℕ)
    (hcu : u.colLen 0 ≤ L) (hcw : w.colLen 0 ≤ L) (h12 : b₁ < b₂) (hnb : n ≤ b₁)
    (h1i : b₁ - n ∈ betaSetAt u L) (h1n : b₁ ∉ betaSetAt u L)
    (h2i : b₂ - n ∈ insert b₁ ((betaSetAt u L).erase (b₁ - n)))
    (h2n : b₂ ∉ insert b₁ ((betaSetAt u L).erase (b₁ - n)))
    (hwb : betaSetAt w L = insert b₂ ((insert b₁ ((betaSetAt u L).erase (b₁ - n))).erase (b₂ - n)))
    {r1 t1 r2 t2 : ℕ}
    (c1 : ((insert b₁ ((betaSetAt u L).erase (b₁ - n))).filter (b₁ < ·)).card = r1)
    (c2 : ((betaSetAt u L).filter (b₁ - n < ·)).card = t1)
    (c3 : ((betaSetAt w L).filter (b₂ < ·)).card = r2)
    (c4 : ((insert b₁ ((betaSetAt u L).erase (b₁ - n))).filter (b₂ - n < ·)).card = t2) :
    ∃ R₁ R₂, IsHorizRibbonStrip n u w [R₁, R₂] ∧
      IsRibbonHead R₁ (r1, b₁ + r1 - L) ∧ IsRibbonTail R₁ (t1, b₁ - n + t1 + 1 - L) ∧
      IsRibbonHead R₂ (r2, b₂ + r2 - L) ∧ IsRibbonTail R₂ (t2, b₂ - n + t2 + 1 - L) := by
  classical
  set mid := insert b₁ ((betaSetAt u L).erase (b₁ - n))
  rcases mc5_yd_of_beta (L := L) mid (by
    rw [Finset.card_insert_of_notMem fun h => h1n (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one h1i, card_betaSetAt]) with ⟨mD, hcm, hbm⟩
  have sw : ∀ (A : Finset ℕ) p q, p ∈ A → q ∉ A → A = insert p ((insert q (A.erase p)).erase q) :=
    fun A p q hp hq => by
      ext x; by_cases e1 : x = p <;> [subst e1; by_cases e2 : x = q] <;> simp_all
  have s1 : betaSetAt u L = insert (b₁ - n) ((betaSetAt mD L).erase b₁) :=
    by rw [hbm]; exact sw _ _ _ h1i h1n
  have s2 : betaSetAt mD L = insert (b₂ - n) ((betaSetAt w L).erase b₂) := by
    rw [hbm, hwb]; exact sw _ _ _ h2i h2n
  rcases skewRibbon_head_tail_of_betaDrop hn1 hcm hcu (hbm ▸ Finset.mem_insert_self _ _) hnb
    (by simp [hbm, mid, show b₁ - n ≠ b₁ by omega]) s1 with ⟨i1, j1, hi1, hj1, f1, g1, _, hh1, ht1⟩
  rcases skewRibbon_head_tail_of_betaDrop hn1 hcw hcm (hwb ▸ Finset.mem_insert_self _ _) (by omega)
    (by simp [hwb, show b₂ - n ≠ b₂ by omega]) s2 with ⟨i2, j2, hi2, hj2, f2, g2, _, hh2, ht2⟩
  have cg : ∀ (y : YoungDiagram) k, k < L →
      ((betaSetAt y L).filter (betaFun y L k < ·)).card = k := fun y k hk => by
    have : (betaSetAt y L).filter (betaFun y L k < ·) = (Finset.range k).image (betaFun y L) := by
      ext x; simp only [betaSetAt, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨⟨a, ha, e⟩, h⟩ => ⟨a, by
        by_contra g; rcases eq_or_lt_of_le (Nat.not_lt.1 g) with rfl | q
        · omega
        · have := betaFun_strictAnti (lam := y) q ha; omega, e⟩,
        fun ⟨a, ha, e⟩ => ⟨⟨a, by omega, e⟩, e ▸ betaFun_strictAnti ha hk⟩⟩
    rw [this, Finset.card_image_of_injOn fun a ha b hb e => by
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb; by_contra g
      rcases lt_or_gt_of_ne g with q | q
      · exact (ne_of_gt (betaFun_strictAnti (lam := y) q (by omega))) e
      · exact (ne_of_lt (betaFun_strictAnti (lam := y) q (by omega))) e, Finset.card_range]
  have ba : ∀ {y : YoungDiagram} {k b}, k < L → betaFun y L k = b →
      b + k - L = y.rowLen k - 1 ∧ b + k + 1 - L = y.rowLen k := fun {y k b} hk e => by
    have : y.rowLen k + L = b + k + 1 := by
      have := congrArg (· + (1 + k)) e; rw [betaFun, Nat.sub_sub, Nat.add_assoc,
        Nat.sub_add_cancel (by omega)] at this; omega
    exact ⟨by omega, by omega⟩
  refine ⟨_, _, (horizRibbonStrip_iff_inc_betas hn1 hcw _).2
    ⟨fun s => if s = 0 then u else if s = 1 then mD else w, [b₁, b₂], rfl, by simp [h12], rfl, rfl,
      fun _ _ => by dsimp only; split_ifs <;> assumption, fun s hs => by
        rcases s with _ | _ | _
        · exact ⟨rfl, hbm ▸ Finset.mem_insert_self _ _, hnb,
            by simp [hbm, mid, show b₁ - n ≠ b₁ by omega], s1⟩
        · exact ⟨rfl, hwb ▸ Finset.mem_insert_self _ _, by dsimp; omega,
            by simp [hwb, show b₂ - n ≠ b₂ by omega], s2⟩
        · simp at hs⟩, ?_, ?_, ?_, ?_⟩
  · have e : r1 = i1 := by rw [← c1, ← hbm, ← f1, cg mD i1 (by omega)]
    rw [e, (ba (by omega) f1).1]; exact hh1
  · have e : t1 = j1 := by rw [← c2, ← g1, cg u j1 hj1]
    rw [e, (ba hj1 g1).2]; exact ht1
  · have e : r2 = i2 := by rw [← c3, ← f2, cg w i2 (by omega)]
    rw [e, (ba (by omega) f2).1]; exact hh2
  · have e : t2 = j2 := by rw [← c4, ← hbm, ← g2, cg mD j2 hj2]
    rw [e, (ba hj2 g2).2]; exact ht2

private lemma mc5_yam {w : List ℕ} (k : ℕ) (hw : w.length = k)
    (h : ∀ j ≤ k, (w.drop j).count 1 ≤ (w.drop j).count 0 ∧ ∀ a, (w.drop j).count (a + 2) = 0) :
    IsYamanouchiWord w := fun suf ⟨pre, hp⟩ a => by
  have hj : pre.length ≤ k := by have := congrArg List.length hp; simp [hw] at this; omega
  rw [show suf = w.drop pre.length by simpa using congrArg (List.drop pre.length) hp]
  rcases a with _ | a'
  · exact (h _ hj).1
  · simp [(h _ hj).2 a']

private lemma mc5_yam_iff (m : ReadingMode) {n c : ℕ} (hn : 1 ≤ n) {lam : YoungDiagram}
    {T : RibbonTableau n lam (rectDiagram 2 c)} {t0 t1 : List (Finset (ℕ × ℕ))}
    (hT : T.1 = fun s => if s = 0 then t0 else if s = 1 then t1 else [])
    (L : List (ℕ × Finset (ℕ × ℕ))) (hch : L.IsChain (fun x y => ReadingPrecedes m x.2 y.2))
    (hpm : L.Perm ((t0.map (0, ·)) ++ (t1.map (1, ·)))) :
    IsModeYamanouchi m T ↔ IsYamanouchiWord (L.map Prod.fst) := by
  have hpw : ∀ {l : List (ℕ × Finset (ℕ × ℕ))},
      l.IsChain (fun x y => ReadingPrecedes m x.2 y.2) →
      l.Pairwise (fun x y => ReadingPrecedes m x.2 y.2) := by
    intro l; induction l with
    | nil => exact fun _ => .nil
    | cons x xs ih =>
      rcases xs with _ | ⟨y, ys⟩
      · exact fun _ => .cons (by simp) .nil
      · intro h; cases h with
        | cons_cons hr ht =>
        exact .cons (fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hr)
          fun hz' => readingPrecedes_trans m hr ((List.pairwise_cons.1 (ih ht)).1 z hz')) (ih ht)
  have hm : ∀ s R, (s, R) ∈ L ↔ R ∈ T.1 s := fun s _ => by
    rw [hpm.mem_iff, hT]; rcases s with _ | _ | _ <;> simp
  exact ⟨fun ⟨it, p1, m1, y1⟩ => by
    rcases exists_unique_reading_list m hn T with ⟨_, _, hu⟩
    rwa [hu L ⟨hpw hch, hm⟩, ← hu it ⟨p1, m1⟩], fun hy => ⟨L, hpw hch, hm, hy⟩⟩

private lemma mc5_tab2_step {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) {lam : YoungDiagram}
    {quot : Fin n → YoungDiagram} (hcr : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot)
    (T : RibbonTableau n lam (rectDiagram 2 c)) :
    ∃ mu q1, HasEmptyNCore n mu ∧ IsNQuotient n mu q1 ∧
      IsHorizRibbonStrip n ⊥ mu (T.1 0) ∧ IsHorizRibbonStrip n mu lam (T.1 1) ∧
      (∀ s, 2 ≤ s → T.1 s = []) ∧ (∀ r, IsOrdinaryHorizStrip (q1 r) (quot r)) ∧
      (∀ r i, 1 ≤ i → (q1 r).rowLen i = 0) ∧ ∑ r, (q1 r).rowLen 0 = c := by
  classical
  rcases T.2 with ⟨sh, h0, hl, M, hM0, hM⟩
  have h2 : sh 2 = lam := by
    by_cases h : 2 ≤ M
    · have hs : ∀ m, sh (m + 2) = sh 2 := fun m => by
        induction m with
        | zero => rfl
        | succ k ih =>
          have lk := hl (k + 2)
          simp only [rowLen_rectDiagram, show ¬ k + 2 < 2 by omega, ↓reduceIte] at lk
          rcases lk.2 with ⟨nu, a, b, _, _⟩
          have e1 : nu 0 = sh (k + 2) := a
          have e2 : nu 0 = sh (k + 3) := lk.1 ▸ b
          exact e2.symm.trans (e1.trans ih)
      exact (hs (M - 2)).symm.trans ((congrArg sh (by omega : M - 2 + 2 = M)).trans hM)
    · have := hM0 1 (by omega); simp [rowLen_rectDiagram] at this; omega
  have l0 := hl 0; have l1 := hl 1
  simp only [h0, h2, rowLen_rectDiagram, Nat.zero_lt_succ, Nat.one_lt_succ_succ,
    ↓reduceIte] at l0 l1
  have hb : IsNQuotient n ⊥ (fun _ : Fin n => rectDiagram 1 0) :=
    (singleRowState_core_quot hn (fun _ => 0) (colLen_zero_le_iff.2 fun i _ => mc5_bot_rl i) (by
      ext x; simp only [mc5_beta_bot, Finset.mem_range, Finset.mem_image, Finset.mem_univ, zero_mul,
        zero_add, true_and]; exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨r, h⟩ => h ▸ r.2⟩)).2.1
  rcases (nakayama_abacus_core_quotient hn (sh 1)).2.1 with ⟨q1, hq1, _⟩
  rcases (stanton_white_horiz_strip_iff hn (sh 1) lam q1 quot hcr hq1 hq c).1
    ⟨T.1 1, l1.2, l1.1⟩ with ⟨hc1, st1, _⟩
  rcases (stanton_white_horiz_strip_iff hn ⊥ (sh 1) (fun _ => rectDiagram 1 0) q1 hc1 hb hq1 c).1
    ⟨T.1 0, l0.2, l0.1⟩ with ⟨_, st0, df0⟩
  have h1r : ∀ (r : Fin n) i, 1 ≤ i → (q1 r).rowLen i = 0 := fun r i _ => by
    simpa [show i - 1 + 1 = i by omega, rowLen_rectDiagram] using (st0 r).2 (i - 1)
  refine ⟨sh 1, q1, hc1, hq1, l0.2, l1.2, fun s hs => by
    simpa [rowLen_rectDiagram, show ¬ s < 2 by omega] using (hl s).1, st1, h1r, ?_⟩
  simpa [card_rectDiagram, fun r => cells_card_eq_sum_rowLen (q1 r)
    (colLen_zero_le_iff.2 (h1r r))] using df0

private lemma mc5_tab2_eq {n c : ℕ} (hn : 1 ≤ n) {mu mu' lam : YoungDiagram}
    {T X : RibbonTableau n lam (rectDiagram 2 c)} {t0 t1 : List (Finset (ℕ × ℕ))}
    (hX : X.1 = fun s => if s = 0 then t0 else if s = 1 then t1 else [])
    (l0 : IsHorizRibbonStrip n ⊥ mu' (T.1 0)) (l1 : IsHorizRibbonStrip n mu' lam (T.1 1))
    (le : ∀ s, 2 ≤ s → T.1 s = []) (s0 : IsHorizRibbonStrip n ⊥ mu t0)
    (s1 : IsHorizRibbonStrip n mu lam t1) (hm : mu' = mu) : T = X :=
  Subtype.ext (funext fun s => by
    rw [hX]; rcases s with _ | _ | s'
    · exact (horiz_ribbon_strip_unique_and_top_boundary hn ⊥ _).1 _ _ (hm ▸ l0) s0
    · exact (horiz_ribbon_strip_unique_and_top_boundary hn _ lam).1 _ _ (hm ▸ l1) s1
    · simpa using le (s' + 2) (by omega))

private lemma mc5_mk2_tab {n c : ℕ} {mu lam : YoungDiagram} {t0 t1 : List (Finset (ℕ × ℕ))}
    (h0 : IsHorizRibbonStrip n ⊥ mu t0) (h1 : IsHorizRibbonStrip n mu lam t1)
    (e0 : t0.length = c) (e1 : t1.length = c) :
    ∃ T : RibbonTableau n lam (rectDiagram 2 c),
      T.1 = fun s => if s = 0 then t0 else if s = 1 then t1 else [] :=
  ⟨⟨fun s => if s = 0 then t0 else if s = 1 then t1 else [],
    ⟨fun s => if s = 0 then ⊥ else if s = 1 then mu else lam, rfl, fun s => by
      rcases s with _ | _ | s'
      · simp [rowLen_rectDiagram, h0, e0]
      · simp [rowLen_rectDiagram, h1, e1]
      · dsimp only; rw [if_neg (by omega), if_neg (by omega), rowLen_rectDiagram, if_neg (by omega)]
        exact ⟨rfl, fun _ => lam, rfl, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      2, fun s _ => by simp [rowLen_rectDiagram, show ¬ s < 2 by omega], rfl⟩⟩, rfl⟩

private lemma mc5_dom_setup :
    let lam := rectDiagram 3 4
    let mu := twoRowDiagram 4 2
    let quot : Fin 2 → YoungDiagram := fun r =>
      if r.1 = 0 then rectDiagram 1 2 else rectDiagram 2 2
    let qmu : Fin 2 → YoungDiagram := fun r =>
      if r.1 = 0 then rectDiagram 1 1 else rectDiagram 1 2
    HasEmptyNCore 2 lam ∧ IsNQuotient 2 lam quot ∧ HasEmptyNCore 2 mu ∧ IsNQuotient 2 mu qmu ∧
    ∃ R0 R1 R2 S0 S1 S2 : Finset (ℕ × ℕ),
      IsHorizRibbonStrip 2 ⊥ mu [R0, R1, R2] ∧ IsHorizRibbonStrip 2 mu lam [S0, S1, S2] ∧
      IsRibbonHead R0 (0, 0) ∧ IsRibbonTail R0 (1, 0) ∧
      IsRibbonHead R1 (0, 1) ∧ IsRibbonTail R1 (1, 1) ∧
      IsRibbonHead R2 (0, 3) ∧ IsRibbonTail R2 (0, 2) ∧
      IsRibbonHead S0 (2, 1) ∧ IsRibbonTail S0 (2, 0) ∧
      IsRibbonHead S1 (1, 2) ∧ IsRibbonTail S1 (2, 2) ∧
      IsRibbonHead S2 (1, 3) ∧ IsRibbonTail S2 (2, 3) := by
  classical
  intro lam mu quot qmu
  have hcL : lam.colLen 0 ≤ 2 * 2 := colLen_zero_le_iff.2 fun i hi => by
    simp [lam, rowLen_rectDiagram, show ¬ i < 3 by omega]
  have hbL : betaSetAt lam 4 = {0, 5, 6, 7} := by
    ext x; simp only [betaSetAt, betaFun, lam, rowLen_rectDiagram, Finset.mem_image,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi, h⟩ => by rcases i with _ | _ | _ | _ | _ <;> simp at hi h <;> omega,
      by rintro (rfl | rfl | rfl | rfl); exacts [⟨3, by omega, rfl⟩, ⟨2, by omega, rfl⟩,
        ⟨1, by omega, rfl⟩, ⟨0, by omega, rfl⟩]⟩
  have hrq : ∀ r, runnerQuotAt 2 lam 4 r = if r = 0 then {0, 3} else if r = 1 then {2, 3} else ∅ :=
    fun r => by
      ext q; simp only [runnerQuotAt, hbL, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨x, ⟨hx, hm⟩, hq⟩ => ?_, fun h => ?_⟩
      · rcases hx with rfl | rfl | rfl | rfl <;> (rw [← hq, ← hm]; simp)
      · rcases r with _ | _ | _
        · rcases (by simpa using h : q = 0 ∨ q = 3) with rfl | rfl
          exacts [⟨0, by simp, rfl⟩, ⟨6, by simp, rfl⟩]
        · rcases (by simpa using h : q = 2 ∨ q = 3) with rfl | rfl
          exacts [⟨5, by simp, rfl⟩, ⟨7, by simp, rfl⟩]
        · simp at h
  have hcqM := singleRowState_core_quot (n := 2) (lam := mu) (by omega)
    (fun r : Fin 2 => if r.1 = 0 then 1 else 2)
    (colLen_zero_le_iff.2 fun i _ => by
      rw [rowLen_twoRowDiagram (by omega)]; split_ifs <;> omega) (by
      ext x; simp only [betaSetAt, betaFun, mu, rowLen_twoRowDiagram (show 2 ≤ 4 by omega),
        Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and, Fin.exists_fin_two]
      exact ⟨fun ⟨i, hi, h⟩ => by rcases i with _ | _ | _ <;> simp at hi h ⊢ <;> omega,
        by rintro (rfl | rfl); exacts [⟨1, by omega, rfl⟩, ⟨0, by omega, rfl⟩]⟩)
  have hb3 : ∀ r c, r ≤ 2 → betaSetAt (rectDiagram r c) 2 = {if r = 2 then c else 0,
      (if 1 ≤ r then c else 0) + 1} := fun r c hr => by
    ext q; simp only [betaSetAt, betaFun, rowLen_rectDiagram, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi, h⟩ => by
        rcases i with _ | _ | _ <;> simp at hi h <;> split_ifs at h ⊢ <;> omega,
      by rintro (rfl | rfl) <;> [exact ⟨1, by omega, by split_ifs <;> simp <;> omega⟩;
        exact ⟨0, by omega, by split_ifs <;> simp <;> omega⟩]⟩
  have rib2 : ∀ p q : ℕ × ℕ, AreAdjCells p q → IsRibbon 2 {p, q} := fun p q ha =>
    ⟨Finset.card_pair fun h => by subst h; dsimp [AreAdjCells] at ha; omega,
     fun r c ⟨a, b, d, _⟩ => by
       simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at a b d; omega,
     fun A hs ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u, hu, v, hv, by
       have u1 := hs hu; have ⟨v1, v2⟩ := Finset.mem_sdiff.1 hv
       have hs' : AreAdjCells q p := by dsimp [AreAdjCells] at ha ⊢; omega
       simp only [Finset.mem_insert, Finset.mem_singleton] at u1 v1
       rcases u1 with rfl | rfl <;> rcases v1 with rfl | rfl <;>
         first | exact ha | exact hs' | exact absurd hu v2⟩⟩
  have mk3 : ∀ (nu : Fin 4 → YoungDiagram) (t : Fin 3 → Finset (ℕ × ℕ)) (h : Fin 3 → ℕ × ℕ),
      (∀ i : Fin 3, nu i.castSucc ≤ nu i.succ ∧ t i = (nu i.succ).cells \ (nu i.castSucc).cells ∧
        IsRibbon 2 (t i) ∧ IsRibbonHead (t i) (h i)) →
      ((h 1).1 ≤ (h 0).1 ∧ (h 0).2 < (h 1).2) → ((h 2).1 ≤ (h 1).1 ∧ (h 1).2 < (h 2).2) →
      IsHorizRibbonStrip 2 (nu 0) (nu 3) [t 0, t 1, t 2] := fun nu t h hr c0 c1 =>
    ⟨fun k => if hk : k < 4 then nu ⟨k, hk⟩ else nu 3, rfl, rfl,
      fun ⟨k, hk⟩ => by
        match k, hk with
        | 0, _ => exact ⟨(hr 0).2.1, (hr 0).1, (hr 0).2.1 ▸ (hr 0).2.2.1⟩
        | 1, _ => exact ⟨(hr 1).2.1, (hr 1).1, (hr 1).2.1 ▸ (hr 1).2.2.1⟩
        | 2, _ => exact ⟨(hr 2).2.1, (hr 2).1, (hr 2).2.1 ▸ (hr 2).2.2.1⟩
        | _ + 3, hk => change _ + 3 < 3 at hk; omega,
      fun ⟨a, ha⟩ ⟨b, hb⟩ hab u v hu hv => by
        have eh : ∀ k (hk : k < 3) w, IsRibbonHead ([t 0, t 1, t 2].get ⟨k, hk⟩) w →
            w = h ⟨k, hk⟩ := fun k hk _ hw => by
          rcases k with _ | _ | _ | _
          · exact mc5_huniq hw (hr 0).2.2.2
          · exact mc5_huniq hw (hr 1).2.2.2
          · exact mc5_huniq hw (hr 2).2.2.2
          · omega
        rw [eh a ha u hu, eh b hb v hv]; change a < b at hab
        have : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 0 ∧ b = 2 := by
          change a < 3 at ha; change b < 3 at hb; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [c0, c1, ⟨le_trans c1.1 c0.1, lt_trans c0.2 c1.2⟩]⟩
  have hht :
      IsRibbonHead {(0, 0), (1, 0)} (0, 0) ∧ IsRibbonTail {(0, 0), (1, 0)} (1, 0) ∧
      IsRibbonHead {(0, 1), (1, 1)} (0, 1) ∧ IsRibbonTail {(0, 1), (1, 1)} (1, 1) ∧
      IsRibbonHead {(0, 2), (0, 3)} (0, 3) ∧ IsRibbonTail {(0, 2), (0, 3)} (0, 2) ∧
      IsRibbonHead {(2, 0), (2, 1)} (2, 1) ∧ IsRibbonTail {(2, 0), (2, 1)} (2, 0) ∧
      IsRibbonHead {(1, 2), (2, 2)} (1, 2) ∧ IsRibbonTail {(1, 2), (2, 2)} (2, 2) ∧
      IsRibbonHead {(1, 3), (2, 3)} (1, 3) ∧ IsRibbonTail {(1, 3), (2, 3)} (2, 3) := by
    simp only [IsRibbonHead, IsRibbonTail, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, true_or, or_true, true_and]; omega
  have h24 : 2 ≤ 4 := by omega
  have h34 : 3 ≤ 4 := by omega
  refine ⟨(hasEmptyNCore_iff_runners_at (by omega) lam hcL).2 fun r hr => by
      rcases r with _ | _ | _ <;> [simp [hrq]; simp [hrq]; omega],
    (isNQuotient_iff_at (by omega) lam quot (m := 2) hcL).2 fun r => by
      have c03 : ({0, 3} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      have c23 : ({2, 3} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      fin_cases r <;> refine ⟨?_, ?_⟩ <;>
        simp [quot, hrq, c03, c23, hb3 1 2 (by omega), hb3 2 2 le_rfl, colLen_rectDiagram],
    hcqM.1, (by convert hcqM.2.1 using 1; ext r; fin_cases r <;> rfl), _, _, _, _, _, _,
    mk3 (fun i => match i.1 with | 0 => ⊥ | 1 => rectDiagram 2 1 | 2 => rectDiagram 2 2 | _ => mu)
      (fun i => match i.1 with
        | 0 => {(0, 0), (1, 0)} | 1 => {(0, 1), (1, 1)} | _ => {(0, 2), (0, 3)})
      (fun i => match i.1 with | 0 => (0, 0) | 1 => (0, 1) | _ => (0, 3))
      (fun i => by
        fin_cases i <;> dsimp only [Fin.castSucc_mk, Fin.succ_mk] <;>
          refine ⟨le_iff_rowLen_le.2 fun _ => by
              simp only [mu, mc5_bot_rl, rowLen_rectDiagram, rowLen_twoRowDiagram h24]
              split_ifs <;> omega,
            by ext ⟨a, b⟩; simp only [Finset.mem_sdiff, YoungDiagram.mem_cells,
                 YoungDiagram.mem_iff_lt_rowLen, mu, mc5_bot_rl, rowLen_rectDiagram,
                 rowLen_twoRowDiagram h24, Finset.mem_insert, Finset.mem_singleton,
                 Prod.mk.injEq]; split_ifs <;> omega,
            rib2 _ _ (by dsimp [AreAdjCells]; omega), by simp [hht]⟩)
      (by constructor <;> simp) (by constructor <;> simp),
    mk3 (fun i => match i.1 with
        | 0 => mu | 1 => threeRowDiagram 4 2 2 | 2 => threeRowDiagram 4 3 3 | _ => lam)
      (fun i => match i.1 with
        | 0 => {(2, 0), (2, 1)} | 1 => {(1, 2), (2, 2)} | _ => {(1, 3), (2, 3)})
      (fun i => match i.1 with | 0 => (2, 1) | 1 => (1, 2) | _ => (1, 3))
      (fun i => by
        fin_cases i <;> dsimp only [Fin.castSucc_mk, Fin.succ_mk] <;>
          refine ⟨le_iff_rowLen_le.2 fun _ => by
              simp only [mu, lam, rowLen_rectDiagram, rowLen_twoRowDiagram h24,
                rowLen_threeRowDiagram h24 le_rfl, rowLen_threeRowDiagram h34 le_rfl]
              split_ifs <;> omega,
            by ext ⟨a, b⟩; simp only [Finset.mem_sdiff, YoungDiagram.mem_cells,
                 YoungDiagram.mem_iff_lt_rowLen, mu, lam, rowLen_rectDiagram,
                 rowLen_twoRowDiagram h24, rowLen_threeRowDiagram h24 le_rfl,
                 rowLen_threeRowDiagram h34 le_rfl, Finset.mem_insert, Finset.mem_singleton,
                 Prod.mk.injEq]; split_ifs <;> omega,
            rib2 _ _ (by dsimp [AreAdjCells]; omega), by simp [hht]⟩)
      (by constructor <;> simp) (by constructor <;> simp), hht⟩

/-- Domino (`n = 2`) counterexample on `λ = rectDiagram 3 4` (`|λ| = 12`, `2`-quotient
`((2), (2, 2))`) at `γ = rectDiagram 2 3`: `c_γ = 0` and `|SSRT_2(λ, γ)| = 1`, with Yamanouchi
counts `(colTail, colHead, rowHead, rowTail, diag) = (0, 0, 1, 1, 1)`. -/
theorem domino_row_and_diag_counterexample :
    let lam := rectDiagram 3 4
    let gam := rectDiagram 2 3
    let quot : Fin 2 → YoungDiagram := fun r =>
      if r.1 = 0 then rectDiagram 1 2 else rectDiagram 2 2
    HasEmptyNCore 2 lam ∧
    IsNQuotient 2 lam quot ∧
    lam.cells.card = 12 ∧
    (∃ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c ∧ c gam = 0) ∧
    Nat.card (RibbonTableau 2 lam gam) = 1 ∧
    yamanouchiCard .colTail 2 lam gam = 0 ∧
    yamanouchiCard .colHead 2 lam gam = 0 ∧
    yamanouchiCard .rowHead 2 lam gam = 1 ∧
    yamanouchiCard .rowTail 2 lam gam = 1 ∧
    yamanouchiCard .diag 2 lam gam = 1 := by
  classical
  intro lam gam quot
  rcases mc5_dom_setup with ⟨hc, hq, hmc, hmq, R0, R1, R2, S0, S1, S2, hs0, hs1,
    h0, t0, h1, t1, h2, t2, u0, v0, u1, v1, u2, v2⟩
  rcases mc5_mk2_tab (c := 3) hs0 hs1 rfl rfl with ⟨T₀, hT₀⟩
  have huniq : ∀ T : RibbonTableau 2 lam gam, T = T₀ := fun T => by
    rcases mc5_tab2_step (n := 2) (c := 3) (by omega) (by omega) hc hq T with
      ⟨m1, q1, hc1, hq1, l0, l1, le, st1, h1r, df⟩
    have a1 := le_iff_rowLen_le.1 (st1 1).1 0; have a2 := (st1 1).2 0
    have a0 := le_iff_rowLen_le.1 (st1 0).1 0
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by ext i; fin_cases i <;> simp,
      Finset.sum_pair (by simp)] at df
    have hq1v : (q1 1).rowLen 0 = 2 := by
      change (q1 1).rowLen 0 ≤ (quot 1).rowLen 0 at a1
      change (quot 1).rowLen 1 ≤ (q1 1).rowLen 0 at a2
      rw [show (quot 1).rowLen 0 = 2 by simp [quot, rowLen_rectDiagram]] at a1
      rw [show (quot 1).rowLen 1 = 2 by simp [quot, rowLen_rectDiagram]] at a2; omega
    have hq0v : (q1 0).rowLen 0 = 1 := by omega
    have hqe : q1 = fun r => if r.1 = 0 then rectDiagram 1 1 else rectDiagram 1 2 :=
      funext fun r => ext_rowLen fun i => by
        fin_cases r <;> rcases i with _ | _
        · simpa [rowLen_rectDiagram] using hq0v
        · simp [rowLen_rectDiagram, h1r 0 _ (Nat.succ_pos _)]
        · simpa [rowLen_rectDiagram] using hq1v
        · simp [rowLen_rectDiagram, h1r 1 _ (Nat.succ_pos _)]
    exact mc5_tab2_eq (by omega) hT₀ l0 l1 le hs0 hs1
      (((empty_core_quotient_bijection (by omega)).1 _).unique ⟨hc1, hqe ▸ hq1⟩ ⟨hmc, hmq⟩)
  have hlok : ∀ m (L : List (ℕ × Finset (ℕ × ℕ))),
      L.IsChain (fun x y => ReadingPrecedes m x.2 y.2) →
      L.Perm [(0, R0), (0, R1), (0, R2), (1, S0), (1, S1), (1, S2)] →
      yamanouchiCard m 2 lam gam = if IsYamanouchiWord (L.map Prod.fst) then 1 else 0 :=
    fun m L hch hpm => by
      by_cases h : IsModeYamanouchi m T₀
      · rw [if_pos ((mc5_yam_iff m (by omega) hT₀ L hch hpm).1 h)]
        exact Nat.card_eq_one_iff_exists.2 ⟨⟨T₀, h⟩, fun ⟨T, _⟩ => Subtype.ext (huniq T)⟩
      · rw [if_neg fun g => h ((mc5_yam_iff m (by omega) hT₀ L hch hpm).2 g)]
        exact @Nat.card_of_isEmpty {T : RibbonTableau 2 lam gam // IsModeYamanouchi m T}
          ⟨fun ⟨T, hT⟩ => h (huniq T ▸ hT)⟩
  have pct : [(1, S0), (0, R0), (0, R1), (1, S1), (0, R2), (1, S2)].Perm
      [(0, R0), (0, R1), (0, R2), (1, S0), (1, S1), (1, S2)] :=
    (List.Perm.cons _ (.cons _ (.cons _ (List.Perm.swap (0, R2) (1, S1) _)))).trans
      (List.perm_middle (l₁ := [(0, R0), (0, R1), (0, R2)]) (a := (1, S0))
        (l₂ := [(1, S1), (1, S2)])).symm
  have hy1 : IsYamanouchiWord [1, 1, 1, 0, 0, 0] := mc5_yam 6 rfl fun j _ => by
    match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp | _ + 7 => omega
  have c6 : ∀ m (a b c d e f : ℕ × Finset (ℕ × ℕ)), ReadingPrecedes m a.2 b.2 →
      ReadingPrecedes m b.2 c.2 → ReadingPrecedes m c.2 d.2 → ReadingPrecedes m d.2 e.2 →
      ReadingPrecedes m e.2 f.2 → [a, b, c, d, e, f].IsChain (ReadingPrecedes m ·.2 ·.2) :=
    fun _ _ _ _ _ _ _ q1 q2 q3 q4 q5 =>
      .cons_cons q1 (.cons_cons q2 (.cons_cons q3 (.cons_cons q4 (.cons_cons q5 (.singleton _)))))
  refine ⟨hc, hq, by simp [lam, card_rectDiagram],
    ⟨fun nu => if IsOrdinaryHorizStrip (rectDiagram 2 2) nu ∧ nu.cells.card = 6 then 1 else 0,
     fun N => by
       rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by ext i; fin_cases i <;> simp,
        Finset.prod_pair (by simp)]
       simp only [quot, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
         mul_comm (schurPoly N (rectDiagram 1 2)), pieri_schurPoly, card_rectDiagram]
       exact finsum_congr fun _ => by split_ifs <;> simp,
     if_neg fun ⟨st, _⟩ => by have := st.2 0; simp [gam, rowLen_rectDiagram] at this⟩,
    Nat.card_eq_one_iff_exists.2 ⟨T₀, huniq⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlok .colTail _
      (c6 .colTail (1, S0) (0, R0) (0, R1) (1, S1) (0, R2) (1, S2) ⟨_, _, v0, t0, by omega⟩
      ⟨_, _, t0, t1, by omega⟩ ⟨_, _, t1, v1, by omega⟩ ⟨_, _, v1, t2, by omega⟩
      ⟨_, _, t2, v2, by omega⟩) pct]
    exact if_neg fun h => by have := h [1] ⟨[1, 0, 0, 1, 0], rfl⟩ 0; simp at this
  · rw [hlok .colHead _
      (c6 .colHead (0, R0) (1, S0) (0, R1) (1, S1) (1, S2) (0, R2) ⟨_, _, h0, u0, by omega⟩
      ⟨_, _, u0, h1, by omega⟩ ⟨_, _, h1, u1, by omega⟩ ⟨_, _, u1, u2, by omega⟩
      ⟨_, _, u2, h2, by omega⟩) (.cons _ ((List.Perm.cons _ (.cons _
        (List.perm_append_singleton (0, R2) [(1, S1), (1, S2)]))).trans
          (List.perm_middle (l₁ := [(0, R1), (0, R2)]) (a := (1, S0))
            (l₂ := [(1, S1), (1, S2)])).symm))]
    exact if_neg fun h => by have := h [1, 1, 0] ⟨[0, 1, 0], rfl⟩ 0; simp at this
  · rw [hlok .rowHead _
      (c6 .rowHead (1, S0) (1, S1) (1, S2) (0, R0) (0, R1) (0, R2) ⟨_, _, u0, u1, by omega⟩
      ⟨_, _, u1, u2, by omega⟩ ⟨_, _, u2, h0, by omega⟩ ⟨_, _, h0, h1, by omega⟩
      ⟨_, _, h1, h2, by omega⟩) (List.perm_append_comm (l₁ := [_, _, _]))]; exact if_pos hy1
  · rw [hlok .rowTail _
      (c6 .rowTail (1, S0) (1, S1) (1, S2) (0, R0) (0, R1) (0, R2) ⟨_, _, v0, v1, by omega⟩
      ⟨_, _, v1, v2, by omega⟩ ⟨_, _, v2, t0, by omega⟩ ⟨_, _, t0, t1, by omega⟩
      ⟨_, _, t1, t2, by omega⟩) (List.perm_append_comm (l₁ := [_, _, _]))]; exact if_pos hy1
  · rw [hlok .diag _ (c6 .diag (1, S0) (0, R0) (1, S1) (0, R1) (1, S2) (0, R2)
      ⟨_, _, u0, h0, by dsimp; omega⟩ ⟨_, _, h0, u1, by dsimp; omega⟩
      ⟨_, _, u1, h1, by dsimp; omega⟩ ⟨_, _, h1, u2, by dsimp; omega⟩
      ⟨_, _, u2, h2, by dsimp; omega⟩) ((List.Perm.cons _ (.cons _ (.swap _ _ _))).trans
        ((List.Perm.cons _ (.cons _ (.cons _ (.cons _ (.swap _ _ _))))).trans pct))]
    exact if_pos (mc5_yam 6 rfl fun j _ => by
      match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp | _ + 7 => omega)

/-- Unbounded extinction family for all `n ≥ 3` and `m ≥ 1`: on `extinctionShape n m` (weight
`(3m + 1)n`, `n`-quotient `(⊥, ..., ⊥, (m + 1), (m), (m))`) at `γ = (2m, m + 1)`, `c_γ = m`,
`colTail`, `colHead`, `diag` all vanish, `rowHead` gives `m`, and `rowTail` gives `⌊m(m+7)/6⌋`. -/
theorem unbounded_col_extinction_all_ge_three {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) :
    let lam := extinctionShape n m
    let gam := twoRowDiagram (2 * m) (m + 1)
    let quot : Fin n → YoungDiagram := fun r =>
      if r.1 = n - 3 then rectDiagram 1 (m + 1)
      else if r.1 = n - 2 ∨ r.1 = n - 1 then rectDiagram 1 m
      else ⊥
    HasEmptyNCore n lam ∧
    IsNQuotient n lam quot ∧
    lam.cells.card = (3 * m + 1) * n ∧
    (∃ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c ∧ c gam = m) ∧
    Nat.card (RibbonTableau n lam gam) = (m + 3) * (m + 2) / 2 - 2 ∧
    yamanouchiCard .colTail n lam gam = 0 ∧
    yamanouchiCard .colHead n lam gam = 0 ∧
    yamanouchiCard .diag n lam gam = 0 ∧
    yamanouchiCard .rowHead n lam gam = m ∧
    yamanouchiCard .rowTail n lam gam = m * (m + 7) / 6 := by
  have h := threeRunner_exact_yamanouchi (n := n) (m := m) (ex := 1) hn le_rfl hm
  have hq : (fun r : Fin n => rectDiagram 1
      (if r.1 = n - 3 then m + 1 else if r.1 = n - 2 ∨ r.1 = n - 1 then m else 0)) =
      fun r => if r.1 = n - 3 then rectDiagram 1 (m + 1)
        else if r.1 = n - 2 ∨ r.1 = n - 1 then rectDiagram 1 m else ⊥ :=
    funext fun _ => by split_ifs <;> simp [rectDiagram_zero_right]
  simpa only [one_ne_zero, ↓reduceIte, hq, show m + 1 + m - 1 = 2 * m by omega,
    show m - 1 + 1 = m by omega, show 3 - 1 = 2 from rfl, Nat.sub_self, Nat.sub_zero] using h

/-- Weight-`4n` minimal counterexample for column and diagonal readings (`n ≥ 3`): `minColShape n`
(quotient `(⊥, ..., ⊥, (2), (1), (1))`) at `γ = rectDiagram 2 2` has `c_γ = 1`, `|SSRT_n| = 4`,
and Yamanouchi counts `(colTail, colHead, diag, rowHead, rowTail) = (0, 0, 0, 1, 1)`. -/
theorem minimal_col_counterexample_all_ge_three {n : ℕ} (hn : 3 ≤ n) :
    let lam := minColShape n
    let gam := rectDiagram 2 2
    let quot : Fin n → YoungDiagram := fun r =>
      if r.1 = n - 3 then rectDiagram 1 2
      else if r.1 = n - 2 ∨ r.1 = n - 1 then rectDiagram 1 1
      else ⊥
    HasEmptyNCore n lam ∧
    IsNQuotient n lam quot ∧
    lam.cells.card = 4 * n ∧
    (∃ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c ∧ c gam = 1) ∧
    Nat.card (RibbonTableau n lam gam) = 4 ∧
    yamanouchiCard .colTail n lam gam = 0 ∧
    yamanouchiCard .colHead n lam gam = 0 ∧
    yamanouchiCard .diag n lam gam = 0 ∧
    yamanouchiCard .rowHead n lam gam = 1 ∧
    yamanouchiCard .rowTail n lam gam = 1 := by
  simpa only [show extinctionShape n 1 = minColShape n by simp [extinctionShape, minColShape],
    twoRowDiagram_self 2] using unbounded_col_extinction_all_ge_three hn le_rfl

private lemma mc5_mid {n : ℕ} (hn : 3 ≤ n) (s : ℕ) (hs : s ≤ 1) :
    ∃ mu : YoungDiagram, mu.colLen 0 ≤ 2 * n ∧
      (∀ x, x ∈ betaSetAt mu (2 * n) ↔ x < n ∨ (n + 3 ≤ x ∧ x < 2 * n) ∨
        x = n + (1 - s) ∨ x = 2 * n + s ∨ x = 2 * n + 2) ∧
      HasEmptyNCore n mu ∧
      IsNQuotient n mu (fun r => if r.1 = s ∨ r.1 = 2 then rectDiagram 1 1 else ⊥) := by
  classical
  let u : Fin n → ℕ := fun r => if r.1 = s ∨ r.1 = 2 then 1 else 0
  let B : Finset ℕ := Finset.univ.image fun r : Fin n => u r * n + r.1
  have hB : B.card = n := (Finset.card_image_of_injective _ fun a b h => Fin.ext (by
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt] using congrArg (· % n) h)).trans
    (Finset.card_fin n)
  rcases mc5_yd_of_beta (L := n) B hB with ⟨mu, hcm, hbm⟩
  rcases singleRowState_core_quot (by omega) u hcm hbm with ⟨hc, hq, _⟩
  have hqe : (fun r => rectDiagram 1 (u r)) =
      fun r : Fin n => if r.1 = s ∨ r.1 = 2 then rectDiagram 1 1 else ⊥ :=
    funext fun _ => by dsimp [u]; split_ifs <;> simp [rectDiagram_zero_right]
  refine ⟨mu, le_trans hcm (by omega), fun x => ?_, hc, hqe ▸ hq⟩
  have : x ∈ betaSetAt mu (2 * n) ↔ x < n ∨ x - n ∈ betaSetAt mu n ∧ n ≤ x := by
    simp only [betaSetAt, betaFun, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨i, hi, e⟩ => ?_, fun h => h.elim (fun l => ⟨2 * n - 1 - x, by omega, by
      rw [colLen_zero_le_iff.1 hcm _ (by omega)]; omega⟩) fun ⟨⟨i, hi, e⟩, _⟩ =>
        ⟨i, by omega, by omega⟩⟩
    by_cases h : i < n
    · exact Or.inr ⟨⟨i, h, by omega⟩, by omega⟩
    · rw [colLen_zero_le_iff.1 hcm i (by omega)] at e; omega
  rw [this, hbm]; simp only [B, u, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hx => hx.elim Or.inl fun ⟨⟨r, e⟩, _⟩ => by have := r.2; split_ifs at e <;> omega, ?_⟩
  rintro (h | h | rfl | rfl | rfl)
  · exact Or.inl h
  · exact Or.inr ⟨⟨⟨x - n, by omega⟩, by dsimp; rw [if_neg (by omega)]; omega⟩, by omega⟩
  · exact Or.inr ⟨⟨⟨1 - s, by omega⟩, by dsimp; rw [if_neg (by omega)]; omega⟩, by omega⟩
  · exact Or.inr ⟨⟨⟨s, by omega⟩, by dsimp; rw [if_pos (Or.inl rfl)]; omega⟩, by omega⟩
  · exact Or.inr ⟨⟨⟨2, by omega⟩, by dsimp; rw [if_pos (Or.inr rfl)]; omega⟩, by omega⟩

private lemma mc5_mr_schur {n : ℕ} (hn : 3 ≤ n) :
    ∃ c, IsSchurProductExpansion (fun r : Fin n => if r.1 = 0 ∨ r.1 = 1 then rectDiagram 1 1
      else if r.1 = 2 then rectDiagram 2 1 else ⊥) c ∧ c (rectDiagram 2 2) = 1 := by
  classical
  set c₁ : YoungDiagram → ℕ := fun nu => if nu = rectDiagram 2 1 then 1 else 0
  rcases pieri_step_expansion {rectDiagram 2 1} c₁ 1 with ⟨S₂, c₂, hs2, hv2, hm2⟩
  rcases pieri_step_expansion S₂ c₂ 1 with ⟨S₃, c₃, hs3, hv3, hm3⟩
  refine ⟨c₃, expansion_of_finset _ S₃ c₃ hs3 fun N => ?_, ?_⟩
  · rw [← hm3 N, ← hm2 N]; simp only [c₁, Finset.sum_singleton, ↓reduceIte, Nat.cast_one, one_mul]
    let t : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    rw [← Finset.prod_subset (Finset.subset_univ t) fun r _ h => by
      simp only [t, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at h
      simp [h.1, h.2.1, h.2.2, schurPoly_bot]]
    rw [Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp [Fin.ext_iff]),
      Finset.prod_singleton]
    dsimp only; rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), if_neg (by omega), if_pos rfl,
      mul_comm (schurPoly N (rectDiagram 2 1)), mul_assoc,
      mul_comm (schurPoly N (rectDiagram 2 1))]
  · have hok : (IsOrdinaryHorizStrip (rectDiagram 2 1) (twoRowDiagram 2 1) ∧
        (twoRowDiagram 2 1).cells.card = (rectDiagram 2 1).cells.card + 1) ∧
        IsOrdinaryHorizStrip (twoRowDiagram 2 1) (rectDiagram 2 2) ∧
        (rectDiagram 2 2).cells.card = (twoRowDiagram 2 1).cells.card + 1 := by
      have h12 : 1 ≤ 2 := by omega
      exact ⟨⟨⟨le_iff_rowLen_le.2 fun i => by
            simp only [rowLen_rectDiagram, rowLen_twoRowDiagram h12]; split_ifs <;> omega,
          fun i => by rcases i with _ | _ <;>
            simp [rowLen_rectDiagram, rowLen_twoRowDiagram h12]⟩,
          by simp [card_twoRowDiagram h12, card_rectDiagram]⟩,
        ⟨le_iff_rowLen_le.2 fun i => by
            simp only [rowLen_rectDiagram, rowLen_twoRowDiagram h12]; split_ifs <;> omega,
          fun i => by rcases i with _ | _ <;>
            simp [rowLen_rectDiagram, rowLen_twoRowDiagram h12]⟩,
        by simp [card_twoRowDiagram h12, card_rectDiagram]⟩
    rw [hv3, Finset.sum_eq_single (twoRowDiagram 2 1) (fun mu _ hne => by
      split_ifs with h
      · rw [hv2, Finset.sum_singleton]; split_ifs with h'
        · refine absurd (ext_rowLen fun i => ?_) hne
          have g1 := le_iff_rowLen_le.1 h'.1.1 0; have g2 := le_iff_rowLen_le.1 h.1.1 0
          have g3 := h.1.2 0; have g4 := le_iff_rowLen_le.1 h'.1.1 1; have g5 := h'.1.2 1
          have g6 := h.1.2 1; have g7 := le_iff_rowLen_le.1 h.1.1 i
          have hc' := h'.2; simp only [rowLen_rectDiagram, card_rectDiagram] at *
          have : mu.rowLen 0 + mu.rowLen 1 = 3 := by
            simpa [Finset.sum_range_succ] using (cells_card_eq_sum_rowLen mu (L := 2)
              (colLen_zero_le_iff.2 fun k hk => by
                simpa [rowLen_rectDiagram,
                  show ¬ k < 2 by omega] using le_iff_rowLen_le.1 h.1.1 k)).symm.trans hc'
          rw [rowLen_twoRowDiagram (show 1 ≤ 2 by omega)]
          rcases i with _ | _ | _ <;> simp_all <;> omega
        · rfl
      · rfl) (fun h => by have := hs2 _ h; simp [hv2, hok.1, c₁] at this),
      if_pos hok.2, hv2, Finset.sum_singleton, if_pos hok.1]; simp [c₁]

private lemma mc5_mr_strip {n : ℕ} (hn : 3 ≤ n) (s : ℕ) (hs : s ≤ 1) :
    ∃ mu R0 R1 S0 S1, HasEmptyNCore n mu ∧
      IsNQuotient n mu (fun r : Fin n => if r.1 = s ∨ r.1 = 2 then rectDiagram 1 1 else ⊥) ∧
      IsHorizRibbonStrip n ⊥ mu [R0, R1] ∧ IsHorizRibbonStrip n mu (minRowShape n) [S0, S1] ∧
      IsRibbonHead R0 (0, s) ∧ IsRibbonTail R0 (n - 1 - s, 0) ∧
      IsRibbonHead R1 (0, 2) ∧ IsRibbonTail R1 (n - 2, 1) ∧
      IsRibbonHead S0 (n - 1, 1) ∧ IsRibbonTail S0 (2 * n - 3, 0) ∧
      IsRibbonHead S1 (1 + s, 2) ∧ IsRibbonTail S1 (n, 2 - s) := by
  classical
  rcases mc5_mid hn s hs with ⟨mu, hcM, mM, cq1, cq2⟩
  have hrl : ∀ i, (minRowShape n).rowLen i =
      if i < n + 1 then 3 else if i < 2 * n - 2 then 1 else 0 := fun i => by
    have hf : ∀ j, (j, i) ∈ minColShape n ↔
        j < (if i < n + 1 then 3 else if i < 2 * n - 2 then 1 else 0) := fun j => by
      rw [YoungDiagram.mem_iff_lt_rowLen, minColShape,
        rowLen_threeRowDiagram (show n + 1 ≤ 2 * n - 2 by omega) le_rfl]; split_ifs <;> omega
    rw [minRowShape, YoungDiagram.rowLen_transpose]
    set w := if i < n + 1 then 3 else if i < 2 * n - 2 then 1 else 0
    exact le_antisymm
      (by by_contra; have := (hf w).1 ((minColShape n).mem_iff_lt_colLen.2 (by omega)); omega)
      (by by_cases w = 0; · omega
          · have := (minColShape n).mem_iff_lt_colLen.1 ((hf (w - 1)).2 (by omega)); omega)
  have hcL : (minRowShape n).colLen 0 ≤ 2 * n := colLen_zero_le_iff.2 fun i _ => by
    rw [hrl, if_neg (by omega), if_neg (by omega)]
  have mL : ∀ x, x ∈ betaSetAt (minRowShape n) (2 * n) ↔ x < 2 ∨ (3 ≤ x ∧ x < n) ∨
      (n + 2 ≤ x ∧ x < 2 * n + 3) := fun x => by
    simp only [betaSetAt, betaFun, hrl, Finset.mem_image, Finset.mem_range, Nat.sub_sub]
    refine ⟨fun ⟨_, _, h⟩ => by split_ifs at h <;> omega, fun hx => ?_⟩
    rcases hx with h | h | h
    · exact ⟨2 * n - (1 + x), by omega, by
        rw [if_neg (by omega), if_neg (show ¬ 2 * n - (1 + x) < 2 * n - 2 by omega)]; omega⟩
    · exact ⟨2 * n - x, by omega, by
        rw [if_neg (show ¬ 2 * n - x < n + 1 by omega),
          if_pos (show 2 * n - x < 2 * n - 2 by omega)]; omega⟩
    · by_cases e : x = n + 2
      · exact ⟨n, by omega, by rw [if_pos (by omega)]; omega⟩
      · exact ⟨2 * n + 2 - x, by omega, by rw [if_pos (by omega)]; omega⟩
  have fc : ∀ (S T : Finset ℕ) k, (∀ x, x ∈ S ↔ x ∈ T) → T.card = k → S.card = k :=
    fun _ _ _ e h => Finset.ext e ▸ h
  have hn1 : 1 ≤ n := by omega
  let A : ℕ → Finset ℕ := fun a => insert (2 * n + 2) (insert (2 * n + s) (Finset.Ico a (2 * n)))
  have cA : ∀ a, a ≤ 2 * n → (A a).card = 2 * n + 2 - a := fun a _ => by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp), Nat.card_Ico]; omega
  rcases mc5_strip2 hn1 (2 * n + s) (2 * n + 2) (2 * n)
    (colLen_zero_le_iff.2 fun i _ => mc5_bot_rl i) hcM (by omega) (by omega)
    (by simp [mc5_beta_bot]; omega) (by simp [mc5_beta_bot]) (by simp [mc5_beta_bot]; omega)
    (by simp [mc5_beta_bot]; omega) (by ext x; simp [mM, mc5_beta_bot]; omega)
    (r1 := 0) (t1 := n - 1 - s) (r2 := 0) (t2 := n - 2)
    (fc _ ∅ 0 (fun _ => by simp [mc5_beta_bot]; omega) rfl)
    (fc _ (Finset.Ico (n + s + 1) (2 * n)) _ (fun _ => by simp [mc5_beta_bot]; omega)
      (by rw [Nat.card_Ico]; omega))
    (fc _ ∅ 0 (fun _ => by simp [mM]; omega) rfl)
    (fc _ (insert (2 * n + s) (Finset.Ico (n + 3) (2 * n))) _
      (fun _ => by simp [mc5_beta_bot]; omega)
      (by rw [Finset.card_insert_of_notMem (by simp), Nat.card_Ico]; omega))
    with ⟨R0, R1, s0, h0, t0, h1, t1⟩
  rcases mc5_strip2 hn1 (n + 2) (2 * n + (1 - s)) (2 * n) hcM hcL (by omega) (by omega)
    (by simp only [mM]; omega) (by simp only [mM]; omega)
    (by simp only [Finset.mem_insert, Finset.mem_erase, mM]; omega)
    (by simp only [Finset.mem_insert, Finset.mem_erase, mM]; omega)
    (by ext x; simp only [mL, mM, Finset.mem_insert, Finset.mem_erase]; omega)
    (r1 := n - 1) (t1 := 2 * n - 3) (r2 := 1 + s) (t2 := n)
    (fc _ (A (n + 3)) _ (fun _ => by
      simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, mM, Finset.mem_Ico]
      omega) (by rw [cA _ (by omega)]; omega))
    (fc _ ((((betaSetAt mu (2 * n)).erase 0).erase 1).erase 2) _
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_erase, mM]; omega)
      (by rw [Finset.card_erase_of_mem (by simp [mM]; omega), Finset.card_erase_of_mem
            (by simp [mM]; omega), Finset.card_erase_of_mem (by simp [mM]; omega),
            card_betaSetAt]; omega))
    (fc _ (Finset.Ico (2 * n + 2 - s) (2 * n + 3)) _ (fun _ => by
      simp only [Finset.mem_filter, mL, Finset.mem_Ico]; omega) (by rw [Nat.card_Ico]; omega))
    (fc _ (A (n + 2)) _ (fun _ => by
      simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, mM, Finset.mem_Ico]
      omega) (by rw [cA _ (by omega)]; omega))
    with ⟨S0, S1, s1, u0, v0, u1, v1⟩
  exact ⟨mu, R0, R1, S0, S1, cq1, cq2, s0, s1,
    by convert h0 using 2; omega, by convert t0 using 2; omega, by convert h1 using 2; omega,
    by convert t1 using 2; omega, by convert u0 using 2; omega, by convert v0 using 2; omega,
    by convert u1 using 2; omega, by convert v1 using 2; omega⟩

/-- Weight-`4n` minimal counterexample for row and diagonal readings (`n ≥ 3`): `minRowShape n`
(quotient `((1), (1), (1, 1), ⊥, ..., ⊥)`) at `γ = rectDiagram 2 2` has `c_γ = 1`, `|SSRT_n| = 2`,
and Yamanouchi counts `(colTail, colHead, rowHead, rowTail, diag) = (1, 1, 2, 2, 2)`. -/
theorem minimal_row_counterexample_all_ge_three {n : ℕ} (hn : 3 ≤ n) :
    let lam := minRowShape n
    let gam := rectDiagram 2 2
    let quot : Fin n → YoungDiagram := fun r =>
      if r.1 = 0 ∨ r.1 = 1 then rectDiagram 1 1
      else if r.1 = 2 then rectDiagram 2 1
      else ⊥
    HasEmptyNCore n lam ∧
    IsNQuotient n lam quot ∧
    lam.cells.card = 4 * n ∧
    (∃ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c ∧ c gam = 1) ∧
    Nat.card (RibbonTableau n lam gam) = 2 ∧
    yamanouchiCard .colTail n lam gam = 1 ∧
    yamanouchiCard .colHead n lam gam = 1 ∧
    yamanouchiCard .rowHead n lam gam = 2 ∧
    yamanouchiCard .rowTail n lam gam = 2 ∧
    yamanouchiCard .diag n lam gam = 2 := by
  classical
  intro lam gam quot
  have hn1 : 1 ≤ n := by omega
  have hmc := minimal_col_counterexample_all_ge_three hn
  have htr := (empty_core_quotient_bijection hn1).2 (minColShape n) _ hmc.1 hmc.2.1
  have hq : IsNQuotient n lam quot := by
    refine (show _ = quot from funext fun r => ?_) ▸ htr.2
    have := r.2; dsimp only [quot]
    by_cases h0 : r.1 = 0
    · simp [h0, show n - 1 - 0 = n - 1 by omega, show n - 1 ≠ n - 3 by omega,
        transpose_rectDiagram]
    · by_cases h1 : r.1 = 1
      · simp [h1, show n - 1 - 1 = n - 2 by omega, show n - 2 ≠ n - 3 by omega,
          transpose_rectDiagram]
      · by_cases h2 : r.1 = 2
        · simp [h2, show n - 1 - 2 = n - 3 by omega, transpose_rectDiagram]
        · rw [if_neg (by omega), if_neg h2, if_neg (by omega), if_neg (by omega)]
          exact ext_rowLen fun i => by
            rw [YoungDiagram.rowLen_transpose, mc5_bot_rl]
            exact Nat.eq_zero_of_not_pos fun g => by
              have := YoungDiagram.mem_iff_lt_rowLen.1 ((⊥ : YoungDiagram).mem_iff_lt_colLen.2 g)
              rw [mc5_bot_rl] at this; omega
  rcases mc5_mr_strip hn 0 (by omega) with
    ⟨muA, RA0, RA1, SA0, SA1, cqA1, cqA2, sA0, sA1, ah0, at0, ah1, at1, ash0, ast0, ash1, ast1⟩
  rcases mc5_mr_strip hn 1 le_rfl with
    ⟨muB, RB0, RB1, SB0, SB1, cqB1, cqB2, sB0, sB1, bh0, bt0, bh1, bt1, bsh0, bst0, bsh1, bst1⟩
  rcases mc5_mk2_tab (c := 2) sA0 sA1 rfl rfl with ⟨TA, hTA⟩
  rcases mc5_mk2_tab (c := 2) sB0 sB1 rfl rfl with ⟨TB, hTB⟩
  have hne : TA ≠ TB := fun h => by
    have e : [RA0, RA1] = [RB0, RB1] := by simpa [hTA, hTB] using congrFun (congrArg (·.1) h) 0
    have : RA0 = RB0 := (List.cons.inj e).1
    cases mc5_huniq (this ▸ ah0) bh0
  have hall : ∀ T : RibbonTableau n lam gam, T = TA ∨ T = TB := fun T => by
    rcases mc5_tab2_step (c := 2) hn1 (by omega) htr.1 hq T with
      ⟨m1, q1, hc1, hq1, l0, l1, le, st1, h1r, df⟩
    let r0 : Fin n := ⟨0, by omega⟩; let r1 : Fin n := ⟨1, by omega⟩
    let r2 : Fin n := ⟨2, by omega⟩
    have hhi : ∀ r : Fin n, 3 ≤ r.1 → (q1 r).rowLen 0 = 0 := fun r _ => by
      simpa [quot, show r.1 ≠ 0 by omega, show r.1 ≠ 1 by omega, show r.1 ≠ 2 by omega,
        mc5_bot_rl] using le_iff_rowLen_le.1 (st1 r).1 0
    have hq2 : (q1 r2).rowLen 0 = 1 := by
      have := le_iff_rowLen_le.1 (st1 r2).1 0; have := (st1 r2).2 0
      simp [quot, r2, rowLen_rectDiagram] at *; omega
    have := le_iff_rowLen_le.1 (st1 r0).1 0; have := le_iff_rowLen_le.1 (st1 r1).1 0
    simp only [quot, r0, r1, true_or, or_true, ↓reduceIte, rowLen_rectDiagram, zero_lt_one] at *
    rw [← Finset.sum_subset (Finset.subset_univ {r0, r1, r2}) fun r _ h => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, r0, r1, r2, not_or] at h
      exact hhi r (by omega), Finset.sum_insert (by simp [r0, r1, r2, Fin.ext_iff]),
      Finset.sum_insert (by simp [r1, r2, Fin.ext_iff]), Finset.sum_singleton] at df
    have mkq : ∀ s ≤ 1, (q1 r0).rowLen 0 = 1 - s → (q1 r1).rowLen 0 = s →
        q1 = fun r : Fin n => if r.1 = s ∨ r.1 = 2 then rectDiagram 1 1 else ⊥ :=
      fun s _ e0 e1 => funext fun r => ext_rowLen fun i => by
        rcases i with _ | _
        · by_cases c : r.1 < 3
          · have hs1 : s = 0 ∨ s = 1 := by omega
            rcases (show r = r0 ∨ r = r1 ∨ r = r2 by simp [Fin.ext_iff, r0, r1, r2]; omega) with
              rfl | rfl | rfl <;> rcases hs1 with rfl | rfl <;>
              simp [r0, r1, r2, e0, e1, hq2, rowLen_rectDiagram, mc5_bot_rl]
          · rw [hhi r (by omega), if_neg (by omega), mc5_bot_rl]
        · rw [h1r r _ (Nat.succ_pos _)]; split_ifs <;> simp [rowLen_rectDiagram, mc5_bot_rl]
    rcases (show (q1 r0).rowLen 0 = 1 ∧ (q1 r1).rowLen 0 = 0 ∨
      (q1 r0).rowLen 0 = 0 ∧ (q1 r1).rowLen 0 = 1 by omega) with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact Or.inl (mc5_tab2_eq hn1 hTA l0 l1 le sA0 sA1
        (((empty_core_quotient_bijection hn1).1 _).unique
          ⟨hc1, mkq 0 (by omega) e0 e1 ▸ hq1⟩ ⟨cqA1, cqA2⟩))
    · exact Or.inr (mc5_tab2_eq hn1 hTB l0 l1 le sB0 sB1
        (((empty_core_quotient_bijection hn1).1 _).unique
          ⟨hc1, mkq 1 le_rfl e0 e1 ▸ hq1⟩ ⟨cqB1, cqB2⟩))
  have hchk : ∀ m {T : RibbonTableau n lam gam} {r0 r1 s0 s1}
      (hT : T.1 = fun s => if s = 0 then [r0, r1] else if s = 1 then [s0, s1] else [])
      (a b c d : ℕ × Finset (ℕ × ℕ)), ReadingPrecedes m a.2 b.2 → ReadingPrecedes m b.2 c.2 →
      ReadingPrecedes m c.2 d.2 → [a, b, c, d].Perm [(0, r0), (0, r1), (1, s0), (1, s1)] →
      (IsModeYamanouchi m T ↔ IsYamanouchiWord [a.1, b.1, c.1, d.1]) :=
    fun m {T r0 r1 s0 s1} hT a b c d ab bc cd hpm =>
      @mc5_yam_iff m n 2 hn1 lam T [r0, r1] [s0, s1] hT [a, b, c, d]
        (.cons_cons ab (.cons_cons bc (.cons_cons cd (.singleton _)))) hpm
  have eq2 : RibbonTableau n lam gam ≃ Fin 2 := ⟨fun T => if T = TA then 0 else 1,
    fun i => if i = 0 then TA else TB,
    fun T => by rcases hall T with rfl | rfl <;> simp [hne.symm],
    fun i => by fin_cases i <;> simp [hne.symm]⟩
  have hcm : ∀ m, yamanouchiCard m n lam gam =
      (if IsModeYamanouchi m TA then 1 else 0) + (if IsModeYamanouchi m TB then 1 else 0) :=
    fun m => by
      let _ := Fintype.ofEquiv _ eq2.symm
      rw [yamanouchiCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have : Finset.univ.filter (IsModeYamanouchi m) =
          (if IsModeYamanouchi m TA then {TA} else ∅) ∪
          (if IsModeYamanouchi m TB then {TB} else ∅) := by
        ext T; rcases hall T with rfl | rfl <;> split_ifs <;> simp_all [hne.symm]
      rw [this]; split_ifs <;> simp [Finset.card_pair hne]
  have y4 : IsYamanouchiWord [1, 1, 0, 0] ∧ IsYamanouchiWord [1, 0, 1, 0] := by
    refine ⟨mc5_yam 4 rfl ?_, mc5_yam 4 rfl ?_⟩ <;> intro j _ <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> simp
  have n1 : ¬ IsYamanouchiWord [1, 0, 0, 1] := fun h => by simpa using h [1] ⟨[1, 0, 0], rfl⟩ 0
  have n2 : ¬ IsYamanouchiWord [0, 1, 1, 0] := fun h => by simpa using h [1, 1, 0] ⟨[0], rfl⟩ 0
  have p1 : ∀ a b c d : Finset (ℕ × ℕ), [(1, c), (0, a), (0, b), (1, d)].Perm
      [(0, a), (0, b), (1, c), (1, d)] := fun a b c d =>
    (List.perm_middle (l₁ := [(0, a), (0, b)]) (a := (1, c)) (l₂ := [(1, d)])).symm
  have p2 : ∀ a b c d, [(1, c), (0, a), (1, d), (0, b)].Perm [(0, a), (0, b), (1, c), (1, d)] :=
    fun _ _ _ _ => (List.Perm.cons _ (.cons _ (.swap _ _ _))).trans (p1 _ _ _ _)
  refine ⟨htr.1, hq, by
      exact (Finset.card_map _).trans hmc.2.2.1,
    mc5_mr_schur hn, (Nat.card_congr eq2).trans (Nat.card_fin 2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcm, hchk .colTail hTA (1, SA0) (0, RA0) (0, RA1) (1, SA1) ⟨_, _, ast0, at0, by omega⟩
      ⟨_, _, at0, at1, by omega⟩ ⟨_, _, at1, ast1, by omega⟩ (p1 _ _ _ _),
      hchk .colTail hTB (1, SB0) (0, RB0) (1, SB1) (0, RB1) ⟨_, _, bst0, bt0, by omega⟩
      ⟨_, _, bt0, bst1, by omega⟩ ⟨_, _, bst1, bt1, by omega⟩ (p2 _ _ _ _)]; simp [y4.2, n1]
  · rw [hcm, hchk .colHead hTA (0, RA0) (1, SA0) (1, SA1) (0, RA1) ⟨_, _, ah0, ash0, by omega⟩
      ⟨_, _, ash0, ash1, by omega⟩ ⟨_, _, ash1, ah1, by omega⟩
      (List.Perm.cons _ (List.perm_append_singleton (0, RA1) [(1, SA0), (1, SA1)])),
      hchk .colHead hTB (1, SB0) (0, RB0) (1, SB1) (0, RB1) ⟨_, _, bsh0, bh0, by omega⟩
      ⟨_, _, bh0, bsh1, by omega⟩ ⟨_, _, bsh1, bh1, by omega⟩ (p2 _ _ _ _)]; simp [y4.2, n2]
  · rw [hcm, hchk .rowHead hTA (1, SA0) (1, SA1) (0, RA0) (0, RA1) ⟨_, _, ash0, ash1, by omega⟩
      ⟨_, _, ash1, ah0, by omega⟩ ⟨_, _, ah0, ah1, by omega⟩
      (List.perm_append_comm (l₁ := [_, _])),
      hchk .rowHead hTB (1, SB0) (1, SB1) (0, RB0) (0, RB1) ⟨_, _, bsh0, bsh1, by omega⟩
      ⟨_, _, bsh1, bh0, by omega⟩ ⟨_, _, bh0, bh1, by omega⟩
      (List.perm_append_comm (l₁ := [_, _]))]; simp [y4.1]
  · rw [hcm, hchk .rowTail hTA (1, SA0) (1, SA1) (0, RA0) (0, RA1) ⟨_, _, ast0, ast1, by omega⟩
      ⟨_, _, ast1, at0, by omega⟩ ⟨_, _, at0, at1, by omega⟩
      (List.perm_append_comm (l₁ := [_, _])),
      hchk .rowTail hTB (1, SB0) (1, SB1) (0, RB0) (0, RB1) ⟨_, _, bst0, bst1, by omega⟩
      ⟨_, _, bst1, bt0, by omega⟩ ⟨_, _, bt0, bt1, by omega⟩
      (List.perm_append_comm (l₁ := [_, _]))]; simp [y4.1]
  · rw [hcm, hchk .diag hTA (1, SA0) (0, RA0) (1, SA1) (0, RA1) ⟨_, _, ash0, ah0, by dsimp; omega⟩
      ⟨_, _, ah0, ash1, by dsimp; omega⟩ ⟨_, _, ash1, ah1, by dsimp; omega⟩ (p2 _ _ _ _),
      hchk .diag hTB (1, SB0) (1, SB1) (0, RB0) (0, RB1) ⟨_, _, bsh0, bsh1, by dsimp; omega⟩
      ⟨_, _, bsh1, bh0, by dsimp; omega⟩ ⟨_, _, bh0, bh1, by dsimp; omega⟩
      (List.perm_append_comm (l₁ := [_, _]))]
    simp [y4.1, y4.2]

/-- For every `n ≥ 1` and `mode ∈ {.rowHead, .rowTail, .diag}`, `UniversalYamanouchiRule mode n`
holds if and only if `n = 1`. -/
theorem row_and_diag_universal_iff_eq_one {n : ℕ} (hn : 1 ≤ n) {mode : ReadingMode}
    (hmode : mode = .rowHead ∨ mode = .rowTail ∨ mode = .diag) :
    UniversalYamanouchiRule mode n ↔ n = 1 := by
  refine ⟨fun hu => ?_, fun h => h ▸ yamanouchi_length_one_eq mode⟩
  by_cases h2 : n = 2
  · subst h2
    rcases domino_row_and_diag_counterexample with ⟨hc, hq, _, ⟨c, he, _⟩, _, _, _, _, _, _⟩
    have := hu _ _ hc hq c he (rectDiagram 2 3); rcases hmode with rfl | rfl | rfl <;> omega
  · by_cases h1 : n = 1
    · exact h1
    · rcases minimal_row_counterexample_all_ge_three (n := n) (by omega) with
        ⟨hc, hq, _, ⟨c, he, _⟩, _, _, _, _, _, _⟩
      have := hu _ _ hc hq c he (rectDiagram 2 2); rcases hmode with rfl | rfl | rfl <;> omega

/-- Sharp failure threshold `4n` across all `n ≥ 3` and all five reading modes: the Yamanouchi
rule holds for every empty-`n`-core shape of weight `< 4n` and fails at weight `4n`. -/
theorem sharp_minimal_failure_weight_all_modes (mode : ReadingMode) {n : ℕ} (hn : 3 ≤ n) :
    (∀ (lam : YoungDiagram) (quot : Fin n → YoungDiagram),
      lam.cells.card < 4 * n → HasEmptyNCore n lam → IsNQuotient n lam quot →
      ∀ (c : YoungDiagram → ℕ), IsSchurProductExpansion quot c →
      ∀ gamma : YoungDiagram, yamanouchiCard mode n lam gamma = c gamma) ∧
    (∃ (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
        (c : YoungDiagram → ℕ) (gamma : YoungDiagram),
      lam.cells.card = 4 * n ∧ HasEmptyNCore n lam ∧ IsNQuotient n lam quot ∧
      IsSchurProductExpansion quot c ∧ yamanouchiCard mode n lam gamma ≠ c gamma) ∧
    ¬ UniversalYamanouchiRule mode n := by
  have hex : ∃ l q c g, l.cells.card = 4 * n ∧ HasEmptyNCore n l ∧ IsNQuotient n l q ∧
      IsSchurProductExpansion q c ∧ yamanouchiCard mode n l g ≠ c g := by
    rcases minimal_col_counterexample_all_ge_three hn with
      ⟨c1, q1, w1, ⟨f1, e1, v1⟩, _, a1, a2, _, _, a3⟩
    rcases minimal_row_counterexample_all_ge_three hn with
      ⟨c2, q2, w2, ⟨f2, e2, v2⟩, _, _, _, b1, b2, b3⟩
    cases mode
    exacts [⟨_, _, f1, _, w1, c1, q1, e1, by rw [a1, v1]; omega⟩,
      ⟨_, _, f1, _, w1, c1, q1, e1, by rw [a2, v1]; omega⟩,
      ⟨_, _, f2, _, w2, c2, q2, e2, by rw [b1, v2]; omega⟩,
      ⟨_, _, f2, _, w2, c2, q2, e2, by rw [b2, v2]; omega⟩,
      ⟨_, _, f2, _, w2, c2, q2, e2, by rw [b3, v2]; omega⟩]
  refine ⟨fun lam quot hw hc hq c he g => yamanouchi_le_three_ribbons_eq mode (by omega) lam quot
    hc hq ?_ c he g, hex,
    fun hu => by rcases hex with ⟨l, q, c, g, _, hc, hq, he, h⟩; exact h (hu l q hc hq c he g)⟩
  have h := (nakayama_abacus_core_quotient (by omega) lam).2.2 quot hc hq
  have : ∑ r, (quot r).cells.card ≤ 3 := by
    by_contra g
    have h4 := Nat.mul_le_mul_left n (show 4 ≤ ∑ r, (quot r).cells.card by omega)
    rw [mul_comm] at h4; omega
  simpa [mul_comm] using h ▸ Nat.mul_le_mul_left n this

/-- Simultaneous five-mode failure on `rectDiagram 3 (m * n)` for all `n ≥ 3` and `m ≥ 2` at
`γ = (2m - 1, m + 1)`: `c_γ = m - 1`, while `(colTail, colHead, diag, rowHead, rowTail) =
(0, 0, 0, m, ⌊m(m + 7)/6⌋ - 1)`, so every `mode : ReadingMode` fails on `(λ, γ)`. -/
theorem rectangle_simultaneous_failure_and_overcount {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    let lam := rectDiagram 3 (m * n)
    let gam := twoRowDiagram (2 * m - 1) (m + 1)
    let quot : Fin n → YoungDiagram := fun r =>
      if n - 3 ≤ r.1 then rectDiagram 1 m else ⊥
    HasEmptyNCore n lam ∧
    IsNQuotient n lam quot ∧
    lam.cells.card = 3 * m * n ∧
    (∃ c : YoungDiagram → ℕ, IsSchurProductExpansion quot c ∧ c gam = m - 1) ∧
    Nat.card (RibbonTableau n lam gam) = (m + 3) * (m + 2) / 2 - 3 ∧
    yamanouchiCard .colTail n lam gam = 0 ∧
    yamanouchiCard .colHead n lam gam = 0 ∧
    yamanouchiCard .diag n lam gam = 0 ∧
    yamanouchiCard .rowHead n lam gam = m ∧
    yamanouchiCard .rowTail n lam gam = m * (m + 7) / 6 - 1 ∧
    (∀ mode : ReadingMode, yamanouchiCard mode n lam gam ≠ m - 1) := by
  have h := threeRunner_exact_yamanouchi (n := n) (m := m) (ex := 0) hn (Nat.zero_le 1) hm
  dsimp only at h
  have hq : (fun r : Fin n => rectDiagram 1
      (if r.1 = n - 3 then m else if r.1 = n - 2 ∨ r.1 = n - 1 then m else 0)) =
      fun r => if n - 3 ≤ r.1 then rectDiagram 1 m else ⊥ := funext fun r => by
    have := r.2; split_ifs <;> first | rfl | exact rectDiagram_zero_right 1 | omega
  simp only [add_zero, ↓reduceIte, hq, show m + m - 1 = 2 * m - 1 by omega, Nat.sub_zero] at h
  have hd : m + 1 ≤ m * (m + 7) / 6 := (Nat.le_div_iff_mul_le (by omega)).2 (by
    have := Nat.mul_le_mul_left (m - 2) (show 6 ≤ m + 7 by omega)
    have := Nat.mul_le_mul_left 2 (show 9 ≤ m + 7 by omega)
    rw [show m * (m + 7) = (m - 2) * (m + 7) + 2 * (m + 7) by
      rw [← Nat.add_mul, Nat.sub_add_cancel hm]]; omega)
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun mode => by cases mode <;> simp only [h6, h7, h8, h9, h10] <;> omega⟩

/-- Complete negative resolution of MathOverflow Question 414606 across all five canonical reading
orders (`colTail`, `colHead`, `rowHead`, `rowTail`, and `diag`). -/
theorem mathoverflow_414606_disproof :
    (∀ mode : ReadingMode, ¬ ∀ n : ℕ, 1 ≤ n → UniversalYamanouchiRule mode n) ∧
    (∀ mode : ReadingMode, ∀ n : ℕ, 3 ≤ n → ¬ UniversalYamanouchiRule mode n) ∧
    ¬ UniversalYamanouchiRule .rowHead 2 ∧
    ¬ UniversalYamanouchiRule .rowTail 2 ∧
    ¬ UniversalYamanouchiRule .diag 2 :=
  ⟨fun m h => (sharp_minimal_failure_weight_all_modes m le_rfl).2.2 (h 3 (by omega)),
   fun m _ hn => (sharp_minimal_failure_weight_all_modes m hn).2.2,
   fun h => absurd ((row_and_diag_universal_iff_eq_one (by omega) (Or.inl rfl)).1 h) (by omega),
   fun h => absurd ((row_and_diag_universal_iff_eq_one (by omega) (Or.inr (Or.inl rfl))).1 h)
     (by omega),
   fun h => absurd ((row_and_diag_universal_iff_eq_one (by omega) (Or.inr (Or.inr rfl))).1 h)
     (by omega)⟩
end Mathoverflow414606

end
