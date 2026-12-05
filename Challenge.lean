module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.SetTheory.Cardinal.Finite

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

open Finset MvPolynomial in
/-- Uniqueness of Schur-basis expansion coefficients for a product of Schur polynomials. -/
theorem schur_expansion_unique {n : ℕ} {quot : Fin n → YoungDiagram} {c₁ c₂ : YoungDiagram → ℕ}
    (h₁ : IsSchurProductExpansion quot c₁) (h₂ : IsSchurProductExpansion quot c₂) : c₁ = c₂ := by
  sorry

open Finset in
/-- Nakayama abacus runner-balance criterion, unique `n`-quotient, and size formula. -/
theorem nakayama_abacus_core_quotient {n : ℕ} (hn : 1 ≤ n) (lam : YoungDiagram) :
    (HasEmptyNCore n lam ↔ ∀ r : ℕ, r < n → (runnerQuotSet n lam r).card = abacusLen n lam / n) ∧
    (∃! quot : Fin n → YoungDiagram, IsNQuotient n lam quot) ∧ (∀ quot : Fin n → YoungDiagram,
      HasEmptyNCore n lam → IsNQuotient n lam quot →
      lam.cells.card = n * ∑ r : Fin n, (quot r).cells.card) := by
  sorry

open Finset in
/-- Empty-`n`-core bijection with `n`-quotients and conjugate quotient reversal under transpose. -/
theorem empty_core_quotient_bijection {n : ℕ} (hn : 1 ≤ n) : (∀ quot : Fin n → YoungDiagram,
      ∃! lam : YoungDiagram, HasEmptyNCore n lam ∧ IsNQuotient n lam quot) ∧
    (∀ (lam : YoungDiagram) (quot : Fin n → YoungDiagram),
      HasEmptyNCore n lam → IsNQuotient n lam quot → HasEmptyNCore n lam.transpose ∧
      IsNQuotient n lam.transpose (fun r : Fin n => (quot ⟨n - 1 - r.1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn Nat.one_pos)⟩).transpose)) := by
  sorry

/-- Uniqueness and top-boundary property of horizontal `n`-ribbon strip tilings of `lam / mu`. -/
theorem horiz_ribbon_strip_unique_and_top_boundary {n : ℕ} (hn : 1 ≤ n) (mu lam : YoungDiagram) :
    (∀ tiles₁ tiles₂ : List (Finset (ℕ × ℕ)),
      IsHorizRibbonStrip n mu lam tiles₁ → IsHorizRibbonStrip n mu lam tiles₂ → tiles₁ = tiles₂) ∧
    (∀ tiles : List (Finset (ℕ × ℕ)), IsHorizRibbonStrip n mu lam tiles →
      ∀ R ∈ tiles, ∀ h : ℕ × ℕ, IsRibbonHead R h → h.1 = 0 ∨ (h.1 - 1, h.2) ∈ mu) := by
  sorry

open Finset in
/-- Stanton--White equivalence between horizontal `n`-ribbon strips and quotient horiz strips. -/
theorem stanton_white_horiz_strip_iff {n : ℕ} (hn : 1 ≤ n)
    (mu lam : YoungDiagram) (quotMu quotLam : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hqMu : IsNQuotient n mu quotMu)
    (hqLam : IsNQuotient n lam quotLam) (g : ℕ) : (∃ tiles : List (Finset (ℕ × ℕ)),
      IsHorizRibbonStrip n mu lam tiles ∧ tiles.length = g) ↔ HasEmptyNCore n mu ∧
      (∀ r : Fin n, IsOrdinaryHorizStrip (quotMu r) (quotLam r)) ∧
      ∑ r : Fin n, ((quotLam r).cells.card - (quotMu r).cells.card) = g := by
  sorry

open Finset MvPolynomial in
/-- Stanton--White factorization `ribbonGenPoly N n lam = ∏ r, schurPoly N (quot r)`. -/
theorem stanton_white_schur_product {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot) :
    ribbonGenPoly N n lam = ∏ r : Fin n, schurPoly N (quot r) := by
  sorry

/-- For ribbon length `n = 1` (classical semistandard Young tableaux), the `mode`-Yamanouchi
Littlewood--Richardson rule holds for all shapes, contents, and reading modes. -/
theorem yamanouchi_length_one_eq (mode : ReadingMode) :
    UniversalYamanouchiRule mode 1 := by
  sorry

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
  sorry

/-- For every reading mode, `n ≥ 1`, `k ≥ 2`, and empty-`n`-core `lam` with `n`-quotient `quot`,
the sub-maximal hook Yamanouchi count `yamanouchiCard mode n lam (twoRowDiagram (k - 1) 1)` equals
the iterated Littlewood--Richardson coefficient `c (twoRowDiagram (k - 1) 1)`. -/
theorem yamanouchi_submax_hook_eq (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : 2 ≤ k) (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot)
    (c : YoungDiagram → ℕ) (hc : IsSchurProductExpansion quot c) :
    yamanouchiCard mode n lam (twoRowDiagram (k - 1) 1) = c (twoRowDiagram (k - 1) 1) := by
  sorry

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
  sorry

/-- For every reading mode, `n ≥ 1`, empty-`n`-core `lam` with `|lam| ≤ 3 * n` and `n`-quotient
`quot`, Schur expansion `c`, and partition `gamma`, `yamanouchiCard mode n lam gamma = c gamma`. -/
theorem yamanouchi_le_three_ribbons_eq (mode : ReadingMode) {n : ℕ} (hn : 1 ≤ n)
    (lam : YoungDiagram) (quot : Fin n → YoungDiagram)
    (hcore : HasEmptyNCore n lam) (hq : IsNQuotient n lam quot) (hcard : lam.cells.card ≤ 3 * n)
    (c : YoungDiagram → ℕ) (hc : IsSchurProductExpansion quot c) (gamma : YoungDiagram) :
    yamanouchiCard mode n lam gamma = c gamma := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- For every `n ≥ 1` and `mode ∈ {.rowHead, .rowTail, .diag}`, `UniversalYamanouchiRule mode n`
holds if and only if `n = 1`. -/
theorem row_and_diag_universal_iff_eq_one {n : ℕ} (hn : 1 ≤ n) {mode : ReadingMode}
    (hmode : mode = .rowHead ∨ mode = .rowTail ∨ mode = .diag) :
    UniversalYamanouchiRule mode n ↔ n = 1 := by
  sorry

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
  sorry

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
  sorry

/-- Complete negative resolution of MathOverflow Question 414606 across all five canonical reading
orders (`colTail`, `colHead`, `rowHead`, `rowTail`, and `diag`). -/
theorem mathoverflow_414606_disproof :
    (∀ mode : ReadingMode, ¬ ∀ n : ℕ, 1 ≤ n → UniversalYamanouchiRule mode n) ∧
    (∀ mode : ReadingMode, ∀ n : ℕ, 3 ≤ n → ¬ UniversalYamanouchiRule mode n) ∧
    ¬ UniversalYamanouchiRule .rowHead 2 ∧
    ¬ UniversalYamanouchiRule .rowTail 2 ∧
    ¬ UniversalYamanouchiRule .diag 2 := by
  sorry

end Mathoverflow414606

end
