# Erdős Problem 644 — Exact Transversal Bound $f(k, 5) = \lceil \frac{5}{4} k \rceil$

Lean 4 formalization of the Erdős–Fon-Der-Flaass–Kostochka–Tuza (1992) theorem for $r = 5$ from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/644.lean`):

- **`Erdos644.erdos_644.variants.r_eq_five`**:
  $$f(k, 5) = \left\lceil \frac{5}{4} k \right\rceil \quad \text{for all } k \ge 3.$$

The proof is completely self-contained over Mathlib (`leanprover/lean4:v4.36.0`), with **0 `sorry`**, **0 warnings**, and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Target Theorem Statement

For a $k$-uniform hypergraph $\mathcal{F}$ on a vertex type $V$, let $\mathcal{F}.\mathrm{HasFiniteTransversal}\; b$ assert that there exists a finite vertex set $S$ with $|S| \le b$ intersecting every edge of $\mathcal{F}$. The extremal parameter `Hypergraph.subfamilyTransversalBound k q a` is the least $b \in \mathbb{N}\cup\{\infty\}$ such that every $k$-uniform hypergraph whose subfamilies of at most $q$ edges admit an $a$-transversal admits a global $b$-transversal:

```lean
namespace Set
def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e
end Set

namespace Hypergraph
noncomputable def subfamilyTransversalBound (k q a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (V : Type) (F : Set (Finset V)),
    (∀ e ∈ F, e.card = k) →
    (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ q →
      (E : Set (Finset V)).HasFiniteTransversal a) → F.HasFiniteTransversal b), (b : ℕ∞)
end Hypergraph

namespace Erdos644
theorem erdos_644.variants.r_eq_five (k : ℕ) (hk : 3 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 5 2 = (((5 * k + 3) / 4 : ℕ) : ℕ∞)
end Erdos644
```

## 2. Mathematical Background & Proof Strategy

In 1992, Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] studied the extremal transversal function $f(k, r)$ for $k$-uniform hypergraphs with property $(r, 2)$ (every $r$ edges admit a $2$-element transversal), determining exact values for $r \in \{3, 4, 5, 6\}$: $f(k, 3) = 2k$, $f(k, 4) = \lceil 3k/2 \rceil$, $f(k, 5) = \lceil 5k/4 \rceil$, and $f(k, 6) = k$.

Our formalization establishes $f(k, 5) = \lceil 5k/4 \rceil$ for all $k \ge 3$ via two elementary combinatorial bounds:

1. **Upper bound $f(k, 5) \le \lceil 5k/4 \rceil$ (`subfamilyTransversalBound_five_le`)**:
   Suppose for contradiction that a $k$-uniform hypergraph $\mathcal{F}$ with property $(5, 2)$ admits no transversal of size $m = \lceil 5k/4 \rceil$. Then $\mathcal{F}$ contains two disjoint edges $A, B \in \mathcal{F}$. By property $(5, 2)$ applied to $\{A, B, E_1, E_2, E_3\}$, every triple of edges $E_1, E_2, E_3 \in \mathcal{F}$ is hit by some pair $\{a, b\} \in A \times B$. Let $E_0 \in \mathcal{F}$ be disjoint from $B$ minimizing $s_A = |E_0 \cap A|$ (so $1 \le s_A \le k$).
   - Picking any $T_A \subseteq A$ of size $k - s_A + 1$, $T_A \cup B$ hits every edge of $\mathcal{F}$ (edges intersecting $B$ hit $B$, and edges disjoint from $B$ have $\ge s_A$ vertices in $A$, forcing intersection with $T_A$). Hence $m < (k - s_A + 1) + k$, i.e., $m + s_A \le 2k$.
   - The family $\{E \cap A \mid E \in \mathcal{F},\; E \cap B = \emptyset\}$ is intersecting (apply the triple property to $E_0, E, B$), so $(E_0 \cap A) \cup B$ is a transversal of size $s_A + k > m$, giving $m - s_A \le k$.
   - Pick $Y \subseteq B$ of size $m - s_A$. Since $|(E_0 \cap A) \cup Y| \le m$, some edge $E_1 \in \mathcal{F}$ avoids $(E_0 \cap A) \cup Y$, so $|E_1 \cap B| \le k - (m - s_A)$. Applying the triple property to $E_0, E_1, E$ shows $(E_0 \cap A) \cup (E_1 \cap B)$ is a transversal of $\mathcal{F}$, yielding $m < s_A + k - (m - s_A)$, i.e., $2m + 1 \le k + 2s_A$.
   - Combining $2m + 1 - k \le 2s_A \le 4k - 2m$ gives $4m + 1 \le 5k$, contradicting $4m \ge 5k$.

2. **Lower bound $\lceil 5k/4 \rceil \le f(k, 5)$ (`le_subfamilyTransversalBound_five`)**:
   Take the complete $k$-uniform hypergraph $\mathcal{F} = \binom{\mathrm{Fin}\, n}{k}$ on $n = k - 1 + \lceil 5k/4 \rceil$ vertices.
   - Any $S \subseteq \mathrm{Fin}\, n$ with $|S| < \lceil 5k/4 \rceil$ leaves at least $k$ uncovered vertices, which contain an edge of $\mathcal{F}$, so $\mathcal{F}$ has no transversal of size $< \lceil 5k/4 \rceil$.
   - For property $(5, 2)$, pad any subfamily $E_0 \subseteq \mathcal{F}$ of size $\le 5$ to $E \subseteq \mathcal{F}$ of size exactly $5$ (using $5 \le \binom{k+2}{2} \le \binom{n}{k}$). If $E$ has no $2$-transversal, double-counting $\sum_v d(v) = 5k > 2n$ yields a vertex $v$ of degree $d(v) = 3$ (degree $\ge 4$ would give a $2$-transversal with a vertex of the remaining edge). The two edges $e_4, e_5$ avoiding $v$ must be disjoint, and setting $A_i = e_4 \setminus e_i$, $B_i = e_5 \setminus e_i$ for the three edges $e_1, e_2, e_3$ containing $v$ produces a cover $e_4 \times e_5 = \bigcup_{i=1}^3 (A_i \times B_i)$ with $|A_i| + |B_i| \le n - k = \lceil 5k/4 \rceil - 1$. Yet `three_rect_cover_bound` proves that any $3$-rectangle cover of a $k \times k$ grid satisfies $5k \le 4 \max_i (|A_i| + |B_i|)$, contradiction.

## 3. Upstream Alignment & Statement Fidelity

| Upstream Theorem | Upstream File & Commit | Alignment Status | Notes |
| --- | --- | --- | --- |
| `Erdos644.erdos_644.variants.r_eq_five` | `FormalConjectures/ErdosProblems/644.lean` (`384a0d0e79b08027ae992a3feda8fa75c794806a`) | **EXACT** | Exact type, namespace, and definitions (`Set.HasFiniteTransversal`, `Hypergraph.subfamilyTransversalBound`). |

## 4. Relation to Prior Palomar Formalizations

Other variants in `FormalConjectures/ErdosProblems/644.lean` have separate external work (e.g., `r_eq_four` in open upstream PR #13201, and `r_eq_six` / `four_m_lower_bound` in `barislabs/erdos-644-transversals`). This repository intentionally targets **only** the previously unclaimed theorem `Erdos644.erdos_644.variants.r_eq_five`.

## 5. Repository Structure

```text
.
├── Challenge.lean              # Exact upstream statement (pure Mathlib, 1 sorry placeholder)
├── Solution.lean               # Complete 0-sorry proof of Erdos644.erdos_644.variants.r_eq_five
├── comparator.json             # Theorem list for automated comparator verification
├── formalization.yaml          # Structured metadata (v0.4)
├── lakefile.toml               # Lean 4 Lake project configuration
├── lake-manifest.json          # Pinned Mathlib rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842
├── lean-toolchain              # leanprover/lean4:v4.36.0
├── LICENSE                     # Apache-2.0
└── .github/workflows/palomar-preflight.yml
```

## 6. Key Lemmas & Proof Architecture

- `Erdos644.subfamilyTransversalBound_five_le`: Elementary upper bound $f(k, 5) \le \lceil 5k/4 \rceil$ via disjoint edge pair $(A, B)$ and minimum $B$-avoiding intersection size $s_A$.
- `Erdos644.three_rect_cover_of_unique_x` & `Erdos644.three_rect_cover_bound`: Combinatorial bound $5k \le 4 \max_i(|A_i| + |B_i|)$ for any $3$-rectangle cover of a $k \times k$ product $X \times Y$.
- `Erdos644.le_subfamilyTransversalBound_five`: Lower bound $\lceil 5k/4 \rceil \le f(k, 5)$ via the complete $k$-uniform hypergraph on $n = k - 1 + \lceil 5k/4 \rceil$ vertices.
- `Erdos644.erdos_644.variants.r_eq_five`: Target theorem combining both bounds via `le_antisymm`.

## 7. Build & Verification Instructions

```bash
lake build Challenge Solution
```

To check axioms for the target theorem:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos644.erdos_644.variants.r_eq_five
EOF
```

## 8. Axiom & Mechanical Verification Summary

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Build status**: `lake build Challenge Solution` passes with **0 errors**, **0 warnings**, and **0 `sorry`** in `Solution.lean`.
- **Axioms (`Erdos644.erdos_644.variants.r_eq_five`)**: `[propext, Classical.choice, Quot.sound]`
- **Comparator**: `comparator.json` lists `Erdos644.erdos_644.variants.r_eq_five` with `definition_names: []`; `Solution.lean` does not import `Challenge.lean`.

## 9. Limitations & Scope

- This repository proves `Erdos644.erdos_644.variants.r_eq_five` ($f(k, 5) = \lceil 5k/4 \rceil$ for $k \ge 3$); it does not formalize the other solved variants ($r = 4, 6, 7$) or the open asymptotic conjectures `erdos_644.parts.i` and `erdos_644.parts.ii`.
- No independent human line-by-line review of the Lean proof is claimed beyond automated type-checking, axiom auditing, and upstream statement comparison.

## 10. AI Assistance & Authorship Disclosure

**Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)

**AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. Mechanically verified via Lean 4 / Lake compilation, axiom auditing, and upstream statement alignment checks; no independent human review of the mathematical proof is claimed.

## 11. References & License

- P. Erdős, D. Fon-Der-Flaass, A. V. Kostochka, and Zs. Tuza, *Small transversals in uniform hypergraphs*, Siberian Advances in Mathematics **2** (1992), 82–88.
- Upstream statement source: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/644.lean).

Licensed under the [Apache License, Version 2.0](LICENSE).
