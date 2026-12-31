/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace Set

/-- A family of finite sets has a transversal with at most `k` vertices. -/
def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

end Set

namespace Hypergraph

/-- Global transversal bound for a uniform family whose small subfamilies have small
transversals. Subfamilies with fewer than `q` edges are included. -/
noncomputable def subfamilyTransversalBound (k q a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (V : Type) (F : Set (Finset V)),
    (∀ e ∈ F, e.card = k) →
    (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ q →
      (E : Set (Finset V)).HasFiniteTransversal a) → F.HasFiniteTransversal b), (b : ℕ∞)

end Hypergraph

namespace Erdos644

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that
$f(k, 5) = \lceil \frac{5}{4}k \rceil$ for all $k \geq 3$.
-/
theorem erdos_644.variants.r_eq_five (k : ℕ) (hk : 3 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 5 2 = (((5 * k + 3) / 4 : ℕ) : ℕ∞) := by
  sorry

end Erdos644
