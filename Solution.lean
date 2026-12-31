/-
Copyright 2026 Hong Haomiao (dumbjack).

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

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

/-!
## Part 1: Upper Bound `f(k, 5) ≤ ⌈5k / 4⌉`
-/

private theorem subfamilyTransversalBound_five_le (k : ℕ) (hk : 3 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 5 2 ≤ (((5 * k + 3) / 4 : ℕ) : ℕ∞) := by
  classical
  set m : ℕ := (5 * k + 3) / 4
  have hkm : k ≤ m := by omega
  have h4m : 5 * k ≤ 4 * m := by omega
  refine iInf_le_of_le m (iInf_le_of_le ?_ le_rfl)
  intro V F hu hl
  by_contra hno
  -- Step 1: There exist two disjoint edges A, B ∈ F.
  have hdisj_ex : ∃ A ∈ F, ∃ B ∈ F, Disjoint A B := by
    by_cases hFne : F.Nonempty
    · obtain ⟨A, hAF⟩ := hFne
      by_contra! hall
      refine hno ⟨A, by rw [hu A hAF]; exact hkm, fun E hEF ↦ ?_⟩
      exact Finset.not_disjoint_iff.mp (hall A hAF E hEF)
    · exfalso
      exact hno ⟨∅, by simp, fun E hEF ↦ (hFne ⟨E, hEF⟩).elim⟩
  obtain ⟨A, hAF, B, hBF, hAB⟩ := hdisj_ex
  have hAcard : A.card = k := hu A hAF
  have hBcard : B.card = k := hu B hBF
  -- Step 2: Any 3 edges of F have a 2-transversal {a, b} with a ∈ A and b ∈ B.
  have h3 : ∀ E₁ ∈ F, ∀ E₂ ∈ F, ∀ E₃ ∈ F,
      ∃ a ∈ A, ∃ b ∈ B, (a ∈ E₁ ∨ b ∈ E₁) ∧ (a ∈ E₂ ∨ b ∈ E₂) ∧ (a ∈ E₃ ∨ b ∈ E₃) := by
    intro E₁ hE₁ E₂ hE₂ E₃ hE₃
    let E : Finset (Finset V) := {A, B, E₁, E₂, E₃}
    have hEF : (↑E : Set (Finset V)) ⊆ F := by
      intro e he
      simp only [E, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hEcard : E.card ≤ 5 := by
      dsimp only [E]
      exact (Finset.card_insert_le _ _).trans <|
        Nat.add_le_add_right ((Finset.card_insert_le _ _).trans <|
          Nat.add_le_add_right ((Finset.card_insert_le _ _).trans <|
            Nat.add_le_add_right (Finset.card_le_two) 1) 1) 1
    obtain ⟨S, hScard, hShit⟩ := hl E hEF hEcard
    obtain ⟨a, haS, haA⟩ := hShit A (by simp [E])
    obtain ⟨b, hbS, hbB⟩ := hShit B (by simp [E])
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB haA (h.symm ▸ hbB)
    have hSeq : S = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by simpa [hab] using hScard)).symm
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hit_of : ∀ e ∈ E, a ∈ e ∨ b ∈ e := by
      intro e he
      obtain ⟨v, hvS, hve⟩ := hShit e he
      rw [hSeq] at hvS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with rfl | rfl
      · exact Or.inl hve
      · exact Or.inr hve
    exact ⟨a, haA, b, hbB,
      hit_of E₁ (by simp [E]), hit_of E₂ (by simp [E]), hit_of E₃ (by simp [E])⟩
  -- Step 3: Pick E₀ ∈ F disjoint from B minimizing sA = (E₀ ∩ A).card.
  have hP_ex : ∃ n : ℕ, ∃ E ∈ F, Disjoint E B ∧ (E ∩ A).card = n :=
    ⟨k, A, hAF, hAB, by simp [hAcard]⟩
  set sA : ℕ := Nat.find hP_ex
  obtain ⟨E₀, hE₀F, hE₀B, hE₀card⟩ := Nat.find_spec hP_ex
  have hmin : ∀ E ∈ F, Disjoint E B → sA ≤ (E ∩ A).card := fun E hEF hEB ↦
    Nat.find_min' hP_ex ⟨E, hEF, hEB, rfl⟩
  have hsA_le : sA ≤ k := by
    have h1 : (E₀ ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hsA_pos : 1 ≤ sA := by
    obtain ⟨a, haA, b, hbB, h1, _, _⟩ := h3 E₀ hE₀F E₀ hE₀F E₀ hE₀F
    have hb_not : b ∉ E₀ := fun hb ↦ Finset.disjoint_left.mp hE₀B hb hbB
    have haE₀ : a ∈ E₀ := h1.resolve_right hb_not
    have hpos : 0 < (E₀ ∩ A).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haE₀, haA⟩⟩
    omega
  -- Step 4: Upper bound m + sA ≤ 2 * k via T_A ∪ B where T_A ⊆ A has size k - sA + 1.
  have h_upper_sA : m + sA ≤ 2 * k := by
    obtain ⟨TA, hTA_sub, hTA_card⟩ :=
      Finset.exists_subset_card_eq (s := A) (n := k - sA + 1) (by omega)
    have hhit : ∀ E ∈ F, ∃ v ∈ TA ∪ B, v ∈ E := by
      intro E hEF
      by_cases hEB : Disjoint E B
      · have hEcard : sA ≤ (E ∩ A).card := hmin E hEF hEB
        have hnd : ¬ Disjoint TA (E ∩ A) := by
          intro hd
          have hsub : TA ∪ (E ∩ A) ⊆ A :=
            Finset.union_subset hTA_sub Finset.inter_subset_right
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd, hTA_card, hAcard] at hle
          omega
        obtain ⟨v, hvTA, hvEA⟩ := Finset.not_disjoint_iff.mp hnd
        exact ⟨v, Finset.mem_union_left B hvTA, (Finset.mem_inter.mp hvEA).1⟩
      · obtain ⟨v, hvE, hvB⟩ := Finset.not_disjoint_iff.mp hEB
        exact ⟨v, Finset.mem_union_right TA hvB, hvE⟩
    have hnot_le : ¬ (TA ∪ B).card ≤ m := fun hle ↦ hno ⟨TA ∪ B, hle, hhit⟩
    have hcard_le : (TA ∪ B).card ≤ (k - sA + 1) + k :=
      (Finset.card_union_le TA B).trans (by rw [hTA_card, hBcard])
    omega
  -- Step 5: Lower bound m < sA + k via (E₀ ∩ A) ∪ B.
  have h_sA_add_k : m < sA + k := by
    have hhit : ∀ E ∈ F, ∃ v ∈ (E₀ ∩ A) ∪ B, v ∈ E := by
      intro E hEF
      by_cases hEB : Disjoint E B
      · obtain ⟨a, haA, b, hbB, h1, h2, _⟩ := h3 E₀ hE₀F E hEF B hBF
        have hbE₀ : b ∉ E₀ := fun hb ↦ Finset.disjoint_left.mp hE₀B hb hbB
        have hbE : b ∉ E := fun hb ↦ Finset.disjoint_left.mp hEB hb hbB
        have haE₀ : a ∈ E₀ := h1.resolve_right hbE₀
        have haE : a ∈ E := h2.resolve_right hbE
        exact ⟨a, Finset.mem_union_left B (Finset.mem_inter.mpr ⟨haE₀, haA⟩), haE⟩
      · obtain ⟨v, hvE, hvB⟩ := Finset.not_disjoint_iff.mp hEB
        exact ⟨v, Finset.mem_union_right _ hvB, hvE⟩
    have hnot_le : ¬ ((E₀ ∩ A) ∪ B).card ≤ m := fun hle ↦ hno ⟨(E₀ ∩ A) ∪ B, hle, hhit⟩
    have hcard_le : ((E₀ ∩ A) ∪ B).card ≤ sA + k :=
      (Finset.card_union_le _ _).trans (by rw [hE₀card, hBcard])
    omega
  -- Step 6: Lower bound 2 * m + 1 ≤ k + 2 * sA via Y ⊆ B of size m - sA.
  obtain ⟨Y, hYB, hYcard⟩ :=
    Finset.exists_subset_card_eq (s := B) (n := m - sA) (by omega)
  have hmiss : ∃ E₁ ∈ F, Disjoint ((E₀ ∩ A) ∪ Y) E₁ := by
    by_contra! hall
    refine hno ⟨(E₀ ∩ A) ∪ Y, ?_, fun E hEF ↦ Finset.not_disjoint_iff.mp (hall E hEF)⟩
    exact (Finset.card_union_le _ _).trans (by rw [hE₀card, hYcard]; omega)
  obtain ⟨E₁, hE₁F, hE₁disj⟩ := hmiss
  have hE₁B_sub : E₁ ∩ B ⊆ B \ Y := by
    intro v hv
    obtain ⟨hvE₁, hvB⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_sdiff.mpr ⟨hvB, fun hvY ↦ ?_⟩
    exact Finset.disjoint_left.mp hE₁disj (Finset.mem_union_right _ hvY) hvE₁
  have hE₁B_card : (E₁ ∩ B).card ≤ k - (m - sA) := by
    have hle := Finset.card_le_card hE₁B_sub
    have hsdiff := Finset.card_sdiff_add_card_eq_card hYB
    omega
  have hhit2 : ∀ E ∈ F, ∃ v ∈ (E₀ ∩ A) ∪ (E₁ ∩ B), v ∈ E := by
    intro E hEF
    obtain ⟨a, haA, b, hbB, h1, h2, h3'⟩ := h3 E₀ hE₀F E₁ hE₁F E hEF
    have hbE₀ : b ∉ E₀ := fun hb ↦ Finset.disjoint_left.mp hE₀B hb hbB
    have haE₀ : a ∈ E₀ := h1.resolve_right hbE₀
    have ha_in : a ∈ E₀ ∩ A := Finset.mem_inter.mpr ⟨haE₀, haA⟩
    have haE₁ : a ∉ E₁ := fun ha ↦
      Finset.disjoint_left.mp hE₁disj (Finset.mem_union_left Y ha_in) ha
    have hbE₁ : b ∈ E₁ := h2.resolve_left haE₁
    have hb_in : b ∈ E₁ ∩ B := Finset.mem_inter.mpr ⟨hbE₁, hbB⟩
    rcases h3' with haE | hbE
    · exact ⟨a, Finset.mem_union_left _ ha_in, haE⟩
    · exact ⟨b, Finset.mem_union_right _ hb_in, hbE⟩
  have hnot_le2 : ¬ ((E₀ ∩ A) ∪ (E₁ ∩ B)).card ≤ m := fun hle ↦
    hno ⟨(E₀ ∩ A) ∪ (E₁ ∩ B), hle, hhit2⟩
  have hcard_le2 : ((E₀ ∩ A) ∪ (E₁ ∩ B)).card ≤ sA + (k - (m - sA)) :=
    (Finset.card_union_le _ _).trans (by rw [hE₀card]; omega)
  omega

/-!
## Part 2: Lower Bound `⌈5k / 4⌉ ≤ f(k, 5)`
-/

private lemma three_rect_cover_of_unique_x {α : Type*} [DecidableEq α]
    {X Y A₁ A₂ A₃ B₁ B₂ B₃ : Finset α} {k : ℕ}
    (hX : X.card = k) (hY : Y.card = k)
    (hA₁ : A₁ ⊆ X) (_hA₂ : A₂ ⊆ X) (_hA₃ : A₃ ⊆ X)
    (hB₁ : B₁ ⊆ Y) (hB₂ : B₂ ⊆ Y) (hB₃ : B₃ ⊆ Y)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, (x ∈ A₁ ∧ y ∈ B₁) ∨ (x ∈ A₂ ∧ y ∈ B₂) ∨ (x ∈ A₃ ∧ y ∈ B₃))
    (hx₀ : ∃ x₀ ∈ X, x₀ ∈ A₁ ∧ x₀ ∉ A₂ ∧ x₀ ∉ A₃) :
    5 * k ≤ 4 * max (A₁.card + B₁.card) (max (A₂.card + B₂.card) (A₃.card + B₃.card)) := by
  set s := max (A₁.card + B₁.card) (max (A₂.card + B₂.card) (A₃.card + B₃.card))
  have hs₁ : A₁.card + B₁.card ≤ s := le_max_left _ _
  have hs₂ : A₂.card + B₂.card ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs₃ : A₃.card + B₃.card ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨x₀, hx₀X, _, hx₀2, hx₀3⟩ := hx₀
  have hB₁_eq : B₁ = Y := by
    refine Finset.Subset.antisymm hB₁ fun y hy ↦ ?_
    rcases hcov x₀ hx₀X y hy with ⟨_, hy1⟩ | ⟨hx2, _⟩ | ⟨hx3, _⟩
    · exact hy1
    · exact (hx₀2 hx2).elim
    · exact (hx₀3 hx3).elim
  have hB₁_card : B₁.card = k := hB₁_eq ▸ hY
  by_cases hy0 : ∃ y₀ ∈ Y, y₀ ∉ B₂ ∧ y₀ ∉ B₃
  · obtain ⟨y₀, hy₀Y, hy₀2, hy₀3⟩ := hy0
    have hA₁_eq : A₁ = X := by
      refine Finset.Subset.antisymm hA₁ fun x hx ↦ ?_
      rcases hcov x hx y₀ hy₀Y with ⟨hx1, _⟩ | ⟨_, hy2⟩ | ⟨_, hy3⟩
      · exact hx1
      · exact (hy₀2 hy2).elim
      · exact (hy₀3 hy3).elim
    have hA₁_card : A₁.card = k := hA₁_eq ▸ hX
    omega
  · push Not at hy0
    have hY_sub : Y ⊆ B₂ ∪ B₃ := fun y hy ↦ by
      by_cases hy2 : y ∈ B₂
      · exact Finset.mem_union_left B₃ hy2
      · exact Finset.mem_union_right B₂ (hy0 y hy hy2)
    have hB23 : k ≤ B₂.card + B₃.card := by
      calc k = Y.card := hY.symm
        _ ≤ (B₂ ∪ B₃).card := Finset.card_le_card hY_sub
        _ ≤ B₂.card + B₃.card := Finset.card_union_le B₂ B₃
    by_cases hboth : (∃ y₂ ∈ Y, y₂ ∉ B₃) ∧ (∃ y₃ ∈ Y, y₃ ∉ B₂)
    · obtain ⟨⟨y₂, hy₂Y, hy₂3⟩, ⟨y₃, hy₃Y, hy₃2⟩⟩ := hboth
      have hX_sub_12 : X ⊆ A₁ ∪ A₂ := fun x hx ↦ by
        rcases hcov x hx y₂ hy₂Y with ⟨hx1, _⟩ | ⟨hx2, _⟩ | ⟨_, hy3⟩
        · exact Finset.mem_union_left A₂ hx1
        · exact Finset.mem_union_right A₁ hx2
        · exact (hy₂3 hy3).elim
      have hX_sub_13 : X ⊆ A₁ ∪ A₃ := fun x hx ↦ by
        rcases hcov x hx y₃ hy₃Y with ⟨hx1, _⟩ | ⟨_, hy2⟩ | ⟨hx3, _⟩
        · exact Finset.mem_union_left A₃ hx1
        · exact (hy₃2 hy2).elim
        · exact Finset.mem_union_right A₁ hx3
      have hA12 : k ≤ A₁.card + A₂.card := by
        calc k = X.card := hX.symm
          _ ≤ (A₁ ∪ A₂).card := Finset.card_le_card hX_sub_12
          _ ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
      have hA13 : k ≤ A₁.card + A₃.card := by
        calc k = X.card := hX.symm
          _ ≤ (A₁ ∪ A₃).card := Finset.card_le_card hX_sub_13
          _ ≤ A₁.card + A₃.card := Finset.card_union_le A₁ A₃
      omega
    · have hfull : B₃ = Y ∨ B₂ = Y := by
        by_cases h3 : ∃ y₂ ∈ Y, y₂ ∉ B₃
        · right
          refine Finset.Subset.antisymm hB₂ fun y hy ↦ ?_
          by_contra hy2
          exact hboth ⟨h3, ⟨y, hy, hy2⟩⟩
        · left
          push Not at h3
          exact Finset.Subset.antisymm hB₃ h3
      have hX_sub_all : X ⊆ A₁ ∪ (A₂ ∪ A₃) := by
        intro x hx
        by_cases hk0 : k = 0
        · exfalso
          have hXe : X = ∅ := Finset.card_eq_zero.mp (hX.trans hk0)
          exact Finset.notMem_empty x (hXe ▸ hx)
        · obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
          rcases hcov x hx y hyY with ⟨hx1, _⟩ | ⟨hx2, _⟩ | ⟨hx3, _⟩
          · exact Finset.mem_union_left _ hx1
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx2)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx3)
      have hA123 : k ≤ A₁.card + A₂.card + A₃.card := by
        calc k = X.card := hX.symm
          _ ≤ (A₁ ∪ (A₂ ∪ A₃)).card := Finset.card_le_card hX_sub_all
          _ ≤ A₁.card + (A₂ ∪ A₃).card := Finset.card_union_le _ _
          _ ≤ A₁.card + (A₂.card + A₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = A₁.card + A₂.card + A₃.card := by omega
      rcases hfull with hB₃_eq | hB₂_eq
      · have hB₃_card : B₃.card = k := hB₃_eq ▸ hY
        by_cases hx1 : ∃ x₁ ∈ X, x₁ ∉ A₁ ∧ x₁ ∉ A₃
        · obtain ⟨x₁, hx₁X, hx₁1, hx₁3⟩ := hx1
          have hB₂_eq : B₂ = Y := by
            refine Finset.Subset.antisymm hB₂ fun y hy ↦ ?_
            rcases hcov x₁ hx₁X y hy with ⟨hx1', _⟩ | ⟨_, hy2⟩ | ⟨hx3', _⟩
            · exact (hx₁1 hx1').elim
            · exact hy2
            · exact (hx₁3 hx3').elim
          have hB₂_card : B₂.card = k := hB₂_eq ▸ hY
          omega
        · push Not at hx1
          have hX_sub_13 : X ⊆ A₁ ∪ A₃ := fun x hx ↦ by
            by_cases hx1' : x ∈ A₁
            · exact Finset.mem_union_left A₃ hx1'
            · exact Finset.mem_union_right A₁ (hx1 x hx hx1')
          have hA13 : k ≤ A₁.card + A₃.card := by
            calc k = X.card := hX.symm
              _ ≤ (A₁ ∪ A₃).card := Finset.card_le_card hX_sub_13
              _ ≤ A₁.card + A₃.card := Finset.card_union_le A₁ A₃
          omega
      · have hB₂_card : B₂.card = k := hB₂_eq ▸ hY
        by_cases hx1 : ∃ x₁ ∈ X, x₁ ∉ A₁ ∧ x₁ ∉ A₂
        · obtain ⟨x₁, hx₁X, hx₁1, hx₁2⟩ := hx1
          have hB₃_eq : B₃ = Y := by
            refine Finset.Subset.antisymm hB₃ fun y hy ↦ ?_
            rcases hcov x₁ hx₁X y hy with ⟨hx1', _⟩ | ⟨hx2', _⟩ | ⟨_, hy3⟩
            · exact (hx₁1 hx1').elim
            · exact (hx₁2 hx2').elim
            · exact hy3
          have hB₃_card : B₃.card = k := hB₃_eq ▸ hY
          omega
        · push Not at hx1
          have hX_sub_12 : X ⊆ A₁ ∪ A₂ := fun x hx ↦ by
            by_cases hx1' : x ∈ A₁
            · exact Finset.mem_union_left A₂ hx1'
            · exact Finset.mem_union_right A₁ (hx1 x hx hx1')
          have hA12 : k ≤ A₁.card + A₂.card := by
            calc k = X.card := hX.symm
              _ ≤ (A₁ ∪ A₂).card := Finset.card_le_card hX_sub_12
              _ ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
          omega

private lemma three_rect_cover_bound {α : Type*} [DecidableEq α]
    {X Y A₁ A₂ A₃ B₁ B₂ B₃ : Finset α} {k : ℕ}
    (hk : 1 ≤ k)
    (hX : X.card = k) (hY : Y.card = k)
    (hA₁ : A₁ ⊆ X) (hA₂ : A₂ ⊆ X) (hA₃ : A₃ ⊆ X)
    (hB₁ : B₁ ⊆ Y) (hB₂ : B₂ ⊆ Y) (hB₃ : B₃ ⊆ Y)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, (x ∈ A₁ ∧ y ∈ B₁) ∨ (x ∈ A₂ ∧ y ∈ B₂) ∨ (x ∈ A₃ ∧ y ∈ B₃)) :
    5 * k ≤ 4 * max (A₁.card + B₁.card) (max (A₂.card + B₂.card) (A₃.card + B₃.card)) := by
  set s := max (A₁.card + B₁.card) (max (A₂.card + B₂.card) (A₃.card + B₃.card))
  have hs₁ : A₁.card + B₁.card ≤ s := le_max_left _ _
  have hs₂ : A₂.card + B₂.card ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs₃ : A₃.card + B₃.card ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  let degA : α → ℕ := fun x ↦
    (if x ∈ A₁ then 1 else 0) + (if x ∈ A₂ then 1 else 0) + (if x ∈ A₃ then 1 else 0)
  let degB : α → ℕ := fun y ↦
    (if y ∈ B₁ then 1 else 0) + (if y ∈ B₂ then 1 else 0) + (if y ∈ B₃ then 1 else 0)
  by_cases hdeg : (∀ x ∈ X, 2 ≤ degA x) ∧ (∀ y ∈ Y, 2 ≤ degB y)
  · have hsumA : ∑ x ∈ X, degA x = A₁.card + A₂.card + A₃.card := by
      simp only [degA, Finset.sum_add_distrib, ← Finset.card_filter]
      have h1 : (X.filter (· ∈ A₁)) = A₁ := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA₁ h, h⟩⟩
      have h2 : (X.filter (· ∈ A₂)) = A₂ := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA₂ h, h⟩⟩
      have h3 : (X.filter (· ∈ A₃)) = A₃ := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA₃ h, h⟩⟩
      rw [h1, h2, h3]
    have hsumB : ∑ y ∈ Y, degB y = B₁.card + B₂.card + B₃.card := by
      simp only [degB, Finset.sum_add_distrib, ← Finset.card_filter]
      have h1 : (Y.filter (· ∈ B₁)) = B₁ := by
        ext y; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hB₁ h, h⟩⟩
      have h2 : (Y.filter (· ∈ B₂)) = B₂ := by
        ext y; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hB₂ h, h⟩⟩
      have h3 : (Y.filter (· ∈ B₃)) = B₃ := by
        ext y; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hB₃ h, h⟩⟩
      rw [h1, h2, h3]
    have hgeA : 2 * k ≤ A₁.card + A₂.card + A₃.card := by
      calc 2 * k = ∑ _x ∈ X, 2 := by simp [hX, mul_comm]
        _ ≤ ∑ x ∈ X, degA x := Finset.sum_le_sum hdeg.1
        _ = A₁.card + A₂.card + A₃.card := hsumA
    have hgeB : 2 * k ≤ B₁.card + B₂.card + B₃.card := by
      calc 2 * k = ∑ _y ∈ Y, 2 := by simp [hY, mul_comm]
        _ ≤ ∑ y ∈ Y, degB y := Finset.sum_le_sum hdeg.2
        _ = B₁.card + B₂.card + B₃.card := hsumB
    omega
  · by_cases hA : ∀ x ∈ X, 2 ≤ degA x
    · have hB_ex : ∃ y ∈ Y, degB y < 2 := by
        by_contra! hall
        exact hdeg ⟨hA, hall⟩
      obtain ⟨y₀, hy₀Y, hy₀lt⟩ := hB_ex
      obtain ⟨x₀, hx₀X⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      have hcov_sym : ∀ y ∈ Y, ∀ x ∈ X,
          (y ∈ B₁ ∧ x ∈ A₁) ∨ (y ∈ B₂ ∧ x ∈ A₂) ∨ (y ∈ B₃ ∧ x ∈ A₃) := by
        intro y hy x hx
        rcases hcov x hx y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
      rcases hcov_sym y₀ hy₀Y x₀ hx₀X with ⟨hy1, _⟩ | ⟨hy2, _⟩ | ⟨hy3, _⟩
      · have hy2 : y₀ ∉ B₂ := by dsimp [degB] at hy₀lt; split_ifs at hy₀lt <;> omega
        have hy3 : y₀ ∉ B₃ := by dsimp [degB] at hy₀lt; split_ifs at hy₀lt <;> omega
        have h := three_rect_cover_of_unique_x hY hX hB₁ hB₂ hB₃ hA₁ hA₂ hA₃ hcov_sym
          ⟨y₀, hy₀Y, hy1, hy2, hy3⟩
        have hmax : max (B₁.card + A₁.card) (max (B₂.card + A₂.card) (B₃.card + A₃.card)) = s := by
          dsimp only [s]; omega
        omega
      · have hy1 : y₀ ∉ B₁ := by dsimp [degB] at hy₀lt; split_ifs at hy₀lt <;> omega
        have hy3 : y₀ ∉ B₃ := by dsimp [degB] at hy₀lt; split_ifs at hy₀lt <;> omega
        have hcov' : ∀ y ∈ Y, ∀ x ∈ X,
            (y ∈ B₂ ∧ x ∈ A₂) ∨ (y ∈ B₁ ∧ x ∈ A₁) ∨ (y ∈ B₃ ∧ x ∈ A₃) := fun y hy x hx ↦ by
          rcases hcov_sym y hy x hx with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr h3)
        have h := three_rect_cover_of_unique_x hY hX hB₂ hB₁ hB₃ hA₂ hA₁ hA₃ hcov'
          ⟨y₀, hy₀Y, hy2, hy1, hy3⟩
        have hmax : max (B₂.card + A₂.card) (max (B₁.card + A₁.card) (B₃.card + A₃.card)) = s := by
          dsimp only [s]; omega
        omega
      · have hy1 : y₀ ∉ B₁ := by dsimp [degB] at hy₀lt; split_ifs at hy₀lt <;> omega
        have hy2 : y₀ ∉ B₂ := by dsimp [degB] at hy₀lt; split_ifs at hy₀lt <;> omega
        have hcov' : ∀ y ∈ Y, ∀ x ∈ X,
            (y ∈ B₃ ∧ x ∈ A₃) ∨ (y ∈ B₁ ∧ x ∈ A₁) ∨ (y ∈ B₂ ∧ x ∈ A₂) := fun y hy x hx ↦ by
          rcases hcov_sym y hy x hx with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl h3
        have h := three_rect_cover_of_unique_x hY hX hB₃ hB₁ hB₂ hA₃ hA₁ hA₂ hcov'
          ⟨y₀, hy₀Y, hy3, hy1, hy2⟩
        have hmax : max (B₃.card + A₃.card) (max (B₁.card + A₁.card) (B₂.card + A₂.card)) = s := by
          dsimp only [s]; omega
        omega
    · have hA_ex : ∃ x ∈ X, degA x < 2 := by
        by_contra! hall
        exact hA hall
      obtain ⟨x₀, hx₀X, hx₀lt⟩ := hA_ex
      obtain ⟨y₀, hy₀Y⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      rcases hcov x₀ hx₀X y₀ hy₀Y with ⟨hx1, _⟩ | ⟨hx2, _⟩ | ⟨hx3, _⟩
      · have hx2 : x₀ ∉ A₂ := by dsimp [degA] at hx₀lt; split_ifs at hx₀lt <;> omega
        have hx3 : x₀ ∉ A₃ := by dsimp [degA] at hx₀lt; split_ifs at hx₀lt <;> omega
        exact three_rect_cover_of_unique_x hX hY hA₁ hA₂ hA₃ hB₁ hB₂ hB₃ hcov
          ⟨x₀, hx₀X, hx1, hx2, hx3⟩
      · have hx1 : x₀ ∉ A₁ := by dsimp [degA] at hx₀lt; split_ifs at hx₀lt <;> omega
        have hx3 : x₀ ∉ A₃ := by dsimp [degA] at hx₀lt; split_ifs at hx₀lt <;> omega
        have hcov' : ∀ x ∈ X, ∀ y ∈ Y,
            (x ∈ A₂ ∧ y ∈ B₂) ∨ (x ∈ A₁ ∧ y ∈ B₁) ∨ (x ∈ A₃ ∧ y ∈ B₃) := fun x hx y hy ↦ by
          rcases hcov x hx y hy with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr h3)
        have h := three_rect_cover_of_unique_x hX hY hA₂ hA₁ hA₃ hB₂ hB₁ hB₃ hcov'
          ⟨x₀, hx₀X, hx2, hx1, hx3⟩
        have hmax : max (A₂.card + B₂.card) (max (A₁.card + B₁.card) (A₃.card + B₃.card)) = s := by
          dsimp only [s]; omega
        omega
      · have hx1 : x₀ ∉ A₁ := by dsimp [degA] at hx₀lt; split_ifs at hx₀lt <;> omega
        have hx2 : x₀ ∉ A₂ := by dsimp [degA] at hx₀lt; split_ifs at hx₀lt <;> omega
        have hcov' : ∀ x ∈ X, ∀ y ∈ Y,
            (x ∈ A₃ ∧ y ∈ B₃) ∨ (x ∈ A₁ ∧ y ∈ B₁) ∨ (x ∈ A₂ ∧ y ∈ B₂) := fun x hx y hy ↦ by
          rcases hcov x hx y hy with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl h3
        have h := three_rect_cover_of_unique_x hX hY hA₃ hA₁ hA₂ hB₃ hB₁ hB₂ hcov'
          ⟨x₀, hx₀X, hx3, hx1, hx2⟩
        have hmax : max (A₃.card + B₃.card) (max (A₁.card + B₁.card) (A₂.card + B₂.card)) = s := by
          dsimp only [s]; omega
        omega

private theorem le_subfamilyTransversalBound_five (k : ℕ) (hk : 3 ≤ k) :
    (((5 * k + 3) / 4 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k 5 2 := by
  classical
  set m : ℕ := (5 * k + 3) / 4
  set n : ℕ := k - 1 + m
  have hkn : k ≤ n := by omega
  have h2n : 2 * n < 5 * k := by omega
  have hnk : n - k = m - 1 := by omega
  have h4nk : 4 * (n - k) < 5 * k := by omega
  refine le_iInf₂ fun b hb ↦ ?_
  by_contra hlt
  have hlt' : b < m := by exact_mod_cast lt_of_not_ge hlt
  let F : Set (Finset (Fin n)) := {e | e.card = k}
  -- First show F has no transversal of size b < m.
  have hno_b : ¬ F.HasFiniteTransversal b := by
    rintro ⟨S, hSb, hhit⟩
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
    obtain ⟨e, he_sub, he_card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)) \ S) (n := k) (by omega)
    obtain ⟨v, hvS, hve⟩ := hhit e he_card
    exact (Finset.mem_sdiff.mp (he_sub hve)).2 hvS
  -- Next show every E ⊆ F of size ≤ 5 has a 2-transversal.
  have hl : ∀ E : Finset (Finset (Fin n)), (↑E : Set _) ⊆ F → E.card ≤ 5 →
      (E : Set (Finset (Fin n))).HasFiniteTransversal 2 := by
    intro E₀ hE₀F hE₀card
    -- Pad E₀ to a 5-element subfamily E ⊆ univ.powersetCard k.
    let P := (Finset.univ : Finset (Fin n)).powersetCard k
    have hE₀P : E₀ ⊆ P := fun e he ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hE₀F he⟩
    have hPcard : 5 ≤ P.card := by
      have hPeq : P.card = n.choose k := by simp [P]
      rw [hPeq]
      have hk2n : k + 2 ≤ n := by omega
      have h1 : (k + 2).choose k ≤ n.choose k := Nat.choose_le_choose k hk2n
      have h2 : (k + 2).choose k = (k + 2).choose 2 := by
        have := Nat.choose_symm (show k ≤ k + 2 by omega)
        simpa [Nat.add_sub_cancel_left] using this.symm
      rw [h2, Nat.choose_two_right] at h1
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub] at h1
      have h3 : 5 ≤ (k + 2) * (k + 1) / 2 := by
        have : 10 ≤ (k + 2) * (k + 1) := by nlinarith
        omega
      omega
    have hsdiff_card : 5 - E₀.card ≤ (P \ E₀).card := by
      have := Finset.card_sdiff_add_card_eq_card hE₀P
      omega
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hsdiff_card
    let E : Finset (Finset (Fin n)) := E₀ ∪ R
    have hE₀E : E₀ ⊆ E := Finset.subset_union_left
    have hEP : E ⊆ P := Finset.union_subset hE₀P (hR_sub.trans Finset.sdiff_subset)
    have hEcard : E.card = 5 := by
      have hdisj : Disjoint E₀ R :=
        Disjoint.mono_right hR_sub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hR_card]
      omega
    suffices hE : (E : Set (Finset (Fin n))).HasFiniteTransversal 2 by
      obtain ⟨S, hS2, hhit⟩ := hE
      exact ⟨S, hS2, fun e he ↦ hhit e (hE₀E he)⟩
    have hu : ∀ e ∈ E, e.card = k := fun e he ↦ (Finset.mem_powersetCard.mp (hEP he)).2
    by_contra hno
    -- Double-count vertex degrees d(v) = #{e ∈ E | v ∈ e}.
    let d : Fin n → ℕ := fun v ↦ (E.filter (fun e ↦ v ∈ e)).card
    have hsum : ∑ v : Fin n, d v = 5 * k := by
      calc ∑ v : Fin n, d v
          = ∑ v : Fin n, ∑ e ∈ E, (if v ∈ e then 1 else 0) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp [d, Finset.card_filter]
        _ = ∑ e ∈ E, ∑ v : Fin n, (if v ∈ e then 1 else 0) := Finset.sum_comm
        _ = ∑ e ∈ E, e.card := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [← Finset.card_filter]
              congr 1
              ext v
              simp
        _ = 5 * k := by
              rw [Finset.sum_const_nat (fun e he ↦ hu e he), hEcard]
    have hv_ex : ∃ v : Fin n, 3 ≤ d v := by
      by_contra! hall
      have hle : ∑ v : Fin n, d v ≤ 2 * n := by
        calc ∑ v : Fin n, d v
            ≤ ∑ _v : Fin n, 2 := Finset.sum_le_sum fun v _ ↦ Nat.lt_succ_iff.mp (hall v)
          _ = 2 * n := by simp [mul_comm]
      omega
    obtain ⟨v, hv3⟩ := hv_ex
    -- Cannot have d v ≥ 4, else v plus one vertex from the remaining edge is a 2-transversal.
    have hdv_le : d v ≤ 3 := by
      by_contra h4
      have hrem_card : (E.filter (fun e ↦ v ∉ e)).card ≤ 1 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := E) (p := fun e ↦ v ∈ e)
        dsimp [d] at h4
        omega
      by_cases hrem_ne : (E.filter (fun e ↦ v ∉ e)).Nonempty
      · obtain ⟨e₅, he₅⟩ := hrem_ne
        have he₅E : e₅ ∈ E := (Finset.mem_filter.mp he₅).1
        have he₅_eq : E.filter (fun e ↦ v ∉ e) = {e₅} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨he₅, fun e he ↦ by
            by_contra hne
            have h2 : 2 ≤ (E.filter (fun e ↦ v ∉ e)).card :=
              Finset.one_lt_card.mpr ⟨e, he, e₅, he₅, hne⟩
            omega⟩
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hu e₅ he₅E]; omega)
        refine hno ⟨{v, w}, Finset.card_le_two, fun e he ↦ ?_⟩
        by_cases hve : v ∈ e
        · exact ⟨v, by simp, hve⟩
        · have he_mem : e ∈ E.filter (fun e ↦ v ∉ e) := Finset.mem_filter.mpr ⟨he, hve⟩
          rw [he₅_eq, Finset.mem_singleton] at he_mem
          exact ⟨w, by simp, he_mem ▸ hw⟩
      · refine hno ⟨{v}, by simp, fun e he ↦ ?_⟩
        by_contra! hve
        exact hrem_ne ⟨e, Finset.mem_filter.mpr ⟨he, hve v (by simp)⟩⟩
    have hdv3 : d v = 3 := by omega
    -- Split E into E_v (3 edges containing v) and E_nv (2 edges not containing v).
    let Ev := E.filter (fun e ↦ v ∈ e)
    let Env := E.filter (fun e ↦ v ∉ e)
    have hEv_card : Ev.card = 3 := hdv3
    have hEnv_card : Env.card = 2 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := E) (p := fun e ↦ v ∈ e)
      dsimp only [Ev, Env] at hEv_card ⊢
      omega
    obtain ⟨e₄, e₅, he₄₅, hEnv_eq⟩ := Finset.card_eq_two.mp hEnv_card
    obtain ⟨e₁, e₂, e₃, he₁₂, he₁₃, he₂₃, hEv_eq⟩ := Finset.card_eq_three.mp hEv_card
    have he₄E : e₄ ∈ E := (Finset.mem_filter.mp (show e₄ ∈ Env by rw [hEnv_eq]; simp)).1
    have he₅E : e₅ ∈ E := (Finset.mem_filter.mp (show e₅ ∈ Env by rw [hEnv_eq]; simp)).1
    have he₁E : e₁ ∈ E := (Finset.mem_filter.mp (show e₁ ∈ Ev by rw [hEv_eq]; simp)).1
    have he₂E : e₂ ∈ E := (Finset.mem_filter.mp (show e₂ ∈ Ev by rw [hEv_eq]; simp)).1
    have he₃E : e₃ ∈ E := (Finset.mem_filter.mp (show e₃ ∈ Ev by rw [hEv_eq]; simp)).1
    -- e₄ and e₅ must be disjoint, else v plus a common vertex is a 2-transversal.
    have hd₄₅ : Disjoint e₄ e₅ := by
      by_contra hnd
      obtain ⟨w, hw4, hw5⟩ := Finset.not_disjoint_iff.mp hnd
      refine hno ⟨{v, w}, Finset.card_le_two, fun e he ↦ ?_⟩
      by_cases hve : v ∈ e
      · exact ⟨v, by simp, hve⟩
      · have he_env : e ∈ Env := Finset.mem_filter.mpr ⟨he, hve⟩
        rw [hEnv_eq, Finset.mem_insert, Finset.mem_singleton] at he_env
        rcases he_env with rfl | rfl
        · exact ⟨w, by simp, hw4⟩
        · exact ⟨w, by simp, hw5⟩
    -- Define Aᵢ = e₄ \ eᵢ and Bᵢ = e₅ \ eᵢ for i = 1, 2, 3.
    have hcov : ∀ x ∈ e₄, ∀ y ∈ e₅,
        (x ∈ e₄ \ e₁ ∧ y ∈ e₅ \ e₁) ∨ (x ∈ e₄ \ e₂ ∧ y ∈ e₅ \ e₂) ∨
        (x ∈ e₄ \ e₃ ∧ y ∈ e₅ \ e₃) := by
      intro x hx y hy
      by_contra hnot
      refine hno ⟨{x, y}, Finset.card_le_two, fun e he ↦ ?_⟩
      by_cases hve : v ∈ e
      · have he_ev : e ∈ Ev := Finset.mem_filter.mpr ⟨he, hve⟩
        rw [hEv_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he_ev
        rcases he_ev with rfl | rfl | rfl
        · by_cases hx1 : x ∈ e
          · exact ⟨x, by simp, hx1⟩
          · by_cases hy1 : y ∈ e
            · exact ⟨y, by simp, hy1⟩
            · exact (hnot (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx, hx1⟩,
                Finset.mem_sdiff.mpr ⟨hy, hy1⟩⟩)).elim
        · by_cases hx2 : x ∈ e
          · exact ⟨x, by simp, hx2⟩
          · by_cases hy2 : y ∈ e
            · exact ⟨y, by simp, hy2⟩
            · exact (hnot (Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx, hx2⟩,
                Finset.mem_sdiff.mpr ⟨hy, hy2⟩⟩))).elim
        · by_cases hx3 : x ∈ e
          · exact ⟨x, by simp, hx3⟩
          · by_cases hy3 : y ∈ e
            · exact ⟨y, by simp, hy3⟩
            · exact (hnot (Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hx, hx3⟩,
                Finset.mem_sdiff.mpr ⟨hy, hy3⟩⟩))).elim
      · have he_env : e ∈ Env := Finset.mem_filter.mpr ⟨he, hve⟩
        rw [hEnv_eq, Finset.mem_insert, Finset.mem_singleton] at he_env
        rcases he_env with rfl | rfl
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp, hy⟩
    -- Each (e₄ \ eᵢ).card + (e₅ \ eᵢ).card ≤ n - k.
    have hrect_le : ∀ e ∈ E, (e₄ \ e).card + (e₅ \ e).card ≤ n - k := by
      intro e he
      have hd_sdiff : Disjoint (e₄ \ e) (e₅ \ e) :=
        Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hd₄₅
      have h_eq : (e₄ \ e) ∪ (e₅ \ e) = (e₄ ∪ e₅) \ e := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hd_e : Disjoint ((e₄ ∪ e₅) \ e) e := Finset.sdiff_disjoint
      have hcard_sum : ((e₄ ∪ e₅) \ e).card + e.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hd_e]
        exact (Finset.card_le_univ _).trans (by simp)
      rw [← Finset.card_union_of_disjoint hd_sdiff, h_eq]
      have hek : e.card = k := hu e he
      omega
    have h1 := hrect_le e₁ he₁E
    have h2 := hrect_le e₂ he₂E
    have h3 := hrect_le e₃ he₃E
    have hbound := three_rect_cover_bound (by omega : 1 ≤ k) (hu e₄ he₄E) (hu e₅ he₅E)
      Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset
      Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset hcov
    omega
  exact hno_b (hb (Fin n) F (fun _ he ↦ he) hl)

/-!
## Main Theorem
-/

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that
$f(k, 5) = \lceil \frac{5}{4}k \rceil$ for all $k \geq 3$.
-/
theorem erdos_644.variants.r_eq_five (k : ℕ) (hk : 3 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 5 2 = (((5 * k + 3) / 4 : ℕ) : ℕ∞) :=
  le_antisymm (subfamilyTransversalBound_five_le k hk)
    (le_subfamilyTransversalBound_five k hk)

end Erdos644
