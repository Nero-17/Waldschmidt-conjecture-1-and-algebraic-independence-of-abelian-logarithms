import Q484.Stopping.ComplementProbability
import Q484.Stopping.Stability

namespace Q484.Stopping
open scoped Classical
open Finset
set_option maxHeartbeats 1800000

private theorem average_with_decisions {G I C : Type*}
    (s : Finset G) (t : Finset I) (u : Finset C) (m : ℕ)
    (R : G → I → Prop) (E : G → C → Prop)
    [dr : ∀ g i, Decidable (R g i)] [de : ∀ g c, Decidable (E g c)]
    (ht : t.Nonempty) (hu : u.Nonempty)
    (hm : ∀ i ∈ t, s.card ≤ 2 * (s.filter (fun g => R g i)).card)
    (he : ∀ g ∈ s, t.card ≤ 4 * (t.filter (R g)).card →
      m ≤ (u.filter (E g)).card) :
    ∃ c ∈ u, s.card * m ≤ 3 * (u.card * (s.filter (fun g => E g c)).card) := by
  have er : dr = fun g i => Classical.propDecidable (R g i) := Subsingleton.elim _ _
  have ee : de = fun g c => Classical.propDecidable (E g c) := Subsingleton.elim _ _
  subst dr
  subst de
  exact common_complement_count s t u m R E ht hu hm he

theorem u10_average_graphs {G I : Type} [Fintype I] [DecidableEq I]
    {K V : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, Finite (V i)]
    [∀ i, FiniteDimensional (K i) (V i)]
    (W B : ∀ i, Submodule (K i) (V i)) [∀ i, Fintype (B i →ₗ[K i] W i)]
    (h : ∀ i, IsCompl (W i) (B i)) (γ : G → ∀ i, V i ≃ₗ[K i] V i)
    (s : Finset G) (t : Finset I) (ht : t.Nonempty)
    (move : ∀ i ∈ t, s.card ≤ 2 * (s.filter fun g =>
      (W i).map (γ g i).toLinearMap ≠ W i).card)
    {r k : ℕ} {b x c a D : ℝ} (size : 4 * (r*k) ≤ t.card)
    (low : ∀ i ∈ t, b ≤ 1 / (Fintype.card (K i) : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r) :
    let moved := fun g => t.filter fun i => (W i).map (γ g i).toLinearMap ≠ W i
    let choices := (univ : Finset (∀ i, B i →ₗ[K i] W i))
    ∃ z ∈ choices, s.card * successThreshold c a D choices.card ≤
      3 * (choices.card * (s.filter fun g =>
        r ≤ ((moved g).filter fun i => ∃ v : W i, v ≠ 0 ∧
          v.val ∈ (pulledGraph (h i) (z i)).map (γ g i).toLinearMap).card).card) := by
  intro moved choices
  let R := fun g i => (W i).map (γ g i).toLinearMap ≠ W i
  let E := fun g (z : ∀ i, B i →ₗ[K i] W i) => r ≤ ((moved g).filter fun i =>
    ∃ v : W i, v ≠ 0 ∧ v.val ∈ (pulledGraph (h i) (z i)).map (γ g i).toLinearMap).card
  have hm : ∀ i ∈ t, s.card ≤ 2 * (s.filter fun g => R g i).card := by
    intro i hi
    refine (move i hi).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
    intro g hg
    exact mem_filter.mpr ⟨(mem_filter.mp hg).1,(mem_filter.mp hg).2⟩
  have he : ∀ g ∈ s, t.card ≤ 4 * (t.filter (R g)).card →
      successThreshold c a D choices.card ≤ (choices.filter (E g)).card := by
    intro g _ hg
    have hsub : t.filter (R g) ⊆ moved g := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    have hcard := Finset.card_le_card hsub
    have hsize : r*k ≤ (moved g).card := by omega
    have hb := complement_threshold W B h (γ g) (moved g)
      (fun i hi => (mem_filter.mp hi).2) hsize
      (fun i hi => low i (mem_filter.mp hi).1) h0 h1 hx budget
    unfold choices
    rw [Finset.card_univ]
    refine hb.trans (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  exact average_with_decisions s t choices
    (successThreshold c a D choices.card) R E ht Finset.univ_nonempty hm he
end Q484.Stopping
