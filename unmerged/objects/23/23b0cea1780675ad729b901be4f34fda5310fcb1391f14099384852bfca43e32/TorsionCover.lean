import Q484.Refs25.TorsionBase
import Mathlib.Topology.KrullDimension

open TopologicalSpace

namespace Q484.Local

private theorem fw_nat_dimension {X : Type*} [TopologicalSpace X]
    (W : Set X) (d : ℕ) (hi : IsIrreducible W) (hd : topologicalKrullDim W ≤ d) :
    ∃ a : ℕ, topologicalKrullDim W = a ∧ a ≤ d := by
  obtain ⟨x, hx⟩ := hi.nonempty
  have hne : Nonempty (IrreducibleCloseds W) :=
    ⟨⟨closure ({⟨x, hx⟩} : Set W), isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hb : topologicalKrullDim W ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr hne
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hb
  rw [← hm, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hd
  have ht : m ≠ ⊤ := ne_of_lt (hd.trans_lt (ENat.coe_lt_top d))
  refine ⟨m.toNat, ?_, ?_⟩
  · rw [← hm, ← WithBot.coe_natCast, ENat.coe_toNat ht]
  · exact_mod_cast (show (m.toNat : ℕ∞) ≤ d by rw [ENat.coe_toNat ht]; exact hd)

/-- Finite closed irreducible cover with the exact dimension of each member.
    The indexing type can be empty. -/
theorem fw_components_of_noetherian {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (Y : Set X) (d : ℕ) (hc : IsClosed Y) (hd : topologicalKrullDim Y ≤ d) :
    ∃ (n : ℕ) (W : Fin n → Set X) (a : Fin n → ℕ),
      (∀ x, x ∈ Y ↔ ∃ i, x ∈ W i) ∧
      (∀ i, IsClosed (W i) ∧ IsIrreducible (W i) ∧ topologicalKrullDim (W i) = a i) ∧
      (∀ i, a i ≤ d) := by
  classical
  obtain ⟨S, hfin, hclosed, hirr, hcover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  letI := hfin.fintype
  let e := (Fintype.equivFin S).symm
  have hdim (i : Fin (Fintype.card S)) :
      ∃ a : ℕ, topologicalKrullDim (e i).val = a ∧ a ≤ d := by
    have hsub : (e i).val ⊆ Y := by
      rw [hcover]
      exact Set.subset_sUnion_of_mem (e i).property
    exact fw_nat_dimension _ d (hirr _ (e i).property)
      ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans hd)
  choose a ha using hdim
  refine ⟨Fintype.card S, fun i => (e i).val, a, ?_,
    fun i => ⟨hclosed _ (e i).property, hirr _ (e i).property, (ha i).1⟩,
    fun i => (ha i).2⟩
  intro x
  rw [hcover, Set.mem_sUnion]
  constructor
  · rintro ⟨W, hW, hx⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨W, hW⟩
    refine ⟨i, ?_⟩
    change x ∈ (e i).val
    rw [hi]
    exact hx
  · rintro ⟨i, hi⟩
    exact ⟨_, (e i).property, hi⟩

end Q484.Local
