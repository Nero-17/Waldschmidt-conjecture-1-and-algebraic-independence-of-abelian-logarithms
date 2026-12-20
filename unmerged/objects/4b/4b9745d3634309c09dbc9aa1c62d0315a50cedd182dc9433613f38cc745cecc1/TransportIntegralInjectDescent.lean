import Q484.CrystalFull.TransportIntegralInjectRange
namespace Q484.Crystal
variable {R M : Type*} [CommRing R] [CommRing M] [Algebra R M]
theorem transport_integral_adjoin_one {S : Set M} {z : M} (hz : z ∈ Algebra.adjoin R S) :
    ∃ s : Finset R, ∀ O : Subring R, (∀ a ∈ s, a ∈ O) → z ∈ Algebra.adjoin O S := by
  classical
  induction hz using Algebra.adjoin_induction with
  | mem a ha => exact ⟨∅,fun _ _ => Algebra.subset_adjoin ha⟩
  | algebraMap a =>
    refine ⟨{a},fun O ho => ?_⟩
    exact (Algebra.adjoin O S).algebraMap_mem (⟨a,ho a (by simp)⟩ : O)
  | add a b _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s ∪ t,fun O ho => (Algebra.adjoin O S).add_mem
      (hs O fun a h => ho a (Finset.mem_union_left _ h))
      (ht O fun a h => ho a (Finset.mem_union_right _ h))⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s ∪ t,fun O ho => (Algebra.adjoin O S).mul_mem
      (hs O fun a h => ho a (Finset.mem_union_left _ h))
      (ht O fun a h => ho a (Finset.mem_union_right _ h))⟩

theorem transport_integral_adjoin_finite {S : Set M} (Z : Finset M)
    (hz : ∀ z ∈ Z, z ∈ Algebra.adjoin R S) :
    ∃ s : Finset R, ∀ O : Subring R, (∀ a ∈ s, a ∈ O) → ∀ z ∈ Z, z ∈ Algebra.adjoin O S := by
  classical
  choose s hs using fun z : ↥Z => transport_integral_adjoin_one (hz z z.property)
  refine ⟨Finset.univ.biUnion s,fun O ho z h => hs ⟨z,h⟩ O ?_⟩
  exact fun a ha => ho a (Finset.mem_biUnion.mpr ⟨⟨z,h⟩,Finset.mem_univ _,ha⟩)
#print axioms transport_integral_adjoin_finite

theorem transport_integral_adjoin_family {ι : Type*} [Fintype ι]
    (S : ι → Set M) (Z : ι → Finset M)
    (hz : ∀ i, ∀ z ∈ Z i, z ∈ Algebra.adjoin R (S i)) :
    ∃ s : Finset R, ∀ O : Subring R, (∀ a ∈ s, a ∈ O) →
      ∀ i, ∀ z ∈ Z i, z ∈ Algebra.adjoin O (S i) := by
  classical
  choose s hs using fun i => transport_integral_adjoin_finite (Z i) (hz i)
  refine ⟨Finset.univ.biUnion s,fun O ho i => hs i O ?_⟩
  exact fun a ha => ho a (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)
#print axioms transport_integral_adjoin_family
end Q484.Crystal
