import Q484.Height.BernardiShrink
namespace Q484.Height
open Topology

theorem u13Local {E G I F : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [AddCommGroup G] [Field F] (loc : G →+ E) (P : I → G)
    (l : I → F × F) (g : I → I → F) (χ : I → F)
    (V : Set E) (hV : V ∈ 𝓝 (0 : E)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m →
      (∀ i, loc (m • P i) ∈ V) ∧
      ∀ (x : F) (v : I → F × F) (Z : I → I → F) (i j : I),
        let shift := (m : F) * x
        (v i - shift • l i) + shift • l i = v i ∧
        (Z i j - χ j * (v i).1 + (l j).1 * (v i).2 - shift * g i j) +
          shift * g i j = Z i j - χ j * (v i).1 + (l j).1 * (v i).2 := by
  obtain ⟨U,hu,hs⟩ := bernardi_shrink hV
  let H : OpenAddSubgroup E := ⟨U,hu⟩
  haveI : DiscreteTopology (E ⧸ H.toAddSubgroup) := QuotientAddGroup.discreteTopology_iff.mpr hu
  haveI : Finite (E ⧸ H.toAddSubgroup) := finite_of_compact_of_discrete
  haveI : H.toAddSubgroup.FiniteIndex := H.toAddSubgroup.finiteIndex_of_finite_quotient
  refine ⟨H.toAddSubgroup.index,H.toAddSubgroup.index_pos,?_⟩
  rintro m ⟨k,rfl⟩
  constructor
  · intro i
    rw [map_nsmul, mul_smul]
    exact hs (H.toAddSubgroup.nsmul_index_mem (k • loc (P i)))
  · intro x v Z i j shift
    exact ⟨sub_add_cancel _ _,sub_add_cancel _ _⟩
#print axioms u13Local
end Q484.Height
