import Mathlib

namespace Q484.Local
open Order TopologicalSpace Topology
open scoped Classical ENat
set_option maxHeartbeats 1600000

variable {X : Type*} [TopologicalSpace X]

private theorem n9PositiveHeight (v : IrreducibleCloseds X) (h : 0 < height v) :
    0 < topologicalKrullDim (v : Set X) := by
  obtain ⟨s,hs⟩ := not_isMin_iff.mp (height_pos.mp h)
  let V := (v : Set X)
  let S := (s : Set X)
  have sub : S ⊆ V := hs.le
  letI : IrreducibleSpace S := isIrreducible_iff_irreducibleSpace.mp s.isIrreducible
  letI : IrreducibleSpace V := isIrreducible_iff_irreducibleSpace.mp v.isIrreducible
  let D := (Subtype.val : V → X) ⁻¹' S
  have irr : IsIrreducible D := by
    have eq : Set.inclusion sub '' (Set.univ : Set S) = D := by
      ext x
      constructor
      · rintro ⟨y,_,rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x.val,hx⟩,Set.mem_univ _,Subtype.ext rfl⟩
    rw [← eq]
    exact (IrreducibleSpace.isIrreducible_univ S).image _
      (IsEmbedding.inclusion sub).continuous.continuousOn
  let a : IrreducibleCloseds V := ⟨D,irr,s.isClosed.preimage continuous_subtype_val⟩
  let b : IrreducibleCloseds V :=
    ⟨Set.univ,IrreducibleSpace.isIrreducible_univ V,isClosed_univ⟩
  by_contra! hn
  have le : a ≤ b := Set.subset_univ D
  have rev : b ≤ a := krullDim_nonpos_iff_forall_isMax.mp hn a le
  apply hs.not_ge
  intro x hx
  have revSub : (Set.univ : Set V) ⊆ D := rev
  exact revSub (Set.mem_univ (⟨x,hx⟩ : V))

private theorem n9TopComponent (pos : 0 < topologicalKrullDim X)
    (fin : topologicalKrullDim X < ⊤) (u : IrreducibleCloseds X)
    (high : topologicalKrullDim X ≤ (height u : WithBot ℕ∞)) :
    ∃ T ∈ irreducibleComponents X, 0 < topologicalKrullDim T ∧ T ⊆ (u : Set X) := by
  have hp : 0 < height u := WithBot.coe_lt_coe.mp (pos.trans_le high)
  obtain ⟨T,hT,hu⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (u : Set X) u.isIrreducible
  let v : IrreducibleCloseds X := ⟨T,hT.1,isClosed_of_mem_irreducibleComponents T hT⟩
  have uv : u ≤ v := hu
  have eq : u = v := by
    by_contra hn
    have hf : height u < ⊤ := WithBot.coe_lt_coe.mp ((height_le_krullDim u).trans_lt fin)
    have lt := height_strictMono (lt_of_le_of_ne uv hn) hf
    exact lt.not_ge (WithBot.coe_le_coe.mp ((height_le_krullDim v).trans high))
  refine ⟨T,hT,?_,eq.ge⟩
  change 0 < topologicalKrullDim (v : Set X)
  rw [← eq]
  exact n9PositiveHeight u hp

private theorem n9LongestHeight (pos : 0 < topologicalKrullDim X)
    (fin : topologicalKrullDim X < ⊤) :
    ∃ u : IrreducibleCloseds X, (height u : WithBot ℕ∞) = topologicalKrullDim X := by
  letI : FiniteDimensionalOrder (IrreducibleCloseds X) :=
    finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨(bot_le.trans_lt pos).ne',fin.ne⟩
  exact ⟨_,LTSeries.height_last_longestOf (α := IrreducibleCloseds X)⟩

theorem n9PositiveComponentDrop (g : ℕ) (dim : topologicalKrullDim X ≤ g)
    (W C : Set X) (_hw : IsClosed W) (hc : IsClosed C)
    (pos : 0 < topologicalKrullDim W) :
    (∃ T ∈ irreducibleComponents W, 0 < topologicalKrullDim T) ∧
    ((∀ T ∈ irreducibleComponents W, 0 < topologicalKrullDim T →
      ¬ T ⊆ (Subtype.val : W → X) ⁻¹' C) →
      topologicalKrullDim (W ∩ C : Set X) < topologicalKrullDim W) := by
  have fin : topologicalKrullDim W < ⊤ :=
    ((topologicalKrullDim_subspace_le X W).trans dim).trans_lt
      (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top g))
  constructor
  · obtain ⟨u,hu⟩ := n9LongestHeight pos fin
    obtain ⟨T,hT,hp,_⟩ := n9TopComponent pos fin u hu.ge
    exact ⟨T,hT,hp⟩
  intro avoid
  by_contra! high
  let f := Set.inclusion (Set.inter_subset_left : W ∩ C ⊆ W)
  have hf : IsInducing f := (IsEmbedding.inclusion _).isInducing
  obtain ⟨t,ht⟩ := n9LongestHeight (pos.trans_le high)
    (hf.topologicalKrullDim_le.trans_lt fin)
  let u := IrreducibleCloseds.map f hf.continuous t
  have ht' : height t ≤ height u := height_le_height_apply_of_strictMono _
    (IrreducibleCloseds.map_strictMono_of_isInducing hf) t
  obtain ⟨T,hT,hp,sub⟩ := n9TopComponent pos fin u
    ((high.trans ht.ge).trans (WithBot.coe_le_coe.mpr ht'))
  apply avoid T hT hp
  refine sub.trans ?_
  apply closure_minimal _ (hc.preimage continuous_subtype_val)
  rintro _ ⟨y,_,rfl⟩
  exact y.property.2

#print axioms n9PositiveComponentDrop
end Q484.Local
