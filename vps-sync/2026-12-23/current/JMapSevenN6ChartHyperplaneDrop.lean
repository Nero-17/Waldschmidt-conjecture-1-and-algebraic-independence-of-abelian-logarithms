import Mathlib
namespace Q484.N6SectionChoice
open Order TopologicalSpace Topology
open scoped Classical ENat
variable {X : Type*} [TopologicalSpace X]

noncomputable def cutHeight (Z : Set X) : ℕ :=
  if Z.Nonempty then (WithBot.unbotD 0 (topologicalKrullDim Z)).toNat + 1 else 0

theorem cutHeight_empty : cutHeight (∅ : Set X) = 0 := by simp [cutHeight]

theorem cutHeight_positive (Z : Set X) (hz : Z.Nonempty) : 0 < cutHeight Z := by
  simp [cutHeight,hz]

private theorem cutFinite (Z : Set X) (hz : Z.Nonempty) (g : ℕ)
    (dim : topologicalKrullDim X ≤ g) :
    FiniteDimensionalOrder (IrreducibleCloseds Z) := by
  obtain ⟨x,hx⟩ := hz
  apply finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
  refine ⟨krullDim_ne_bot_iff.mpr ⟨⟨closure {(⟨x,hx⟩ : Z)},
    isIrreducible_singleton.closure,isClosed_closure⟩⟩,?_⟩
  exact ((topologicalKrullDim_subspace_le X Z).trans dim).trans_lt
    (show (g : WithBot ℕ∞) < ⊤ by exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top g)) |>.ne

private theorem cutLength (Z : Set X) (hz : Z.Nonempty)
    [FiniteDimensionalOrder (IrreducibleCloseds Z)] :
    cutHeight Z = (LTSeries.longestOf (IrreducibleCloseds Z)).length + 1 := by
  rw [cutHeight,if_pos hz,topologicalKrullDim,krullDim_eq_length_of_finiteDimensionalOrder]
  simp

private theorem cutBound {Y : Type*} [TopologicalSpace Y]
    [FiniteDimensionalOrder (IrreducibleCloseds Y)] (f : Y → X) (hf : IsInducing f)
    (C : Set X) (hc : IsClosed C) (inside : ∀ y, f y ∈ C)
    (avoid : ∀ T ∈ irreducibleComponents X, ¬ T ⊆ C)
    (g : ℕ) (dim : topologicalKrullDim X ≤ g) :
    (LTSeries.longestOf (IrreducibleCloseds Y)).length + 1 ≤ g := by
  let t := (LTSeries.longestOf (IrreducibleCloseds Y)).last
  let u := IrreducibleCloseds.map f hf.continuous t
  obtain ⟨T,hT,hu⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (u : Set X) u.isIrreducible
  let v : IrreducibleCloseds X := ⟨T,hT.1,isClosed_of_mem_irreducibleComponents T hT⟩
  have sub : (u : Set X) ⊆ C := by
    apply closure_minimal _ hc
    rintro _ ⟨y,_,rfl⟩
    exact inside y
  have hlt : u < v := lt_of_le_not_ge hu (fun h => avoid T hT (Set.Subset.trans h sub))
  have ht : height t ≤ height u := height_le_height_apply_of_strictMono _
    (IrreducibleCloseds.map_strictMono_of_isInducing hf) t
  have hv : height v ≤ (g : ℕ∞) := WithBot.coe_le_coe.mp ((height_le_krullDim v).trans dim)
  have he : height t = ((LTSeries.longestOf (IrreducibleCloseds Y)).length : ℕ∞) := by
    apply WithBot.coe_injective
    exact (LTSeries.height_last_longestOf (α := IrreducibleCloseds Y)).trans
      krullDim_eq_length_of_finiteDimensionalOrder
  have h := (add_le_add ht (le_refl (1 : ℕ∞))).trans ((height_add_one_le hlt).trans hv)
  rw [he] at h
  exact_mod_cast h

theorem n6ChartHyperplaneDrop (g : ℕ) (dim : topologicalKrullDim X ≤ g)
    (Z C : Set X) (hz : Z.Nonempty) (hc : IsClosed C)
    (avoid : ∀ T ∈ irreducibleComponents Z, ¬ T ⊆ (Subtype.val : Z → X) ⁻¹' C) :
    cutHeight (Z ∩ C) < cutHeight Z := by
  by_cases hn : (Z ∩ C).Nonempty
  · letI := cutFinite Z hz g dim
    letI := cutFinite (Z ∩ C) hn g dim
    rw [cutLength _ hn,cutLength _ hz]
    apply Nat.lt_succ_of_le
    exact cutBound (Set.inclusion (Set.inter_subset_left : Z ∩ C ⊆ Z))
      (IsEmbedding.inclusion _).isInducing _ (hc.preimage continuous_subtype_val)
      (fun y => y.property.2) avoid _ (le_of_eq krullDim_eq_length_of_finiteDimensionalOrder)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,cutHeight_empty]
    exact cutHeight_positive Z hz

theorem n6ChartInitialHeight [IrreducibleSpace X] (g : ℕ) (dim : topologicalKrullDim X ≤ g)
    (C : Set X) (hc : IsClosed C) (proper : ∃ x, x ∉ C) :
    cutHeight C ≤ g ∧ (g = 0 → C = ∅) := by
  have h : cutHeight C ≤ g := by
    by_cases hn : C.Nonempty
    · letI := cutFinite C hn g dim
      rw [cutLength _ hn]
      refine cutBound (Subtype.val : C → X) IsInducing.subtypeVal C hc
        (fun y => y.property) ?_ g dim
      intro T hT
      rw [irreducibleComponents_eq_singleton,Set.mem_singleton_iff] at hT
      obtain ⟨x,hx⟩ := proper
      exact fun hs => hx (hs (by rw [hT]; trivial))
    · simp [cutHeight,hn]
  refine ⟨h,fun hg => Set.not_nonempty_iff_eq_empty.mp fun hn => ?_⟩
  exact (cutHeight_positive C hn).not_ge (h.trans_eq hg)

end Q484.N6SectionChoice
