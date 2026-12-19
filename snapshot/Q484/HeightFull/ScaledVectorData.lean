import Q484.HeightFull.MarkedCoordinateData
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
noncomputable section
variable {L F I R : Type} [Field L] [Field F] [Algebra L F]
  {J : I → Type}
  {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap L F))
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))
local notation "Idx" => I ⊕ (Bool × Fin 2)
variable (D : MarkedProjectionData G B F J)

def ScaledVectorData (v : R → Src → (Bool → Fin 2 → Tgt) → Idx → F) : Prop :=
  ∃ (c : L) (_ : c ≠ 0) (w : R → Src → (Bool → Fin 2 → Tgt) → Idx → F),
    D.VectorData w ∧ ∀ r z Y, Good (D.base z) D.marks → (∀ s i, Y s i ≠ 0) →
      ∀ i, v r z Y i = w r z Y i / algebraMap L F c

theorem scaled_vector_map [DecidableEq F] (v : R → Src → (Bool → Fin 2 → Tgt) → Idx → F)
    (hv : D.ScaledVectorData v) :
    ∀ (g : F ≃ₐ[L] F) r z Y, Good (D.base z) D.marks → (∀ s i, Y s i ≠ 0) →
      ∀ i, g (v r z Y i) = v r (g • z) (fun s i => g • Y s i) i := by
  obtain ⟨c,_,w,hw,eq⟩ := hv
  intro g r z Y hz hy i
  have ha : Good (D.base (g • z)) D.marks := by
    intro j
    rw [← D.base_map]
    refine ⟨fun e => (hz j).1 (MulAction.injective g (e.trans (smul_zero g).symm)),?_⟩
    intro l
    have h := D.marks_map g j l
    exact ⟨fun e => ((hz j).2 l).1 (MulAction.injective g (e.trans h.symm)),
      fun e => ((hz j).2 l).2 (MulAction.injective g (e.trans (by exact ((smul_neg g _).trans (congrArg Neg.neg h)).symm)))⟩
  have hb : ∀ s k, g • Y s k ≠ 0 :=
    fun s k e => hy s k (MulAction.injective g (e.trans (smul_zero g).symm))
  rw [eq r z Y hz hy i,map_div₀,g.commutes,D.vector_map w hw g r z Y hz hy i,
    eq r _ _ ha hb i]

#print axioms scaled_vector_map
end
end Q484.Height.MarkedProjectionData
