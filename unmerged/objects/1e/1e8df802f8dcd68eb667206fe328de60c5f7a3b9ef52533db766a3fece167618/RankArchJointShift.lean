import Q484.Geometry.Bost
import Q484.HeightFull.MarkedArchClassical
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A}

theorem rankArchKernelChange (E : VectorExtension A) (c b : L) :
    restrictPoints E.total (fieldPointArrow L ℂ) (E.kernelPoint (fun _ => c*b)) =
      vectorPairMap E (algebraMap L ℂ) (fun _ => c) (algebraMap L ℂ b) := by
  unfold VectorExtension.kernelPoint
  rw [E.natural]
  apply congrArg (E.kernel (Over.mk (fieldSpecMap L ℂ)))
  funext i
  change (fieldSpecMap L ℂ).appTop ((Scheme.ΓSpecIso (.of L)).inv (c*b)) =
    (Scheme.ΓSpecIso (.of ℂ)).inv (algebraMap L ℂ c * algebraMap L ℂ b)
  rw [← map_mul]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L ℂ))).symm (c*b)

theorem rankArchJointShiftAt [NumberField L]
    {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total}
    {c g₂ : L} (data : MarkedArchClassical E e s c g₂)
    (R : E.points) (z : ℂ) (b : L) (hn : data.projC z ≠ 0)
    (hR : restrictPoints E.total (fieldPointArrow L ℂ) R = data.expV (z,data.ζ z)) :
    E.project _ (R + E.kernelPoint (fun _ => c*b)) = E.project _ R ∧
    restrictPoints E.total (fieldPointArrow L ℂ) (R + E.kernelPoint (fun _ => c*b)) =
      data.expV (z,data.ζ z + algebraMap L ℂ b) := by
  constructor
  · have h : E.project _ (E.kernelPoint (fun _ => c*b)) = 0 :=
      (E.exactness _ _).mpr ⟨fun _ => (Scheme.ΓSpecIso (.of L)).inv (c*b),rfl⟩
    rw [map_add,h,add_zero]
  · have h := data.ch z 0 hn
    rw [zero_add,map_zero,add_zero] at h
    rw [map_add,hR,rankArchKernelChange,h,add_comm (data.ζ z),data.ch _ _ hn]


theorem rankArchJointShift [NumberField L]
    {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total}
    {c g₂ : L} (data : MarkedArchClassical E e s c g₂)
    (z : ℂ) (R : E.points)
    (hlog : restrictPoints E.total (fieldPointArrow L ℂ) R = data.expV (z,data.ζ z))
    (b : L) :
    ∃ R' : E.points, E.project _ R' = E.project _ R ∧
      restrictPoints E.total (fieldPointArrow L ℂ) R' = data.expV (z,data.ζ z + algebraMap L ℂ b) :=
  by
  have hex : ∃ w : ℂ, data.projC w ≠ 0 := by
    by_contra! h
    have eq : Set.range data.Λ = Set.univ :=
      Set.eq_univ_of_forall fun w => (data.exactness w).mp (h w)
    have hc := Set.countable_range data.Λ
    rw [eq] at hc
    haveI : Countable ℂ := Set.countable_univ_iff.mp hc
    exact not_countable (α := ℝ) (Function.Injective.countable Complex.ofReal_injective)
  obtain ⟨w,hw⟩ := hex
  have hv : data.expV (0,algebraMap L ℂ b) =
      vectorPairMap E (algebraMap L ℂ) (fun _ => c) (algebraMap L ℂ b) := by
    have h := data.ch w 0 hw
    rw [zero_add,map_zero,add_zero] at h
    apply add_left_cancel (a := data.expV (w,data.ζ w))
    rw [← map_add,show (w,data.ζ w) + (0,algebraMap L ℂ b) =
      (w,algebraMap L ℂ b + data.ζ w) by ext <;> simp [add_comm],data.ch _ _ hw,h]
  refine ⟨R + E.kernelPoint (fun _ => c*b),?_,?_⟩
  · have he : E.project _ (E.kernelPoint (fun _ => c*b)) = 0 :=
      (E.exactness _ _).mpr ⟨fun _ => (Scheme.ΓSpecIso (.of L)).inv (c*b),rfl⟩
    rw [map_add,he,add_zero]
  · rw [map_add,hlog,rankArchKernelChange,← hv,← map_add]
    simp

#print axioms rankArchJointShift
end Q484.Height


