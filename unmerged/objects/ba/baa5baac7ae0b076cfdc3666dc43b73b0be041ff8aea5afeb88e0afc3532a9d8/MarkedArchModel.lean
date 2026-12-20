import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedArchZeta
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
variable {K : I → Type} [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
variable [∀ i, Fintype (K i)]
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData

open Filter Topology
noncomputable section
variable {c g₂ : L}
def markedArchModel (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    (P : ∀ i, K i → A.points) (hn : ∀ i j, (2:ℕ) • P i j ≠ 0)
    (C D : ∀ i, Labels K i → L) :
    MarkedArchModel K (A.pointsOver ℂ) (E.ambientPoints ℂ) where
  projC := data.projC
  Λ := data.Λ
  quasi := data.quasi
  P := data.periods
  eq := data.eq
  onto := data.onto
  exactness := data.exactness
  S := data.S
  U := data.U₀
  h := data.h
  hU := data.hU
  hz z := (data.hz z).mp
  w i j := (data.onto (restrictPoints A.variety (fieldPointArrow L ℂ) (marks P i j))).choose
  z₀ i := match i with
    | .inl a => fun _ => (data.onto (restrictPoints A.variety (fieldPointArrow L ℂ)
      (E.project _ (R a)))).choose
    | .inr _ => fun j => Empty.elim j
  c i j := algebraMap L ℂ (C i j)
  s i j := algebraMap L ℂ (D i j)
  hw := by
    intro i j h
    have he := (data.hz _).mp h
    rw [Exists.choose_spec (data.onto _)] at he
    have ht := fieldPoints_injective L ℂ A.variety (he.trans (map_zero _).symm)
    cases i with
    | inr p => exact Empty.elim j
    | inl a =>
      change P a j = 0 at ht
      exact hn a j (by rw [ht,smul_zero])
  expV := data.expV
  sec := vectorLocalAtZero E e s
  inc := vectorPairMap E (algebraMap L ℂ) (fun _ => c)
  ζ := data.ζ
  ch := data.ch
  vertical := data.vertical
  periodV := data.periodV
  proj := data.proj
  Z₀ := Sum.elim (fun i => (data.lift (restrictPoints E.total (fieldPointArrow L ℂ) (R i))).choose.1)
    (fun _ => 0)
  T₀ := Sum.elim (fun i => (data.lift (restrictPoints E.total (fieldPointArrow L ℂ) (R i))).choose.2)
    (fun _ => 0)
  reg p hp := (data.disc.dz p trivial (mt (data.hz p).mp hp)).continuousAt
  pole p hp := markedArchZeta data.disc data.h p ((data.hz p).mpr hp)
#print axioms markedArchModel
end
end Q484.HeightFull

