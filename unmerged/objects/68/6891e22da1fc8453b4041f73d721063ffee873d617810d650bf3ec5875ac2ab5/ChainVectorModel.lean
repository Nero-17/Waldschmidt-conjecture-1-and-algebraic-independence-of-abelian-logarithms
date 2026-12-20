import Q484.SingleCrystal.ChainVectorRead
import Q484.JointCrystal.ManyNodeFrameDouble
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine
noncomputable section
variable {K : Type} [Field K] [NumberField K]
structure ManyNodeVectorModel (K : Type) [Field K] [NumberField K] where
  A : AbelianVariety K
  E : VectorExtension A
  e : A.variety.left ⟶ space (Fin 3) K
  closed : IsClosedImmersion e
  he : e ≫ projection (Fin 3) K = A.variety.hom
  s : ∀ i, standardObject A e i ⟶ E.total
  hs : ∀ i, s i ≫ E.projection = standardMap A e i
  k : Fin E.degree
  c : K
  hc : c ≠ 0
  coeff : Fin 5 → K
  model : VectorAffineModel e coeff
attribute [instance] ManyNodeVectorModel.closed
namespace ManyNodeVectorModel
variable (M : ManyNodeVectorModel K) {F : Type} [Field F] [NumberField F] [Algebra K F]
  {N : ℕ} [NeZero N]

def value (Y : M.E.ambientPoints F) : F :=
  if hy : (M.E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2 then
    vectorAt M.E Y (sectionValueAt M.E M.e M.s 2 (M.E.project _ Y) hy) M.k / algebraMap K F M.c
  else 0

def pure (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N) (u : M.A.pointsOver F) :
    M.E.ambientPoints F :=
  if h : N • u = 0 then ((markedVectorBasis M.E M.e F β).symm (β ⟨u,h⟩)).val else 0

def reads (R : M.E.points) (r : ZMod N) (x b : F) : Prop :=
  manyNodeVectorRead M.E M.e M.s M.k (fun _ : Unit => R) M.c r () x b

variable [DecidableEq F] (W : WeierstrassCurve.Affine K)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
include inj compat in
theorem reads_value (R : M.E.points) (r : ZMod N) (Y : M.E.ambientPoints F)
    (u : M.A.pointsOver F) (pr : M.E.project _ Y = u) (hu : u ≠ 0)
    (div : N • Y = r.val • restrictPoints M.E.total (fieldPointArrow K F) R) :
    M.reads R r (gridAffineX W (φ u)) (M.value Y) := by
  apply manyNodeVectorRead_of_affine M.E M.e M.s M.k (fun _ : Unit => R) M.c W φ inj compat
    r () Y u _ pr hu div
  intro hy
  simp only [value,dif_pos hy]

include inj compat in
theorem reads_pure (r : ZMod N) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (u : killedBy N (M.A.pointsOver F)) (hu : u.val ≠ 0) :
    M.reads 0 r (gridAffineX W (φ u.val)) (M.value (M.pure β u.val)) := by
  unfold pure
  rw [dif_pos (show N • u.val = 0 from u.property)]
  obtain ⟨pr,kill⟩ := manyNodeVectorPure M.E M.e β u
  exact M.reads_value W φ inj compat 0 r _ u.val pr hu (by rw [map_zero,smul_zero]; exact kill)

#print axioms reads_value
#print axioms reads_pure
end ManyNodeVectorModel
end
end Q484.JointCrystal
