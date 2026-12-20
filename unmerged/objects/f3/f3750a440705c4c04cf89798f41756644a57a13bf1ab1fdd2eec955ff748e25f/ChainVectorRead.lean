import Q484.SingleCrystal.ChainVectorReceive
import Q484.HeightFull.MarkedOrbitLift
import Q484.JointCrystal.CurveBoxChartDecode
import Q484.JointCrystal.ManyNodeFrameDoublePhysical
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (k : Fin E.degree) (R : I → E.points)

open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine
variable {F : Type} [Field F] [NumberField F] [Algebra K F]
    (c : K) {N : ℕ} [NeZero N]

theorem manyNodeVectorRead_of_affine [DecidableEq F] (W : WeierstrassCurve.Affine K)
    (φ : A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
    (r : ZMod N) (t : I) (Y : E.ambientPoints F) (u : A.pointsOver F) (b : F)
    (pr : E.project _ Y = u) (hu : u ≠ 0)
    (div : N • Y = r.val • restrictPoints E.total (fieldPointArrow K F) (R t))
    (read : ∀ hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      b = vectorAt E Y (sectionValueAt E e s 2 (E.project _ Y) hy) k / algebraMap K F c) :
    manyNodeVectorRead E e s k R c r t (gridAffineX W (φ u)) b := by
  subst u
  refine ⟨Y,div,?_⟩
  cases eq : φ (E.project _ Y) with
  | zero => exact (hu (inj (eq.trans (map_zero φ).symm))).elim
  | some x y h =>
    obtain ⟨hy,hxy⟩ := compat _ _ _ _ eq
    exact ⟨hy,by rw [hxy]; rfl,read hy⟩

theorem manyNodeVectorPure (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (u : killedBy N (A.pointsOver F)) :
    let Y := ((markedVectorBasis E e F β).symm (β u)).val
    E.project _ Y = u.val ∧ N • Y = 0 := by
  intro Y
  refine ⟨?_, ((markedVectorBasis E e F β).symm (β u)).property⟩
  apply congrArg Subtype.val (α := killedBy N (A.pointsOver F))
    (a₁ := torsionProjection N (E.project _) ((markedVectorBasis E e F β).symm (β u)))
  apply β.injective
  exact (markedVectorBasis E e F β).apply_symm_apply (β u)

theorem manyNodeVectorMarked [LinearOrder I] {Z A₀ A₁ : Type} [AddCommGroup Z] [AddCommGroup A₀]
    [AddCommGroup A₁] {d : ℕ} (P Q : Z) (hQ : N • Q = P)
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I)) (p : Z →+ (I → E.ambientPoints F))
    (hR : ∀ i, p P i = restrictPoints E.total (fieldPointArrow K F) (R i))
    (x : Fin d → ZMod N) (i : I) :
    let y := curveModelDecode N P Q hQ basis β₀ β₁ (x ∘ idx.symm)
    N • p (curveModelMarked N P y.1) i =
      (x (idx.symm .scalar)).val • restrictPoints E.total (fieldPointArrow K F) (R i) := by
  intro y
  let t := (columnSplit I N (x ∘ idx.symm)).1
  change (N • p (curveModelMarked N P ((markedCoordinates N P Q hQ).symm (t.1,basis.symm t.2)))) i = _
  rw [curveModelMarked_coordinates,← map_nsmul,smul_add,smul_comm N t.1.val,hQ,
    show N • (basis.symm t.2).val = 0 from (basis.symm t.2).property,add_zero,map_nsmul]
  exact congrArg (fun z => t.1.val • z) (hR i)

#print axioms manyNodeVectorRead_of_affine
#print axioms manyNodeVectorPure
#print axioms manyNodeVectorMarked
end Q484.JointCrystal
