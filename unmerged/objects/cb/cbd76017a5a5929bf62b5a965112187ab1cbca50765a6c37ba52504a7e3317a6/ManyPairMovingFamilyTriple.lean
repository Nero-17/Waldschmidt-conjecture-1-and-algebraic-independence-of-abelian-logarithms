import Q484.JointCrystal.ManyPairVectorFamily
import Q484.JointCrystal.ManyPairMovingGridTriple
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Q484.Height.SigmaPeriods Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
variable {K F L k R : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [Field L] [CharZero L] [Field k] [DecidableEq k] [CommRing R]
    {N : ℕ} [NeZero N]
theorem manyPairMovingFamilyTriple [Algebra K L] {S Y : Type}
    (M : Option S → ManyNodeVectorModel K)
    (W : Option S → WeierstrassCurve.Affine K) [∀ i, (W i).IsElliptic]
    (data : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c ((W i).c₄/12))
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (deg : ∀ i, (M i).E.degree = 1) (τ : F →ₐ[K] ℂ)
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (σ : F →ₐ[K] L)
    (D : Option S → WeierstrassCurve k)
    (v : ∀ i, killedBy N ((W i).baseChange L).Point ≃+ killedBy N (D i).toAffine.Point)
    (card : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2)
    (B : ∀ i, (D i).toAffine.Point → L) (law : ∀ i, JetModelSlopeLaw (D i) ((W i).baseChange L) (v i) (B i))
    (q : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (P : Y → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (y : Y) (ok : manyPairValid P y)
    (j : Option S × Fin 2) (T : (D j.1).toAffine.Point)
    (ht : T = (v j.1 (torsionProjection N (Point.map (W' := W j.1) σ)
      (torsionProjection N (entry75ShortBaseChange (W j.1) F).symm.toAddMonoidHom
        (P y j.1 j.2)))).val) :
    let a := manyPairValues P (manyPairVectorFamily M (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) β q P) y
    let E := (W j.1).baseChange L
    let A := jetLabelPoint (v j.1) T
    σ (a.W j) = affineCoords E A false + E.b₂/12 ∧
    σ (a.W' j) = 2*affineCoords E A true + E.a₁ * affineCoords E A false + E.a₃ ∧
    σ (a.B j) = B j.1 T := by
  exact manyPairMovingGridTriple M W data φ inj compat deg τ β σ D v card B law
    (fun z i j => q i (P z i j)) P (fun z i j => hq i (P z i j)) y ok j T ht
#print axioms manyPairMovingFamilyTriple
end
end Q484.JointCrystal.ManyNodeVectorModel
