import Q484.JointCrystal.ManyPairGrid
import Q484.JointCrystal.ManyPairMovingTriple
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
theorem manyPairMovingGridTriple [Algebra K L] {S Y : Type}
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
    (Q : Y → ∀ i : Option S, Fin 2 → killedBy N ((M i).A.pointsOver F))
    (P : Y → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (hq : ∀ y i j, φ i (Q y i j).val = (P y i j).val)
    (y : Y) (ok : manyPairValid P y)
    (j : Option S × Fin 2) (T : (D j.1).toAffine.Point)
    (ht : T = (v j.1 (torsionProjection N (Point.map (W' := W j.1) σ)
      (torsionProjection N (entry75ShortBaseChange (W j.1) F).symm.toAddMonoidHom
        (P y j.1 j.2)))).val) :
    let a := manyPairValues P (fun z i => (M i.1).value ((M i.1).pure (β i.1) (Q z i.1 i.2).val)) y
    let E := (W j.1).baseChange L
    let A := jetLabelPoint (v j.1) T
    σ (a.W j) = affineCoords E A false + E.b₂/12 ∧
    σ (a.W' j) = 2*affineCoords E A true + E.a₁ * affineCoords E A false + E.a₃ ∧
    σ (a.B j) = B j.1 T := by
  subst T
  have nq : φ j.1 (Q y j.1 j.2).val ≠ 0 := (hq y j.1 j.2).symm ▸ ok j.1 j.2
  have h := (M j.1).manyPairMovingTriple (W j.1) (data j.1) (φ j.1) (inj j.1) (compat j.1)
    (deg j.1) τ (β j.1) σ (D j.1) (v j.1) (card j.1) (B j.1) (law j.1) (Q y j.1 j.2) nq
  have eq : torsionProjection N (φ j.1) (Q y j.1 j.2) = P y j.1 j.2 := Subtype.ext (hq y j.1 j.2)
  dsimp only at h
  rw [eq,hq] at h
  exact h
#print axioms manyPairMovingGridTriple
end
end Q484.JointCrystal.ManyNodeVectorModel
