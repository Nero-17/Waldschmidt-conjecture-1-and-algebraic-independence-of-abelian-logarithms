import Q484.JointCrystal.ManyPairAxisResult
import Q484.JointCrystal.ManyPairMovingFamilyTriple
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
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S)
theorem manyPairAxisFamilyResult
    {L F K : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [NumberField F]
    [Algebra L F] [NormedField K] [CharZero K] [Algebra L K]
    {k : Type} [Field k] [DecidableEq k] (D : Option S → WeierstrassCurve k)
    (W W' : Option S → WeierstrassCurve.Affine L) [∀ i, (W i).IsElliptic] [∀ i, (W' i).IsElliptic]
    (σ : F →ₐ[L] K) {N : ℕ} [NeZero N]
    (v : ∀ i, killedBy N ((W i).baseChange K).Point ≃+ killedBy N (D i).toAffine.Point)
    (v' : ∀ i, killedBy N ((W' i).baseChange K).Point ≃+ killedBy N (D i).toAffine.Point)
    (card : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2)
    (β : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (β' : ∀ i, killedBy N ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F).Point ≃+ ZMod N × ZMod N)
    (P : (Fin d → ZMod N) → ManyNodePoints (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) F N)
    (P' : (Fin d → ZMod N) → ManyNodePoints (fun i => markedShort ((W' i).c₄/12) ((W' i).c₆/216)) F N)
    (hp : ∀ y i j, (β i).symm (manyPairAxisCol h N y i j) = P y i j)
    (hp' : ∀ y i j, (β' i).symm (manyPairAxisCol h N y i j) = P' y i j)

    (B B' : ∀ i, (D i).toAffine.Point → K)
    (τ : F →ₐ[L] ℂ)
    (M₁ : Option S → ManyNodeVectorModel L)
    (data₁ : ∀ i, MarkedArchClassical (M₁ i).E (M₁ i).e (M₁ i).s (M₁ i).c ((W i).c₄/12))
    (φ₁ : ∀ i, (M₁ i).A.pointsOver F →+ Point ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F))
    (inj₁ : ∀ i, Function.Injective (φ₁ i))
    (compat₁ : ∀ i z x y h, φ₁ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M₁ i).e ⁻¹ᵁ U L 2, pivotRatios (M₁ i).e 2 z hy = ![x,y,1])
    (deg₁ : ∀ i, (M₁ i).E.degree = 1) 
    (β₁ : ∀ i, killedBy N ((M₁ i).A.pointsOver F) ≃+ ZMod N × ZMod N)
(law₁ : ∀ i, JetModelSlopeLaw (D i) ((W i).baseChange K) (v i) (B i))
    (q₁ : ∀ i, killedBy N ((markedShort ((W i).c₄/12) ((W i).c₆/216)).baseChange F).Point → killedBy N ((M₁ i).A.pointsOver F))
    (hq₁ : ∀ i p, φ₁ i (q₁ i p).val = p.val)
    (M₀ : Option S → ManyNodeVectorModel L)
    (data₀ : ∀ i, MarkedArchClassical (M₀ i).E (M₀ i).e (M₀ i).s (M₀ i).c ((W' i).c₄/12))
    (φ₀ : ∀ i, (M₀ i).A.pointsOver F →+ Point ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F))
    (inj₀ : ∀ i, Function.Injective (φ₀ i))
    (compat₀ : ∀ i z x y h, φ₀ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M₀ i).e ⁻¹ᵁ U L 2, pivotRatios (M₀ i).e 2 z hy = ![x,y,1])
    (deg₀ : ∀ i, (M₀ i).E.degree = 1) 
    (β₀ : ∀ i, killedBy N ((M₀ i).A.pointsOver F) ≃+ ZMod N × ZMod N)
(law₀ : ∀ i, JetModelSlopeLaw (D i) ((W' i).baseChange K) (v' i) (B' i))
    (q₀ : ∀ i, killedBy N ((markedShort ((W' i).c₄/12) ((W' i).c₆/216)).baseChange F).Point → killedBy N ((M₀ i).A.pointsOver F))
    (hq₀ : ∀ i p, φ₀ i (q₀ i p).val = p.val)
    (out : Values (F:=F) (fun _ : Option S × Fin 2 => Empty) →
      Values (F:=F) (fun _ : Option S × Fin 2 => Empty) → Prop)
    (finish :
      let E₀ := fun i => (W' i).baseChange K
      let E₁ := fun i => (W i).baseChange K
    ∀ (a a₁v : Values (F:=F) (fun _ : Option S × Fin 2 => Empty)) (_ : a.X = 0) (_ : a₁v.X = 0)
      (T : ∀ j : Option S × Fin 2, (D j.1).toAffine.Point)
      (_ : ∀ j, N • T j = 0) (_ : ∀ j, T j ≠ 0),
    (∀ j : Option S × Fin 2, let P := jetLabelPoint (v' j.1) (T j)
                           let Q := jetLabelPoint (v j.1) (T j)
                           σ (a.W j) = affineCoords (E₀ j.1) P false + (E₀ j.1).b₂/12 ∧
                           σ (a.W' j) = 2*affineCoords (E₀ j.1) P true + (E₀ j.1).a₁ * affineCoords (E₀ j.1) P false + (E₀ j.1).a₃ ∧
                           σ (a.B j) = B' j.1 (T j) ∧
                           σ (a₁v.W j) = affineCoords (E₁ j.1) Q false + (E₁ j.1).b₂/12 ∧
                           σ (a₁v.W' j) = 2*affineCoords (E₁ j.1) Q true + (E₁ j.1).a₁ * affineCoords (E₁ j.1) Q false + (E₁ j.1).a₃ ∧
                           σ (a₁v.B j) = B j.1 (T j)) →
      out a a₁v) :
    let av := manyPairValues P (manyPairVectorFamily M₁ (fun i => markedShort ((W i).c₄/12) ((W i).c₆/216)) β₁ q₁ P)
    let a'v := manyPairValues P' (manyPairVectorFamily M₀ (fun i => markedShort ((W' i).c₄/12) ((W' i).c₆/216)) β₀ q₀ P')
    ∃ t r : ∀ i, (ZMod N × ZMod N) ≃+ killedBy N (D i).toAffine.Point,
    let shift := manyPairAxisPerm h N t r
    ∀ y,
      (manyPairValid P (shift.symm y).toAdd ↔ manyPairValid P' y.toAdd) ∧
      (manyPairValid P' y.toAdd → out (a'v y.toAdd) (av (shift.symm y).toAdd)) := by
  intro av a'v
  exact manyPairAxisResult h D W W' σ v v' card β β' P P' hp hp' B B' av a'v
    (manyPairMovingFamilyTriple M₁ W data₁ φ₁ inj₁ compat₁ deg₁ τ β₁ σ D v card B law₁ q₁ P hq₁)
    (manyPairMovingFamilyTriple M₀ W' data₀ φ₀ inj₀ compat₀ deg₀ τ β₀ σ D v' card B' law₀ q₀ P' hq₀)
    (fun _ => rfl) (fun _ => rfl) out finish
#print axioms manyPairAxisFamilyResult
end
end Q484.JointCrystal.ManyNodeVectorModel
