import Q484.HeightFull.ActualPolarPeriodEndN7
import Q484.HeightFull.N6FamilyActual
open NumberField Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 13000000
set_option Elab.async false
variable {K : Type} [Field K] [Algebra K ℂ] {curve : AbelianVariety K}
    (emb : curve.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : curve.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : curve.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i hi j)

open Q484.HeightGrid Q484.Crystal Q484.Division
open scoped Classical
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed Q484.JointCrystal Q484.Signed.Direct Matrix MvPolynomial MarkedArchClassical
attribute [local instance] sectionAlgebra
attribute [local instance] ActionJinModel.group ActionJinModel.comm
include rep in
theorem h23Period [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)


    (a : K) (image : Set.range emb = ↑(vectorCubicSet a b))
    [NumberField K]
    (W : WeierstrassCurve.Affine K)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    [((W.baseChange K).baseChange ℂ).toProjective.IsElliptic]
    (data : VectorArchInput (A:=curve) emb W) (hfour : (markedShort g₂ g₃).a₄ = algebraMap K ℂ a)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (src : VectorExtension (actualBostGeomBaseN7 curve L)) (hs : src.degree = 1)
    (q : ∀ F : VectorExtension curve, ActualBostGeometricArrowN7 src F)
    (unique : ∀ F (g : ActualBostGeometricArrowN7 src F), g = q F)
    (c₂ c₃ : K) [(markedShort c₂ c₃).IsElliptic]
    (jin : ActionJinModel (markedShort c₂ c₃).a₄ (markedShort c₂ c₃).a₆)
    (formula : (∀ archEmb : K →+* ℂ, letI := archEmb.toAlgebra; letI := vectorArchShortElliptic c₂ c₃ archEmb
    ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
      ∀ P Q R : ellipticTriple (((markedShort c₂ c₃).baseChange K).baseChange ℂ).toProjective,
        Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
        vectorCubicCases ((((markedShort c₂ c₃).baseChange K).baseChange ℂ).toProjective).a₄ P.val Q.val R.val))
    (i : jin.X ≅ curve.variety) (ih : IsMonHom i.hom) (ii : IsMonHom i.inv) :
    ∀ (_ : entry75LatticeExistence) (_ : entry75ShortUniformization) (_ : ActionArchSigma),
    ∃ (_ : GrpObj (vectorCubic ((markedShort c₂ c₃)).a₄ ((markedShort c₂ c₃)).a₆)) (_ : IsCommMonObj (vectorCubic ((markedShort c₂ c₃)).a₄ ((markedShort c₂ c₃)).a₆))
    (_ : Smooth (vectorCubic ((markedShort c₂ c₃)).a₄ ((markedShort c₂ c₃)).a₆).hom) (_ : GeometricallyConnected (vectorCubic ((markedShort c₂ c₃)).a₄ ((markedShort c₂ c₃)).a₆).hom),
    let A := vectorCubicAbelianClassical ((markedShort c₂ c₃)).a₄ ((markedShort c₂ c₃)).a₆ (vectorCubicConnected ((markedShort c₂ c₃)).a₄ ((markedShort c₂ c₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort c₂ c₃)).a₄ ((markedShort c₂ c₃)).a₆
    ∃ closed : IsClosedImmersion e, letI := closed; e ≫ projection (Fin 3) K = A.variety.hom ∧
      ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 ∧
      VectorAffineModel (A:=A) e ![0,0,0,((markedShort c₂ c₃)).a₄,((markedShort c₂ c₃)).a₆] ∧
      ∃ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → K) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) ∧ c k ≠ 0 ∧
        VectorArchReadout e E t c k ∧
    ∃ data : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e t (c k) c₂,
    (∀ σ : K →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z) ∧
    ∀ {F B I : Type} [Field F] [NumberField F] [Algebra K F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [DecidableEq (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), ∀ ρ : F →ₐ[ℚ] ℂ,
    let σ := ρ.toRingHom.comp (algebraMap K F)
    letI := σ.toAlgebra
    let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
    U.det = twistTau ∧
    (∀ {d : ℕ} (e₁ : Fin d ≃ SingleCol I (PairIndex I))
      (π : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
      (β' : killedBy N B ≃+ ZMod N × ZMod N) (t : Multiplicative (Fin d → ZMod N)),
      let w := ((π t).toAdd ∘ e₁.symm) ∘ collapseCol
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      ((∀ i, chosenGeneratorBase β' w' i ≠ 0) ↔ (∀ i, chosenGeneratorBase β w i ≠ 0)) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ))))) ∧
      ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
      let M := singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ)
      IsUnit M ∧ twistTau • M =
        singleMatrix (samplePeriodMatrix I (PairIndex I) U) *
          (singleTransport row col F).map (eval₂Hom ρ.toRingHom x) := by
  have both := actualPolarPeriodEndN7 emb b u rep hb he a image W ha₁ ha₂ ha₃ ha₄ ha₆
    data hfour L src hs q unique c₂ c₃ jin formula i ih ii
  exact n6FamilyActual c₂ c₃ jin both.1 both.2
#print axioms h23Period
end
end Q484.HeightFull.ActualVectorAtlas
