import Q484.HeightFull.ActualBostPicBridge
import Q484.HeightFull.ActionArchFamily
import Q484.JointCrystal.ManyPairVectorModel
namespace Q484.JointCrystal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.HeightFull
open Q484.AddGraph Q484.Height.MarkedProjection Q484.Crystal Q484.Division Q484.Curve Q484.Main
open Q484.HeightGrid.Direct Q484.Readout Q484.HeightComplex Q484.Upper Q484.General Q484.Stopping
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 13500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false

def pairRealArchSpec23 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic] (M : ManyNodeVectorModel K)
    (data : MarkedArchClassical M.E M.e M.s M.c g₂) : Prop :=
  letI := markedArchElliptic g₂ g₃;
      0 < (data.periods.a / data.periods.b).im ∧
      data.X = FW.wp data.periods ∧
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      (∀ z w, M.E.project _ (data.expV (z,w)) = data.projC z) ∧
    ∃ u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point,
    (∀ y : M.A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j) ∧
    let proj := (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC);
    (∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h) ∧
    (∀ z, data.S z = 0 ↔ proj z = 0) ∧
    (∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z) ∧ Function.Surjective proj ∧
    ∃ (lg : (markedShort g₂ g₃).Point → ℂ) (D : SigmaExtension (markedShort g₂ g₃).Point K),
      (∀ a, proj (lg a) = markedMapPoint (algebraMap K ℂ) g₂ g₃ a) ∧
      ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
        sigmaMultiply data.S (lg a) (lg b) (lg c)

theorem pairRealArchOne23 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (plane : PicMilnePlane g₂ g₃) (atlas : ActualBostOriginAtlas g₂ g₃)
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) (sigma : ActionArchSigma) :
    ∃ (M : ManyNodeVectorModel K) (R : MarkedArchClassical M.E M.e M.s M.c g₂),
      M.E.degree = 1 ∧
      Nonempty (∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M.E M.e M.s M.c g₂) ∧
      Set.range M.e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
      pairRealArchSpec23 g₂ g₃ M R := by
  obtain ⟨jin,fm,law⟩ := actualBostPicSelected g₂ g₃ plane atlas lattice uniform sigma
  obtain ⟨g,comm,smooth,connected,cl,iso,hi,hi',hp⟩ := actionJinExists jin fm
  let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
  let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆
  have arch := actionArchInput g₂ g₃ jin law lattice uniform sigma iso hi hi' hp
  obtain ⟨closed,he,produce⟩ := actionArchFamily g₂ g₃
  letI : IsClosedImmersion e := closed
  obtain ⟨E,hu,hd,model,t,c,k,ht,hn,readout,allArch,shared⟩ := produce cl arch
  let M : ManyNodeVectorModel K :=
    ⟨A,E,e,closed,he,t,ht,k,c k,hn,![0,0,0,(markedShort g₂ g₃).a₄,(markedShort g₂ g₃).a₆],model⟩
  letI := markedArchElliptic g₂ g₃;
  obtain ⟨R,_,_,_,spec⟩ := shared
  exact ⟨M,R,hd,⟨fun σ => Classical.choice allArch σ.toRingHom⟩,
    (vectorCubicClosed (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).2.2.1,by simpa [pairRealArchSpec23] using spec⟩

theorem pairRealArchFamily23 {S K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (g₂ g₃ : Option S → K) [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (plane : ∀ i, PicMilnePlane (g₂ i) (g₃ i)) (atlas : ∀ i, ActualBostOriginAtlas (g₂ i) (g₃ i))
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) (sigma : ActionArchSigma) :
    ∃ (M : Option S → ManyNodeVectorModel K)
      (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i)),
      (∀ i, (M i).E.degree = 1) ∧
      Nonempty (∀ i (σ : K →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i)) ∧
      (∀ i, (M i).e ≫ projection (Fin 3) K = (M i).A.variety.hom) ∧
      (∀ i, Set.range (M i).e = ↑(vectorCubicSet (markedShort (g₂ i) (g₃ i)).a₄ (markedShort (g₂ i) (g₃ i)).a₆)) ∧
      ∀ i, pairRealArchSpec23 (g₂ i) (g₃ i) (M i) (R i) := by
  choose M R hs using fun i => pairRealArchOne23 (g₂ i) (g₃ i) (plane i) (atlas i) lattice uniform sigma
  exact ⟨M,R,fun i => (hs i).1,⟨fun i => Classical.choice (hs i).2.1⟩,
    fun i => (M i).he,fun i => (hs i).2.2.1,fun i => (hs i).2.2.2⟩

#print axioms pairRealArchFamily23
end Q484.JointCrystal
