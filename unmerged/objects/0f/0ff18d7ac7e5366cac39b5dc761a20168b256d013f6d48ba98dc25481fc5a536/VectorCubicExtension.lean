import Q484.HeightFull.VectorCubicUniversal
import Q484.HeightFull.VectorCubicLieLower
import Q484.HeightFull.VectorCubicLieUpper
import Q484.HeightFull.VectorCubicOrigin
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Q484.JointCrystal Q484.Curve Q484.Main Q484.Height Q484.Height.MarkedProjection
open Q484.AddGraph
variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Algebra F ℂ] [Algebra K ℂ]
    [IsScalarTower K F ℂ] [DecidableEq ℂ]
    (W : WeierstrassCurve.Affine K)
    [GrpObj (vectorCubic W.a₄ W.a₆)] [IsCommMonObj (vectorCubic W.a₄ W.a₆)]
    [Smooth (vectorCubic W.a₄ W.a₆).hom] [GeometricallyConnected (vectorCubic W.a₄ W.a₆).hom]
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem vectorCubicExtension [(C₀).IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    let A := vectorCubicAbelianClassical W.a₄ W.a₆ (vectorCubicConnected W.a₄ W.a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding W.a₄ W.a₆
    IsClosedImmersion e ∧ e ≫ projection (Fin 3) K = A.variety.hom ∧
    ∀ (coord : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple C₀,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      vectorCubicCases (C₀).a₄ P.val Q.val R.val),
    Module.finrank K (lieSpace A.variety A.origin) = 1 ∧
    ∀ (_ : Q484.Rank.BostDimension A), ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 ∧
    ∀ (exp : ℂ →+ (C₀).toAffine.Point) (surj : Function.Surjective exp)

    (a b u v : ℂ) (hi : LinearIndependent ℝ ![a,b]) {S : ℂ → ℂ}
    (diff : Differentiable ℂ S) (one : deriv S 0 = 1) (norm : deriv (deriv S) 0 = 0)
    (zeros : ∀ z, S z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (first : ∀ z, S (z+a) = -Complex.exp (u*(z+a/2)) * S z)
    (second : ∀ z, S (z+b) = -Complex.exp (v*(z+b/2)) * S z)
    (kernel : ∀ z, exp z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (aff : ∀ z ∉ (⟨a,b,hi⟩ : PeriodPair).lattice, ∃ h, exp z =
      .some ((⟨a,b,hi⟩ : PeriodPair).weierstrassP z)
        ((⟨a,b,hi⟩ : PeriodPair).derivWeierstrassP z/2) h),
    VectorAffineModel e ![0,0,0,W.a₄,W.a₆] ∧
    ∃ (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total) (k : Fin E.degree),
    c ≠ 0 ∧ c k ≠ 0 ∧ (∀ (M : Type) [Field M] [Algebra K M], algebraMap K M (c k) ≠ 0) ∧
    (∀ k, t k ≫ E.projection = standardMap A e k) ∧
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    ∃ b₀ : Γ(E.total.left,V),
      (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
        ambientEval V x.toMul hy b₀ =
          vectorAt E x (sectionValueAt E e t 2 (E.project _ x) hy) k / algebraMap K F (c k) ∧
        x = sectionValueAt E e t 2 (E.project _ x) hy +
          E.ambientKernel F (fun j => algebraMap K F (c j) * ambientEval V x.toMul hy b₀)) ∧
      let A₀ := A
      ∀ [Algebra K ℂ]
    {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
    (L : PeriodPair) (l : ℂ →+ A₀.pointsOver ℂ)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0) (lat : ∀ z, l z = 0 ↔ z ∈ L.lattice)
    (exactness : ∀ z, l z = 0 ↔ ∃ v, periods v = z) (inj : Function.Injective periods)
    (surj : Function.Surjective l)
    (hx : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0)
    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1]),
    let i := vectorPairMap E (algebraMap K ℂ) c
    let b := vectorLocalAtZero E e t
    ∃ expV : (ℂ × ℂ) →+ E.ambientPoints ℂ,
      (∀ v, expV (0,v) = 0 → v = 0) ∧
      (∀ v, expV (periods v,quasi v) = 0) ∧
      (∀ z w, expV (z,w) = 0 ↔ ∃ v, periods v = z ∧ quasi v = w) ∧
      (∀ z w, E.project _ (expV (z,w)) = l z) ∧
      (∀ z w, l z ≠ 0 → expV (z,w + ζ z) = b (l z) + i w) ∧
      ∀ z w, l z ≠ 0 →
      ∃ hy : (E.project _ (expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ambientEval V (expV (z,w)).toMul hy b₀ = w - ζ z := by





  intro A e
  obtain ⟨cl,base,realize⟩ := vectorCubicUniversal (F:=F) W h₁ h₂ h₃
  refine ⟨cl,base,?_⟩
  intro coord
  haveI : IsClosedImmersion e := cl
  have image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆) := (vectorCubicClosed W.a₄ W.a₆).2.2.1
  obtain ⟨ho,hz⟩ := vectorCubicOrigin (A:=A) (F:=F) e W base image h₁ h₂ h₃ coord
  have dim : Module.finrank K (lieSpace A.variety A.origin) = 1 :=
    le_antisymm (vectorCubicLieAtInfinity (A:=A) e base W.a₄ W.a₆ image ho hz)
      (vectorCubicLieLower W.a₄ W.a₆ (vectorCubicConnected W.a₄ W.a₆))
  refine ⟨dim,?_⟩
  intro classification
  obtain ⟨E,hu,hd,r⟩ := realize classification dim
  exact ⟨E,hu,hd,r coord⟩
#print axioms vectorCubicExtension
end Q484.HeightFull
