import Q484.HeightFull.RankArchChosenCplx
import Q484.HeightComplex.RankArchChosenLog
import Q484.HeightFull.RankArchReadyCenter
import Q484.HeightComplex.RankArchTowerActual
import Q484.HeightFull.ActionMilneFamily
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K ℂ]
open Q484.Height.IntegralTorus

open Q484.Height Q484.Height.MarkedUnit Filter Topology
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "BK" => schemePoints C.variety O
open Q484.AddGraph
attribute [local instance] sectionAlgebra
open Q484.HeightComplex Q484.Main Q484.Curve Q484.HeightGrid WeierstrassCurve.Affine
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal
set_option quotPrecheck false
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {I : Type} [LinearOrder I] [Fintype I]
local notation "Ku" => (upperMarks (I:=I))
local notation "pair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))


theorem rankArchChosenActual [NumberField K] (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (Vec : VectorExtension C)
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (s : ∀ i, standardObject C e i ⟶ Vec.total) (c g₂ : K)
    (data : MarkedArchClassical Vec e s c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φK : BK →+ (markedShort g₂ g₃).Point) (P : ∀ i, Ku i → BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) 
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (p : ∀ j, T j ⟶ C.variety) [∀ j, IsMonHom (p j)]
    (log : (markedShort g₂ g₃).Point → ℂ)
    {points : I → (markedShort g₂ g₃).Point}
    (labels : ∀ i j, φK (P i j) = points j.val)
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (identify : C.pointsOver L ≃+ ((markedShort g₂ g₃).baseChange L).Point)
    (compatF : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
    (m : ∀ i j, ActionMilneModel (p (pair i j)) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j))) :
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    let mark := fun i j => restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)
    let pc := fun i j => mapFieldPoints (L := ℂ) (p (pair i j))
    ∀ (logF : ((markedShort g₂ g₃).baseChange ℂ).Point → ℂ)
      (DF : SigmaExtension ((markedShort g₂ g₃).baseChange ℂ).Point ℂ)
      (realizeF : ∀ a b d, algebraMap ℂ ℂ ((DF.μ a b d).toMul : ℂ) =
        sigmaMultiply data.S (logF a) (logF b) (logF d))
      (same : ∀ a, logF (φ (restrictPoints C.variety (fieldPointArrow K ℂ) a)) = log (φK a))
      (ll : ∀ a, φ (data.projC (logF a)) = a)
    (κ : ∀ i j, (pc i j).ker ≃+ Additive ℂˣ)
      (sF : ∀ i j, C.pointsOver ℂ → schemePoints (T (pair i j)) (Over.mk (fieldSpecMap K ℂ)))
      (hsF : ∀ i j a, pc i j (sF i j a) = a)
      (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ (m i j).inc)
      (hμ : ∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change pc i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j)))
      (chart : ∀ i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C (m i j).Uₐ,
          v ≫ vectorOpenMap C (m i j).Uₐ = b.toMul ∧
          v ≫ actionMilneSection (m i j) = (sF i j b).toMul),
    let q := fun j : PairIndex I => φ (mark j.val.1 ⟨j.val.2,j.property⟩)
    let ψ := (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).trans (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).symm
    let exp := ψ.toAddMonoidHom.comp (φ.toAddMonoidHom.comp data.projC)
    let embL := complexPointEmbedding (markedShort g₂ g₃) L
    let logL := fun a => logF (ψ.symm (embL a))
    let z := fun j : PairIndex I => logL (weierstrassBasePoint (markedShort g₂ g₃) L (points j.val.2))
    let r := fun j : PairIndex I => mark j.val.1 ⟨j.val.2,j.property⟩
    let model := fun j : PairIndex I => m j.val.1 ⟨j.val.2,j.property⟩
    let embed := fun j : PairIndex I => rankArchValueEmbed (L:=L) DF (q j) (p j)
      (κ j.val.1 ⟨j.val.2,j.property⟩) (sF j.val.1 ⟨j.val.2,j.property⟩)
      (hsF j.val.1 ⟨j.val.2,j.property⟩) φ.toAddMonoidHom (hμ j.val.1 ⟨j.val.2,j.property⟩)
    let baseC := fun j => ψ.toAddMonoidHom.comp (DF.projection (q j))
    let value := fun j => DF.rankArchValue data.S logF (q j)
    let bad := fun j => rankArchChosenBad identify (r j)
    (∀ a, exp (logL a) = embL a) ∧
    (∀ a, logL (weierstrassBasePoint (markedShort g₂ g₃) L a) = log a) ∧
    (∀ w, exp w = 0 ↔ ∃ a, data.Λ a = w) ∧
    (∀ j, Function.Surjective (baseC j)) ∧
    (∀ j y, baseC j (embed j y) = embL (identify (mapFieldPoints (p j) y))) ∧
    (∀ j, value j 0 0 = 1) ∧
    (∀ j y w, exp w = baseC j y → value j y w ≠ 0) ∧
    (∀ j y w, exp w = baseC j y →
      ∀ a, value j y (w + data.Λ a) = value j y w * Complex.exp (-(data.quasi a * z j))) ∧
    (∀ j (a : Additive Lˣ), value j (embed j (Additive.ofMul (unitPoint K L Unit (fun _ => a) ≫ (model j).inc))) 0 =
      algebraMap L ℂ (a.toMul : L)) ∧
    (∀ (_ : PairIndex I) (_ : ℂ), Differentiable ℂ (fun _ : ℂ => (1 : ℂ))) ∧
    (∀ j y x v w, exp v = baseC j y → exp w = baseC j x →
      value j (y+x) (v+w) = value j y v * value j x w * 1) ∧
    (∀ j, (bad j).Finite) ∧
    (∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C (model j).Uₐ,
      identify (Additive.ofMul (u ≫ vectorOpenMap C (model j).Uₐ)) = a) ∧
    ∀ j (u : Over.mk (fieldSpecMap K L) ⟶ vectorOpen C (model j).Uₐ) w,
      identify (Additive.ofMul (u ≫ vectorOpenMap C (model j).Uₐ)) ∉ bad j →
      exp w = embL (identify (Additive.ofMul (u ≫ vectorOpenMap C (model j).Uₐ))) →
      value j (embed j (Additive.ofMul (u ≫ actionMilneSection (model j)))) w = sigmaInverse data.S w (z j) := by
  intro moveL φ mark pc logF DF realizeF same ll κ sF hsF hi hμ chart q ψ exp embL logL z r model embed baseC value bad
  obtain ⟨law,ground,hcomp⟩ := rankArchChosenLog (F:=L) e g₂ g₃ u rep identify compatF φK sur inj compat log logF same data.projC ll
  have ex (w) : exp w = 0 ↔ ∃ a, data.Λ a = w := by
    change ψ (φ (data.projC w)) = 0 ↔ _
    rw [map_eq_zero_iff _ ψ.injective,map_eq_zero_iff _ φ.injective,data.exactness]
  have hz (j : PairIndex I) : logF (φ (r j)) = z j := by
    exact ((same (P j.val.1 ⟨j.val.2,j.property⟩)).trans
      (congrArg log (labels j.val.1 ⟨j.val.2,j.property⟩))).trans (ground _).symm
  refine ⟨law,ground,ex,?_⟩
  exact rankArchChosenCplx p r model identify embL φ.toAddMonoidHom ψ hcomp DF data.S logF data.h exp ex
    (fun a => congrArg ψ (ll a)) realizeF z hz
    (fun j => κ j.val.1 ⟨j.val.2,j.property⟩)
    (fun j => sF j.val.1 ⟨j.val.2,j.property⟩)
    (fun j => hsF j.val.1 ⟨j.val.2,j.property⟩)
    (fun j => hi j.val.1 ⟨j.val.2,j.property⟩)
    (fun j => hμ j.val.1 ⟨j.val.2,j.property⟩)
    (fun j => chart j.val.1 ⟨j.val.2,j.property⟩)

#print axioms rankArchChosenActual
end Q484.HeightFull
