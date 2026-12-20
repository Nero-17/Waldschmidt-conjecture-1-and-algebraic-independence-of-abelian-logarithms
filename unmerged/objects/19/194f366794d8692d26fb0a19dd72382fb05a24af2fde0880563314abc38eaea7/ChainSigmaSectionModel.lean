import Q484.SingleCrystal.ChainSigmaSectionClosure
import Q484.SingleCrystal.ChainSigmaSectionOrigin
import Q484.SingleCrystal.ChainRootGroundEquiv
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
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K K))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K K))

open Q484.Height Q484.Height.MarkedUnit Filter Topology
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "BK" => schemePoints C.variety O
open Q484.AddGraph
attribute [local instance] sectionAlgebra
open Q484.HeightComplex Q484.Main Q484.Curve Q484.HeightGrid WeierstrassCurve.Affine
open Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Readout
set_option maxRecDepth 12000
theorem chainSigmaSectionModel [NumberField K] {J : Type} (M : ManyNodeVectorModel K)
    (g₂ : K)
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j)
    (P : J → M.A.points) (hP : ∀ j, addOrderOf (P j) = 0)
    (T' : J → Over (Spec (.of K))) [∀ j, GrpObj (T' j)] [∀ j, IsCommMonObj (T' j)]
    (π : ∀ j, T' j ⟶ M.A.variety) [∀ j, IsMonHom (π j)]

    [GrpObj (Q484.Mixed.schemeTorus K Unit)] [IsCommMonObj (Q484.Mixed.schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      Q484.Mixed.schemeTorusPoints K R Unit (fun _ => x * y) =
        Q484.Mixed.schemeTorusPoints K R Unit (fun _ => x) * Q484.Mixed.schemeTorusPoints K R Unit (fun _ => y))
    (models : ∀ j, ActionMilneModel (π j) M.e (restrictPoints M.A.variety (fieldPointArrow K ℂ) (P j)))
    {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [IsGalois K F] [IsAlgClosed F] [CharZero F] [DecidableEq F]
    (d : CurveBetti (markedShort g₂ g₃) F)
    (b : M.A.pointsOver F ≃+ Point ((markedShort g₂ g₃).baseChange F))
    (hb : letI := weierstrassAction (markedShort g₂ g₃) F
          ∀ (g : F ≃ₐ[K] F) y, b (g • y) = g • b y)
    (comp : ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2,
        pivotRatios M.e 2 z hy = ![x,y,1])
    (aff : ∀ z, data.S z ≠ 0 → ∃ he, d.exp z = Point.some (data.X z) (data.Y z/2) he)
    (hΛ : d.Λ = data.Λ) :
    let logF := fun a => Function.invFun d.exp (complexPointEmbedding (markedShort g₂ g₃) F a)
    letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T' j from (models j).inc) := fun j => (models j).hinc
    let pole := fun j => restrictPoints M.A.variety (fieldPointArrow K F) (P j)
    ∃ (k : ∀ j, (mapFieldPoints (L:=F) (π j)).ker ≃+ Additive Fˣ)
      (sec : ∀ j, M.A.pointsOver F → schemePoints (T' j) (Over.mk (fieldSpecMap K F)))
      (right : ∀ j a, mapFieldPoints (π j) (sec j a) = a),
      (∀ j a, ((k j).symm a).val = curveTorusInjection F mul (models j).inc a) ∧
      (∀ j (a : M.A.variety.left), ∃ U : M.A.variety.left.Opens, a ∈ U ∧
        ∃ σ : openSource M.A.variety U ⟶ T' j, σ ≫ π j = openArrow M.A.variety U) ∧
      (∀ j (g : F ≃ₐ[K] F) a, a ≠ 0 → a ≠ pole j → a ≠ -pole j → g • sec j a = sec j (g • a)) ∧
      (∀ j a, a = 0 ∨ a = pole j ∨ a = -pole j →
        ∃ x, sec j a = restrictPoints (T' j) (fieldPointArrow K F) x) ∧
      (∀ j a a₂, algebraMap F ℂ ((k j ⟨sec j a + sec j a₂ - sec j (a+a₂), by
        change mapFieldPoints (L:=F) (π j) _ = 0
        rw [map_sub,map_add,right,right,right,sub_self]⟩).toMul : F) =
          sigmaMultiply data.S (logF (b a)) (logF (b a₂)) (logF (b (pole j)))) := by
  cases isEmpty_or_nonempty J with
  | inl empty =>
    intro logF pole
    exact ⟨isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim⟩
  | inr nonempty =>
    obtain ⟨φK,inj,sur,_,compat⟩ := chainRootGroundEquiv M (markedShort g₂ g₃) b hb comp
    obtain ⟨D,log,realize,lift⟩ := chainSigmaSectionOrigin M g₂ data g₃ u rep φK inj compat sur
    have ord (j : J) : addOrderOf (φK (P j)) = 0 := by
      have h : addOrderOf (P j) ∣ addOrderOf (φK (P j)) := by
        apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        apply inj
        rw [map_nsmul,map_zero,addOrderOf_nsmul_eq_zero]
      rwa [hP,zero_dvd_iff] at h
    have hq (j : J) : φK (P j) ≠ 0 := by
      intro hz
      have hh := ord j
      rw [hz,addOrderOf_zero] at hh
      exact one_ne_zero hh
    obtain ⟨j⟩ := nonempty
    exact chainSigmaSectionClosure M M.he g₂ data g₃ u rep D φK P inj compat sur (φK (P j))
      (ord j) T' π log realize lift hq mul models d b comp aff hΛ
#print axioms chainSigmaSectionModel
end Q484.HeightFull
