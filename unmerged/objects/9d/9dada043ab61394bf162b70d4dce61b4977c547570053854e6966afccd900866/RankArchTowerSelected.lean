import Q484.HeightFull.MarkedOrbitFiniteBasis
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Height.MarkedUnit
open Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [CharZero F] [Algebra L F]
    [Algebra L ℂ] {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L)
    (g₂ g₃ : L) (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (τ : F →ₐ[L] ℂ)

include compat in
theorem rankArchAffineSome (b : A.pointsOver F) (x y : F) (h) (eq : aff b = .some x y h) :
    let p := restrictPoints A.variety (changeArrow τ) b
    ∃ hy : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
      pivotRatios e 2 p hy = ![τ x,τ y,1] := by
  intro p
  obtain ⟨hy,hc⟩ := compat b x y h eq
  have hm := (change_mem τ (e ⁻¹ᵁ U L 2) b.toMul).mpr hy
  refine ⟨hm,?_⟩
  funext j
  have he : τ (pivotRatios e 2 b hy j) = pivotRatios e 2 p hm j :=
    change_eval τ _ b.toMul hy hm _
  rw [← he,hc]
  fin_cases j <;> simp

end Q484.HeightFull
import Q484.HeightFull.MarkedArchAffine
import Q484.HeightFull.MarkedArchProjected
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Height Q484.HeightGrid
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [NumberField L] [Field F] [CharZero F] [Algebra L F]
    [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower L F ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L)
    (g₂ g₃ : L)
set_option quotPrecheck false
open Q484.Main Q484.Curve
local notation "W₀" => (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine

theorem rankArchTowerPsi [(W₀).IsElliptic] (u : A.pointsOver ℂ ≃+ (W₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W₀, tripleToAffine W₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let moveF := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let ψ₀ := moveF.trans (moveL.symm.trans u.symm)
    ∀ x, ψ₀ (complexPointEmbedding (markedShort g₂ g₃) F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) x := by
  intro moveL moveF ψ₀ x
  let τ := IsScalarTower.toAlgHom L F ℂ
  change u.symm (moveL.symm (moveF (complexPointEmbedding (markedShort g₂ g₃) F (aff x)))) = _
  apply u.symm_apply_eq.mpr
  apply moveL.symm_apply_eq.mpr
  cases eq : aff x with
  | zero =>
    have hx := (map_eq_zero_iff aff inj).mp eq
    subst x
    rw [show (Point.zero : ((markedShort g₂ g₃).baseChange F).Point) = 0 from rfl]
    simp
  | some a b h =>
    obtain ⟨hy,hc⟩ := rankArchAffineSome e g₂ g₃ aff compat τ x a b h eq
    obtain ⟨h',hv⟩ := markedArchProjectedSome e u rep _ _ _ hy hc
    rw [hv]
    apply markedPoint_unique two_ne_zero
    · rw [map_eq_zero_iff _ moveF.injective,map_eq_zero_iff _ moveL.injective,
        map_eq_zero_iff _ (complexPointEmbedding_injective _ _)]
      constructor <;> intro h0 <;> cases h0
    · unfold moveF moveL
      rw [markedTransport_x,markedTransport_x]
      rfl
    · unfold moveF moveL
      rw [markedTransport_y,markedTransport_y]
      rfl

#print axioms rankArchTowerPsi
end Q484.HeightFull




import Q484.HeightFull.ActionSelectedTower
import Q484.HeightFull.MarkedOrbitVectorLink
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
theorem rankArchTowerSelected [NumberField K] {I : Type} {J : I → Type}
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
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : ∀ i, J i → BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (T' : ∀ i, J i → Over (Spec (.of K))) [∀ i j, GrpObj (T' i j)] [∀ i j, IsCommMonObj (T' i j)]
    (π : ∀ i j, T' i j ⟶ C.variety) [∀ i j, IsMonHom (π i j)]

    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (hq : ∀ i j, φK (P i j) ≠ 0)


    (rigid : ∀ i j, schemeTorus K Unit ≅ pullback (π i j) (1 : Over.mk (𝟙 _) ⟶ C.variety))
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    [∀ i j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T' i j from actionKernelIncl (π i j) (rigid i j))]
    (comult : actionKernelComult K)
    (models : ∀ i j, ActionMilneModel (π i j) e
      (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)))
    (heq : ∀ i j, actionKernelIncl (π i j) (rigid i j) = (models i j).inc) :
    let inc := fun i j => actionKernelIncl (π i j) (rigid i j)
    ∃ (κK : ∀ i j, (markedGroundMap (π i j)).ker ≃+ Additive Kˣ)
      (Uₐ : ∀ i, J i → C.variety.left.Opens) (sT : ∀ i j, vectorOpen C (Uₐ i j) ⟶ T' i j)
      (t : ∀ i j, BK → schemePoints (T' i j) O)
      (ht : ∀ i j a, markedGroundMap (π i j) (t i j a) = a),
    (∀ i j a, ((κK i j).symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc i j) ∧
    (∀ i j, sT i j ≫ π i j = vectorOpenMap C (Uₐ i j)) ∧
    (∀ i j, Uₐ i j = (models i j).Uₐ ∧ HEq (sT i j) (actionMilneSection (models i j))) ∧
    (∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j → ∃ u : O ⟶ vectorOpen C (Uₐ i j),
        u ≫ vectorOpenMap C (Uₐ i j) = b.toMul ∧ u ≫ sT i j = (t i j b).toMul) ∧
    (∀ i j a b, κK i j ⟨t i j a + t i j b - t i j (a+b), by
      change markedGroundMap (π i j) _ = 0
      rw [map_sub,map_add,ht,ht,ht,sub_self]⟩ = D.μ (φK a) (φK b) (φK (P i j))) ∧
    ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ],
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let mark := fun i j => restrictPoints C.variety (fieldPointArrow K F) (P i j)
    ∀ (DF : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F)
      (φ : C.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F)) (_ : Function.Injective φ)
      (_ : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
      (logF : Point ((markedShort g₂ g₃).baseChange F) → ℂ)
      (_ : ∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) F a)
      (_ : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c)),
    let p := fun i j => mapFieldPoints (L := F) (π i j)
    ∃ (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
      (sF : ∀ i j, C.pointsOver F → schemePoints (T' i j) (Over.mk (fieldSpecMap K F)))
      (hsF : ∀ i j a, p i j (sF i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc i j) ∧
      (∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change p i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))) ∧
      ∀ i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (Uₐ i j),
          u ≫ vectorOpenMap C (Uₐ i j) = b.toMul ∧ u ≫ sT i j = (sF i j b).toMul := by
  intro inc
  obtain ⟨κK,Uₐ,sT,t,ht,hiK,hπ,selected,chartK,hμK,tower⟩ := actionSelectedTower (C:=C) Vec e he s c g₂
    data g₃ u rep D φK P inj compat sur originPt hA T' π log realize lift hq rigid comult models heq
  refine ⟨κK,Uₐ,sT,t,ht,hiK,hπ,selected,chartK,hμK,?_⟩
  intro F _ _ _ _ _ moveL proj move uni mark DF φ injF compatF logF lawF realizeF
  haveI : Infinite BK := markedGroundInfinite φK sur originPt hA
  haveI : Infinite (C.pointsOver F) := Infinite.of_injective
    (restrictPoints C.variety (fieldPointArrow K F)) (fieldPoints_injective K F C.variety)
  let ψ := move.trans (moveL.symm.trans u.symm)
  let baseMap := ψ.toAddMonoidHom.comp (complexPointEmbedding (markedShort g₂ g₃) F)
  have liftF (a) : data.projC (logF a) = baseMap a := by
    change _ = u.symm (moveL.symm (move (complexPointEmbedding (markedShort g₂ g₃) F a)))
    apply u.eq_symm_apply.mpr
    apply moveL.eq_symm_apply.mpr
    exact move.symm_apply_eq.mp (lawF a)
  have emb := ψ.injective.comp (complexPointEmbedding_injective (markedShort g₂ g₃) F)
  exact tower DF φ injF mark (fun _ _ => rfl) logF realizeF baseMap liftF emb
    (rankArchTowerPsi e g₂ g₃ u rep φ injF compatF)
#print axioms rankArchTowerSelected
end Q484.HeightFull



namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Height.MarkedUnit
open Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [CharZero F] [Algebra L F]
    [Algebra L ℂ] {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L)
    (g₂ g₃ : L) (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (τ : F →ₐ[L] ℂ)

include compat in
theorem rankArchAffineSome (b : A.pointsOver F) (x y : F) (h) (eq : aff b = .some x y h) :
    let p := restrictPoints A.variety (changeArrow τ) b
    ∃ hy : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
      pivotRatios e 2 p hy = ![τ x,τ y,1] := by
  intro p
  obtain ⟨hy,hc⟩ := compat b x y h eq
  have hm := (change_mem τ (e ⁻¹ᵁ U L 2) b.toMul).mpr hy
  refine ⟨hm,?_⟩
  funext j
  have he : τ (pivotRatios e 2 b hy j) = pivotRatios e 2 p hm j :=
    change_eval τ _ b.toMul hy hm _
  rw [← he,hc]
  fin_cases j <;> simp

end Q484.HeightFull


namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Height Q484.HeightGrid
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [NumberField L] [Field F] [CharZero F] [Algebra L F]
    [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower L F ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L)
    (g₂ g₃ : L)
set_option quotPrecheck false
open Q484.Main Q484.Curve
local notation "W₀" => (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine

theorem rankArchTowerPsi [(W₀).IsElliptic] (u : A.pointsOver ℂ ≃+ (W₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W₀, tripleToAffine W₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let moveF := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let ψ₀ := moveF.trans (moveL.symm.trans u.symm)
    ∀ x, ψ₀ (complexPointEmbedding (markedShort g₂ g₃) F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) x := by
  intro moveL moveF ψ₀ x
  let τ := IsScalarTower.toAlgHom L F ℂ
  change u.symm (moveL.symm (moveF (complexPointEmbedding (markedShort g₂ g₃) F (aff x)))) = _
  apply u.symm_apply_eq.mpr
  apply moveL.symm_apply_eq.mpr
  cases eq : aff x with
  | zero =>
    have hx := (map_eq_zero_iff aff inj).mp eq
    subst x
    rw [show (Point.zero : ((markedShort g₂ g₃).baseChange F).Point) = 0 from rfl]
    simp
  | some a b h =>
    obtain ⟨hy,hc⟩ := rankArchAffineSome e g₂ g₃ aff compat τ x a b h eq
    obtain ⟨h',hv⟩ := markedArchProjectedSome e u rep _ _ _ hy hc
    rw [hv]
    apply markedPoint_unique two_ne_zero
    · rw [map_eq_zero_iff _ moveF.injective,map_eq_zero_iff _ moveL.injective,
        map_eq_zero_iff _ (complexPointEmbedding_injective _ _)]
      constructor <;> intro h0 <;> cases h0
    · unfold moveF moveL
      rw [markedTransport_x,markedTransport_x]
      rfl
    · unfold moveF moveL
      rw [markedTransport_y,markedTransport_y]
      rfl

#print axioms rankArchTowerPsi
end Q484.HeightFull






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
theorem rankArchTowerSelected [NumberField K] {I : Type} {J : I → Type}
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
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : ∀ i, J i → BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (T' : ∀ i, J i → Over (Spec (.of K))) [∀ i j, GrpObj (T' i j)] [∀ i j, IsCommMonObj (T' i j)]
    (π : ∀ i j, T' i j ⟶ C.variety) [∀ i j, IsMonHom (π i j)]

    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (hq : ∀ i j, φK (P i j) ≠ 0)


    (rigid : ∀ i j, schemeTorus K Unit ≅ pullback (π i j) (1 : Over.mk (𝟙 _) ⟶ C.variety))
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    [∀ i j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T' i j from actionKernelIncl (π i j) (rigid i j))]
    (comult : actionKernelComult K)
    (models : ∀ i j, ActionMilneModel (π i j) e
      (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)))
    (heq : ∀ i j, actionKernelIncl (π i j) (rigid i j) = (models i j).inc) :
    let inc := fun i j => actionKernelIncl (π i j) (rigid i j)
    ∃ (κK : ∀ i j, (markedGroundMap (π i j)).ker ≃+ Additive Kˣ)
      (Uₐ : ∀ i, J i → C.variety.left.Opens) (sT : ∀ i j, vectorOpen C (Uₐ i j) ⟶ T' i j)
      (t : ∀ i j, BK → schemePoints (T' i j) O)
      (ht : ∀ i j a, markedGroundMap (π i j) (t i j a) = a),
    (∀ i j a, ((κK i j).symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc i j) ∧
    (∀ i j, sT i j ≫ π i j = vectorOpenMap C (Uₐ i j)) ∧
    (∀ i j, Uₐ i j = (models i j).Uₐ ∧ HEq (sT i j) (actionMilneSection (models i j))) ∧
    (∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j → ∃ u : O ⟶ vectorOpen C (Uₐ i j),
        u ≫ vectorOpenMap C (Uₐ i j) = b.toMul ∧ u ≫ sT i j = (t i j b).toMul) ∧
    (∀ i j a b, κK i j ⟨t i j a + t i j b - t i j (a+b), by
      change markedGroundMap (π i j) _ = 0
      rw [map_sub,map_add,ht,ht,ht,sub_self]⟩ = D.μ (φK a) (φK b) (φK (P i j))) ∧
    ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ],
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let mark := fun i j => restrictPoints C.variety (fieldPointArrow K F) (P i j)
    ∀ (DF : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F)
      (φ : C.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F)) (_ : Function.Injective φ)
      (_ : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
      (logF : Point ((markedShort g₂ g₃).baseChange F) → ℂ)
      (_ : ∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) F a)
      (_ : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c)),
    let p := fun i j => mapFieldPoints (L := F) (π i j)
    ∃ (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
      (sF : ∀ i j, C.pointsOver F → schemePoints (T' i j) (Over.mk (fieldSpecMap K F)))
      (hsF : ∀ i j a, p i j (sF i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc i j) ∧
      (∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change p i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))) ∧
      ∀ i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (Uₐ i j),
          u ≫ vectorOpenMap C (Uₐ i j) = b.toMul ∧ u ≫ sT i j = (sF i j b).toMul := by
  intro inc
  obtain ⟨κK,Uₐ,sT,t,ht,hiK,hπ,selected,chartK,hμK,tower⟩ := actionSelectedTower (C:=C) Vec e he s c g₂
    data g₃ u rep D φK P inj compat sur originPt hA T' π log realize lift hq rigid comult models heq
  refine ⟨κK,Uₐ,sT,t,ht,hiK,hπ,selected,chartK,hμK,?_⟩
  intro F _ _ _ _ _ moveL proj move uni mark DF φ injF compatF logF lawF realizeF
  haveI : Infinite BK := markedGroundInfinite φK sur originPt hA
  haveI : Infinite (C.pointsOver F) := Infinite.of_injective
    (restrictPoints C.variety (fieldPointArrow K F)) (fieldPoints_injective K F C.variety)
  let ψ := move.trans (moveL.symm.trans u.symm)
  let baseMap := ψ.toAddMonoidHom.comp (complexPointEmbedding (markedShort g₂ g₃) F)
  have liftF (a) : data.projC (logF a) = baseMap a := by
    change _ = u.symm (moveL.symm (move (complexPointEmbedding (markedShort g₂ g₃) F a)))
    apply u.eq_symm_apply.mpr
    apply moveL.eq_symm_apply.mpr
    exact move.symm_apply_eq.mp (lawF a)
  have emb := ψ.injective.comp (complexPointEmbedding_injective (markedShort g₂ g₃) F)
  exact tower DF φ injF mark (fun _ _ => rfl) logF realizeF baseMap liftF emb
    (rankArchTowerPsi e g₂ g₃ u rep φ injF compatF)
#print axioms rankArchTowerSelected
end Q484.HeightFull


