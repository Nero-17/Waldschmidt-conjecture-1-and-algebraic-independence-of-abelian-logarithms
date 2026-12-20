import Q484.HeightFull.MarkedUnitFixedLineFull
import Q484.HeightFull.ActionMilneSection
import Q484.HeightFull.ActionSelectedCoord
import Q484.HeightFull.ActionMilneMark
import Q484.HeightFull.ActionGeometricLine
import Q484.HeightFull.MarkedSelfSelected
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
theorem actionSelectedLineFull [NumberField K]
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
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (π : T ⟶ C.variety) [IsMonHom π]

    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (hq : (φK P) ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    (κK : (markedGroundMap π).ker ≃+ Additive Kˣ)
    (hiK : ∀ a, (κK.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc)
    {t₀ : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t₀ π 1)

    (mulC : ∀ a b : Additive ℂˣ, unitPoint K ℂ Unit (fun _ => a+b) ≫ inc =
      (unitPoint K ℂ Unit (fun _ => a) ≫ inc) * (unitPoint K ℂ Unit (fun _ => b) ≫ inc))
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (model : ActionMilneModel π e (restrictPoints C.variety (fieldPointArrow K ℂ) P))
    (heq : inc = model.inc) :
    ∃ (Uₐ : C.variety.left.Opens) (sT : vectorOpen C Uₐ ⟶ T),
    sT ≫ π = vectorOpenMap C Uₐ ∧
    (Uₐ = model.Uₐ ∧ HEq sT (actionMilneSection model)) ∧
    (∃ (t : BK → schemePoints T O) (ht : ∀ a, markedGroundMap π (t a) = a),
      (∀ b, b ≠ 0 → b ≠ P → b ≠ -P → ∃ u : O ⟶ vectorOpen C Uₐ,
        u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (t b).toMul) ∧
      ∀ a b, κK ⟨t a + t b - t (a+b), by
        change markedGroundMap π _ = 0; rw [map_sub,map_add,ht,ht,ht,sub_self]⟩ = D.μ (φK a) (φK b) (φK P)) ∧
    ∀ {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [Infinite (C.pointsOver F)]
      {A : Type} [AddCommGroup A] (DF : SigmaExtension A F)
      (φ : C.pointsOver F →+ A) (_ : Function.Injective φ)
      (mark : C.pointsOver F) (_ : restrictPoints C.variety (fieldPointArrow K F) P = mark)
      (logF : A → ℂ) (_ : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c))
      (baseMap : A →+ E) (_ : ∀ a, data.projC (logF a) = baseMap a)
      (_ : Function.Injective baseMap)
      (_ : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a)
      (_ : ∀ a b : Additive Fˣ, unitPoint K F Unit (fun _ => a+b) ≫ inc =
        (unitPoint K F Unit (fun _ => a) ≫ inc) * (unitPoint K F Unit (fun _ => b) ≫ inc)),
    let p := mapFieldPoints (L := F) π
    ∃ κ : p.ker ≃+ Additive Fˣ, (∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc) ∧
    ∃ (sF : C.pointsOver F → schemePoints T (Over.mk (fieldSpecMap K F))) (hsF : ∀ a, p (sF a) = a)
      (hμ : ∀ a b, κ ⟨sF a + sF b - sF (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ mark)),
      ∀ b, b ≠ 0 → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
          u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (sF b).toMul := by

  subst inc
  letI := model.inst3
  letI := model.inst7
  letI := model.inst11
  letI := model.inst15
  obtain ⟨coord,vinj,nz,linear,axis,pos,neg₀,_⟩ := actionSelectedCoord π e _ model mulC
  obtain ⟨hm₀,_⟩ := actionMilneMark (C:=C) e g₂ g₃ u rep φK inj compat data.projC log lift P hq
  have hpole : (-data.projC (log (φK P))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ model.U₁ := by
    rw [← hm₀]
    exact model.hpole
  have cover : ∀ a : E, a ≠ 0 → a+data.projC (log (φK P)) ≠ 0 → a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ model.Uₐ := by
    rw [← hm₀]
    exact model.cover
  have neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ model.Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ model.U₁,
      coord (homOfVector (vectorOpenPoint C model.Uₐ a h).left (fun _ : Unit => 1) ≫ model.eU) * markedPivotParam e (a+data.projC (log (φK P))) =
      coord (homOfVector (vectorOpenPoint C model.U₁ a k).left (fun _ : Unit => 1) ≫ model.eW) := by
    rw [← hm₀]
    exact neg₀
  let o := ((actionOriginLift C model.U₀).mp model.hzero).choose
  have ho := ((actionOriginLift C model.U₀).mp model.hzero).choose_spec
  let pC := mapFieldPoints (L := ℂ) π
  obtain ⟨κC,hi⟩ := MarkedProjectionData.hpKernelChoice π model.inc sq pC (fun _ => rfl)
    (unitPoint K ℂ Unit) unitPoint_bijective mulC
  have ax : ∀ l : ℂˣ, coord ((chartInclusion pC κC (Additive.ofMul l)).toMul.left ≫ model.i.left) = l := by
    intro l
    change coord ((κC.symm (Additive.ofMul l)).val.toMul.left ≫ model.i.left) = _
    rw [hi,axis]
  let sT := actionMilneSection model
  obtain ⟨hsT,ground⟩ := markedSelfSelected (C:=C) Vec e he s c g₂ data g₃ u rep D φK P inj compat
    sur originPt hA π log realize lift hq model.inc κK hiK pC κC hi sq (fun _ => rfl) model.Uₐ model.U₀ model.U₁
    model.hzero hpole cover o ho model.i model.complement model.charts model.eU model.hU model.zU model.eV model.hV model.zV model.eW model.hW model.zW coord vinj nz linear ax pos neg
  refine ⟨model.Uₐ,sT,hsT,⟨rfl,HEq.rfl⟩,ground,?_⟩
  obtain ⟨h₀,p₀⟩ := markedSelfArchCoords e u rep data.projC
  have mem (z : ℂ) (hz : data.S z ≠ 0) := (data.chart z (mt (data.hz z).mpr hz)).choose
  have coords := fun z hz => (data.chart z (mt (data.hz z).mpr hz)).choose_spec
  obtain ⟨embK,baseK⟩ := markedSelfArchBase e g₂ g₃ u rep φK inj compat
  let f := u.trans (markedTransport (markedComplexCurve (F:=K) g₂ g₃))
  let bm := f.symm.toAddMonoidHom.comp (markedMapPoint (algebraMap K ℂ) g₂ g₃)
  have hmark : data.projC (log (φK P)) = bm (φK P) := (f.eq_symm_apply).mpr (lift _)
  have hn : data.projC (log (φK P)) ≠ 0 := by
    rw [hmark]
    exact mt (map_eq_zero_iff bm embK).mp hq
  intro F _ _ _ _ _ A _ DF φ injF mark hm logF realizeF baseMap liftF emb baseF mulF p
  have heq : data.projC (logF (φ mark)) = data.projC (log (φK P)) := by
    rw [liftF,baseF,hmark,show bm (φK P) = _ from baseK P,← hm]
    apply Additive.toMul.injective
    change fieldTowerArrow K F ℂ ≫ fieldPointArrow K F ≫ P.toMul = fieldPointArrow K ℂ ≫ P.toMul
    rw [← Category.assoc,fieldTowerArrow_comp]
  have hnF : φ mark ≠ 0 := by
    intro hzeroF
    apply hn
    rw [← heq,liftF,hzeroF,map_zero]
  obtain ⟨κ,hk⟩ := MarkedProjectionData.hpKernelChoice π model.inc sq p (fun _ => rfl)
    (unitPoint K F Unit) unitPoint_bijective mulF
  rw [← heq] at hpole cover neg
  refine ⟨κ,hk,?_⟩
  exact (markedFixedLineFull (C:=C) (F:=F) DF (φ mark) φ π p (fun _=>rfl) κ mark injF rfl
    data.disc data.h.simple logF realizeF data.h (markedSelfFund data.Λ data.periods data.eq)
    baseMap data.projC liftF emb hnF model.inc hk pC κC hi baseF (markedLatticeZero data.h data.projC data.hz)
    sq data.hz e he mem coords h₀ p₀ (markedPivotNear e data.h data.projC mem coords) (fun _=>rfl)
    model.Uₐ model.U₀ model.U₁ model.hzero hpole cover o ho model.i model.complement model.charts model.eU model.hU model.zU model.eV model.hV model.zV model.eW model.hW model.zW
    coord vinj nz linear ax pos neg).2
#print axioms actionSelectedLineFull
end Q484.HeightFull
