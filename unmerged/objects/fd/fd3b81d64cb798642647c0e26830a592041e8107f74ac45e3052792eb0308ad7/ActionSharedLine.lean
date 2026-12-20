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
theorem actionSharedLine [NumberField K]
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
    (geom : ActionCartierCharts π inc e (data.projC (log (φK P)))) :
    ∃ (Uₐ : C.variety.left.Opens) (sT : vectorOpen C Uₐ ⟶ T),
    sT ≫ π = vectorOpenMap C Uₐ ∧
    (∃ (t : BK → schemePoints T O) (ht : ∀ a, markedGroundMap π (t a) = a),
      (∀ b, b ≠ 0 → b ≠ P → b ≠ -P → ∃ u : O ⟶ vectorOpen C Uₐ,
        u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (t b).toMul) ∧
      ∀ a b, κK ⟨t a + t b - t (a+b), by
        change markedGroundMap π _ = 0; rw [map_sub,map_add,ht,ht,ht,sub_self]⟩ = D.μ (φK a) (φK b) (φK P)) ∧
    ∀ {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [Infinite (C.pointsOver F)]
      {A : Type} [AddCommGroup A] (DF : SigmaExtension A F)
      (φ : C.pointsOver F →+ A) (_ : Function.Injective φ)
      (mark : C.pointsOver F) (_ : φ mark ≠ 0)
      (logF : A → ℂ) (_ : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c))
      (baseMap : A →+ E) (_ : ∀ a, data.projC (logF a) = baseMap a)
      (_ : Function.Injective baseMap)
      (_ : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a)
      (_ : data.projC (logF (φ mark)) = data.projC (log (φK P)))
      (_ : ∀ a b : Additive Fˣ, unitPoint K F Unit (fun _ => a+b) ≫ inc =
        (unitPoint K F Unit (fun _ => a) ≫ inc) * (unitPoint K F Unit (fun _ => b) ≫ inc)),
    let p := mapFieldPoints (L := F) π
    ∃ κ : p.ker ≃+ Additive Fˣ, (∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc) ∧
    ∃ (sF : C.pointsOver F → schemePoints T (Over.mk (fieldSpecMap K F))) (hsF : ∀ a, p (sF a) = a)
      (hμ : ∀ a b, κ ⟨sF a + sF b - sF (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ mark)),
      ∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
          u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (sF b).toMul := by
  obtain ⟨Uₐ,U₀,U₁,hzero,hpole,cover,o,ho,L,zero,i,hi₀,complement,charts,
    eU,ioU,hU,zU,eV,ioV,hV,zV,eW,ioW,hW,zW,coord,vinj,nz,linear,axis,pos,neg,_⟩ := geom
  let pC := mapFieldPoints (L := ℂ) π
  ∃ (Uₐ U₀ U₁ : C.variety.left.Opens)
    (hzero : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀)
    (hpole : (-r).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁)
    (cover : ∀ a : E, a ≠ 0 → a + r ≠ 0 → a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ)
    (o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C U₀) (ho : o ≫ vectorOpenMap C U₀ = 1)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (i : Over.mk π.left ⟶ L) (_ : IsOpenImmersion i.left)
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : C.variety.left, ∃ O : C.variety.left.Opens, y ∈ O ∧ LineChart L zero O)
    (eU : 𝔸(Unit; Uₐ.toScheme) ⟶ L.left) (_ : IsOpenImmersion eU)
    (hU : eU ≫ L.hom = (𝔸(Unit; Uₐ.toScheme) ↘ Uₐ.toScheme) ≫ Uₐ.ι)
    (zU : homOfVector (𝟙 Uₐ.toScheme) (fun _ : Unit => 0) ≫ eU = Uₐ.ι ≫ zero)
    (eV : 𝔸(Unit; U₀.toScheme) ⟶ L.left) (_ : IsOpenImmersion eV)
    (hV : eV ≫ L.hom = (𝔸(Unit; U₀.toScheme) ↘ U₀.toScheme) ≫ U₀.ι)
    (zV : homOfVector (𝟙 U₀.toScheme) (fun _ : Unit => 0) ≫ eV = U₀.ι ≫ zero)
    (eW : 𝔸(Unit; U₁.toScheme) ⟶ L.left) (_ : IsOpenImmersion eW)
    (hW : eW ≫ L.hom = (𝔸(Unit; U₁.toScheme) ↘ U₁.toScheme) ≫ U₁.ι)
    (zW : homOfVector (𝟙 U₁.toScheme) (fun _ : Unit => 0) ≫ eW = U₁.ι ≫ zero)
    (coord : (Spec (.of ℂ) ⟶ L.left) → ℂ)
    (vinj : ∀ y z : G, pC y = pC z → coord (y.toMul.left ≫ i.left) = coord (z.toMul.left ≫ i.left) →
      y.toMul.left ≫ i.left = z.toMul.left ≫ i.left)
    (nz : ∀ y : G, coord (y.toMul.left ≫ i.left) ≠ 0)
    (linear : ∀ y : G, ∃ c : ℂ, ∀ z : G, pC z = 0 →
      coord ((y+z).toMul.left ≫ i.left) = c * coord (z.toMul.left ≫ i.left))
    (axis : ∀ l : ℂˣ, coord ((unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left) = l)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀,
      coord (homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU) =
      coord (homOfVector (vectorOpenPoint C U₀ a k).left (fun _ : Unit => 1) ≫ eV) * markedPivotParam e a)
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁,
      coord (homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU) * markedPivotParam e (a+r) =
      coord (homOfVector (vectorOpenPoint C U₁ a k).left (fun _ : Unit => 1) ≫ eW)), True

theorem actionGeometricLine [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H ≃+ A) (π : T ⟶ C.variety) [IsMonHom π]
    {S R X Y ζ : ℂ → ℂ} (disc : Q484.HeightGrid.SlopeDisc S R X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (log : A → ℂ) (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    {lattice quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S lattice quasi)
    (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lattice a)

    (baseMap : A →+ E) (proj : ℂ →+ E) (lift : ∀ a, proj (log a) = baseMap a)
    (emb : Function.Injective baseMap)
    (hq : q ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    (mul : ∀ a b : Additive Fˣ, unitPoint K F Unit (fun _ => a+b) ≫ inc =
      (unitPoint K F Unit (fun _ => a) ≫ inc) * (unitPoint K F Unit (fun _ => b) ≫ inc))
    (mulC : ∀ a b : Additive ℂˣ, unitPoint K ℂ Unit (fun _ => a+b) ≫ inc =
      (unitPoint K ℂ Unit (fun _ => a) ≫ inc) * (unitPoint K ℂ Unit (fun _ => b) ≫ inc))
    (base : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a)
    (per : ∀ a, proj (lattice a) = 0)
    {t₀ : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t₀ π 1)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (mem : ∀ z, S z ≠ 0 → (proj z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (proj z) (mem z hz) = ![X z,Y z / 2,1])
    (h₀ : (proj 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (proj 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (proj t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (proj t) h = ![2 * X t / Y t,1,2 / Y t])

    (geom : ActionCartierCharts π inc e (proj (log q))) :
    ∃ (O : C.variety.left.Opens) (sT : vectorOpen C O ⟶ T),
      sT ≫ π = vectorOpenMap C O ∧
      (∀ a : A, a ∉ ({0,q,-q} : Set A) → ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C O,
        φ (Additive.ofMul (u ≫ vectorOpenMap C O)) = a) ∧
      ∀ a c : A, a ∉ ({0,q,-q} : Set A) → c ∉ ({0,q,-q} : Set A) → a+c ∉ ({0,q,-q} : Set A) →
      ∀ u v w : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C O,
        φ (Additive.ofMul (u ≫ vectorOpenMap C O)) = a →
        φ (Additive.ofMul (v ≫ vectorOpenMap C O)) = c →
        φ (Additive.ofMul (w ≫ vectorOpenMap C O)) = a+c →
      ∃ m : Additive Fˣ, algebraMap F ℂ (m.toMul : F) = sigmaMultiply S (log a) (log c) (log q) ∧
        (Additive.ofMul (u ≫ sT) : V) + Additive.ofMul (v ≫ sT) =
          Additive.ofMul (w ≫ sT) + Additive.ofMul (unitPoint K F Unit (fun _ => m) ≫ inc) := by
  obtain ⟨Uₐ,U₀,U₁,hzero,hpole,cover,o,ho,L,zero,i,hi₀,complement,charts,
    eU,ioU,hU,zU,eV,ioV,hV,zV,eW,ioW,hW,zW,coord,vinj,nz,linear,axis,pos,neg,_⟩ := geom
  let p := mapFieldPoints (L := F) π
  let pC := mapFieldPoints (L := ℂ) π
  obtain ⟨κC,hi⟩ := MarkedProjectionData.hpKernelChoice π inc sq pC (fun _ => rfl)
    (unitPoint K ℂ Unit) unitPoint_bijective mulC
  have ax : ∀ l : ℂˣ, coord ((chartInclusion pC κC (Additive.ofMul l)).toMul.left ≫ i.left) = l := by
    intro l
    change coord ((κC.symm (Additive.ofMul l)).val.toMul.left ≫ i.left) = _
    rw [hi,axis]
  let sT := actionNormalize (action_local_over_unit π i complement charts eU hU zU).exists.choose
      (o ≫ (action_local_over_unit π i complement charts eV hV zV).exists.choose)

  obtain ⟨hsT,ground⟩ := markedSelfSelected (C:=C) Vec e he s c g₂ data g₃ u rep D φK P inj compat
    sur originPt hA π log realize lift hq inc κK hiK pC κC hi sq (fun _ => rfl) Uₐ U₀ U₁
    hzero hpole cover o ho i complement charts eU hU zU eV hV zV eW hW zW coord vinj nz linear ax pos neg
  refine ⟨Uₐ,sT,hsT,ground,?_⟩
  obtain ⟨h₀,p₀⟩ := markedSelfArchCoords e u rep data.projC
  have mem (z : ℂ) (hz : data.S z ≠ 0) := (data.chart z (mt (data.hz z).mpr hz)).choose
  have coords := fun z hz => (data.chart z (mt (data.hz z).mpr hz)).choose_spec
  intro F _ _ _ _ _ A _ DF φ injF mark hnF logF realizeF baseMap liftF emb baseF heq mulF p
  obtain ⟨κ,hk⟩ := MarkedProjectionData.hpKernelChoice π inc sq p (fun _ => rfl)
    (unitPoint K F Unit) unitPoint_bijective mulF
  rw [← heq] at hpole cover neg
  refine ⟨κ,hk,?_⟩
  exact (markedFixedLine (C:=C) (F:=F) DF (φ mark) φ π p (fun _=>rfl) κ mark injF rfl
    data.disc data.h.simple logF realizeF data.h (markedSelfFund data.Λ data.periods data.eq)
    baseMap data.projC liftF emb hnF inc hk pC κC hi baseF (markedLatticeZero data.h data.projC data.hz)
    sq data.hz e he mem coords h₀ p₀ (markedPivotNear e data.h data.projC mem coords) (fun _=>rfl)
    Uₐ U₀ U₁ hzero hpole cover o ho i complement charts eU hU zU eV hV zV eW hW zW
    coord vinj nz linear ax pos neg).2
#print axioms actionSharedLine
end Q484.HeightFull
