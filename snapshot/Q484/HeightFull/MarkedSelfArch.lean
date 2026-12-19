import Q484.HeightFull.MarkedArchSelected
import Q484.HeightFull.MarkedSelfModel
import Q484.HeightFull.MarkedSelfLine
import Q484.HeightComplex.MarkedSelfBase
import Q484.HeightComplex.MarkedSelfFund
import Q484.HeightComplex.MarkedSelfKernel
import Q484.HeightComplex.MarkedGroundInfinite
import Q484.HeightFull.MarkedSelfDescent
import Q484.HeightFull.MarkedUnitFixedLine
import Q484.HeightFull.MarkedUnitPivotNear
import Q484.HeightFull.MarkedUnitThreeGlobal
import Q484.HeightFull.MarkedUnitPivotParam
import Q484.HeightFull.MarkedThreeCharts
import Q484.HeightFull.MarkedFieldCover
import Q484.HeightFull.ActionCartierLine
import Q484.HeightFull.MarkedUnitFixedCartier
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
theorem markedSelfArch [NumberField K]
    (Vec : VectorExtension C)
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (s : ∀ i, standardObject C e i ⟶ Vec.total) (c g₂ : K)
    (data : MarkedArchClassical Vec e s c g₂) {A : Type} [AddCommGroup A]
    (D : SigmaExtension A K) (φK : BK →+ A) (P : BK)
    (sur : Function.Surjective φK) (originPt : A) (hA : addOrderOf originPt = 0)
    (π : T ⟶ C.variety) [IsMonHom π]

    (log : A → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    {W : Type} [AddCommGroup W] (f : E ≃+ W) (g : A →+ W)
    (lift : ∀ a, f (data.projC (log a)) = g a)
    (emb : Function.Injective g)
    (hq : (φK P) ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    (κK : (markedGroundMap π).ker ≃+ Additive Kˣ)
    (hiK : ∀ a, (κK.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc)
    (pC : G →+ E) (κC : pC.ker ≃+ Additive ℂˣ)
    (hi : ∀ a, (κC.symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ inc)
    (base : ∀ a, f.symm (g (φK a)) = restrictPoints C.variety (fieldPointArrow K ℂ) a)

    {t₀ : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t₀ π 1)
    (h₀ : (data.projC 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (data.projC 0) h₀ = ![0,1,0])
    (hpC : ∀ y, (pC y).toMul = y.toMul ≫ π)
    (Uₐ U₀ U₁ : C.variety.left.Opens)
    (hzero : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀)
    (hpole : (-data.projC (log (φK P))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁)
    (cover : ∀ a : E, a ≠ 0 → a + data.projC (log (φK P)) ≠ 0 → a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ)
    (o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C U₀) (ho : o ≫ vectorOpenMap C U₀ = 1)
    {L : Over C.variety.left} {zero : C.variety.left ⟶ L.left}
    (i : Over.mk π.left ⟶ L) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : C.variety.left, ∃ U' : C.variety.left.Opens, y ∈ U' ∧ LineChart L zero U')
    (eU : 𝔸(Unit; Uₐ.toScheme) ⟶ L.left) [IsOpenImmersion eU]
    (hU : eU ≫ L.hom = (𝔸(Unit; Uₐ.toScheme) ↘ Uₐ.toScheme) ≫ Uₐ.ι)
    (zU : homOfVector (𝟙 Uₐ.toScheme) (fun _ : Unit => 0) ≫ eU = Uₐ.ι ≫ zero)
    (eV : 𝔸(Unit; U₀.toScheme) ⟶ L.left) [IsOpenImmersion eV]
    (hV : eV ≫ L.hom = (𝔸(Unit; U₀.toScheme) ↘ U₀.toScheme) ≫ U₀.ι)
    (zV : homOfVector (𝟙 U₀.toScheme) (fun _ : Unit => 0) ≫ eV = U₀.ι ≫ zero)
    (eW : 𝔸(Unit; U₁.toScheme) ⟶ L.left) [IsOpenImmersion eW]
    (hW : eW ≫ L.hom = (𝔸(Unit; U₁.toScheme) ↘ U₁.toScheme) ≫ U₁.ι)
    (zW : homOfVector (𝟙 U₁.toScheme) (fun _ : Unit => 0) ≫ eW = U₁.ι ≫ zero)
    (coord : (Spec (.of ℂ) ⟶ L.left) → ℂ)
    (vinj : ∀ y z : G, pC y = pC z → coord (y.toMul.left ≫ i.left) = coord (z.toMul.left ≫ i.left) →
      y.toMul.left ≫ i.left = z.toMul.left ≫ i.left)
    (nz : ∀ y : G, coord (y.toMul.left ≫ i.left) ≠ 0)
    (linear : ∀ y : G, ∃ c : ℂ, ∀ z : G, pC z = 0 →
      coord ((y+z).toMul.left ≫ i.left) = c * coord (z.toMul.left ≫ i.left))
    (axis : ∀ l : ℂˣ, coord ((chartInclusion pC κC (Additive.ofMul l)).toMul.left ≫ i.left) = l)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀,
      coord (homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU) =
      coord (homOfVector (vectorOpenPoint C U₀ a k).left (fun _ : Unit => 1) ≫ eV) * markedPivotParam e a)
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁,
      coord (homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU) * markedPivotParam e (a+data.projC (log (φK P))) =
      coord (homOfVector (vectorOpenPoint C U₁ a k).left (fun _ : Unit => 1) ≫ eW)) :
    let sT := actionNormalize (action_local_over_unit π i complement charts eU hU zU).exists.choose
      (o ≫ (action_local_over_unit π i complement charts eV hV zV).exists.choose)
    sT ≫ π = vectorOpenMap C Uₐ ∧
    ∃ (t : BK → schemePoints T O) (ht : ∀ a, markedGroundMap π (t a) = a),
      (∀ b, b ≠ 0 → b ≠ P → b ≠ -P → ∃ u : O ⟶ vectorOpen C Uₐ,
        u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (t b).toMul) ∧
      ∀ a b, κK ⟨t a + t b - t (a+b), by
        change markedGroundMap π _ = 0; rw [map_sub,map_add,ht,ht,ht,sub_self]⟩ = D.μ (φK a) (φK b) (φK P) := by
  have mem (z : ℂ) (hz : data.S z ≠ 0) := (data.chart z (mt (data.hz z).mpr hz)).choose
  have lift' (a : A) : data.projC (log a) = (f.symm.toAddMonoidHom.comp g) a :=
    (f.eq_symm_apply).mpr (lift a)
  exact markedSelfModel (C := C) D φK P sur originPt hA π
    data.disc log realize data.h data.periods data.eq (f.symm.toAddMonoidHom.comp g)
    data.projC lift' (f.symm.injective.comp emb) hq inc κK hiK pC κC hi base sq data.hz
    e he mem (fun z hz => (data.chart z (mt (data.hz z).mpr hz)).choose_spec) h₀ p₀
    hpC Uₐ U₀ U₁ hzero hpole cover o ho i complement charts eU hU zU eV hV zV eW hW zW
    coord vinj nz linear axis pos neg
#print axioms markedSelfArch
end Q484.HeightFull
