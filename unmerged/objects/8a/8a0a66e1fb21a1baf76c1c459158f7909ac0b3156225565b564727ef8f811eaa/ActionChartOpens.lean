import Q484.HeightFull.ActionGeometricLine
import Q484.HeightFull.ActionThreeOpens
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology


def ActionLocalCartierCharts (π : T ⟶ C.variety) [IsMonHom π]
    (inc : schemeTorus K Unit ⟶ T)
    (e : C.variety.left ⟶ space (Fin 3) K) (r : E)
    (Uₐ U₀ U₁ : C.variety.left.Opens) : Prop :=
  let pC := mapFieldPoints (L := ℂ) π
  ∃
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

theorem actionChartOpens (π : T ⟶ C.variety) [IsMonHom π]
    (inc : schemeTorus K Unit ⟶ T)
    (e : C.variety.left ⟶ space (Fin 3) K) (r : E)
    (x : schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (hx : restrictPoints C.variety (fieldPointArrow K ℂ) x = r) (hr : r ≠ 0)
    (P : C.variety.left.Opens) (hP : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P)
    (data : ∀ Uₐ U₀ U₁ : C.variety.left.Opens,
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ ↔ a ≠ 0 ∧ a+r ≠ 0) →
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀ ↔
        a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ∧ a+r ≠ 0) →
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁ ↔
        (a+r).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ∧ a ≠ 0) →
      ActionLocalCartierCharts π inc e r Uₐ U₀ U₁) :
    ActionCartierCharts π inc e r := by
  obtain ⟨Uₐ,U₀,U₁,ha,h₀,h₁,hzero,hpole,o,ho⟩ := actionThreeOpens C x r hx hr P hP
  exact ⟨Uₐ,U₀,U₁,hzero,hpole,fun a h k => (ha a).mpr ⟨h,k⟩,o,ho,data Uₐ U₀ U₁ ha h₀ h₁⟩

#print axioms actionChartOpens
end Q484.HeightFull
