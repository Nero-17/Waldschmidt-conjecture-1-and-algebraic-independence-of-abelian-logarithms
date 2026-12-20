import Q484.HeightFull.ActionLineAxis
import Q484.HeightFull.ActionChartOpens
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


theorem actionLocalLinear (π : T ⟶ C.variety) [IsMonHom π]
    (inc : schemeTorus K Unit ⟶ T)
    (e : C.variety.left ⟶ space (Fin 3) K) (r : E)
    (Uₐ U₀ U₁ : C.variety.left.Opens)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (i : Over.mk π.left ⟶ L) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : C.variety.left, ∃ O : C.variety.left.Opens, y ∈ O ∧ LineChart L zero O)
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
    (vinj : ∀ y z : G, mapFieldPoints (L := ℂ) π y = mapFieldPoints (L := ℂ) π z → coord (y.toMul.left ≫ i.left) = coord (z.toMul.left ≫ i.left) →
      y.toMul.left ≫ i.left = z.toMul.left ≫ i.left)
    (nz : ∀ y : G, coord (y.toMul.left ≫ i.left) ≠ 0)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀,
      coord (homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU) =
      coord (homOfVector (vectorOpenPoint C U₀ a k).left (fun _ : Unit => 1) ≫ eV) * markedPivotParam e a)
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁,
      coord (homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU) * markedPivotParam e (a+r) =
      coord (homOfVector (vectorOpenPoint C U₁ a k).left (fun _ : Unit => 1) ≫ eW))
    (B : Type*) [AddCommGroup B] [Module ℂ B]
    (origin : B ≃ₗ[ℂ] ℂ) (one : B) (rigid : origin one = 1)
    (point : ∀ z : G, mapFieldPoints (L := ℂ) π z = 0 → B)
    (eval : ∀ z : G, ∀ h : mapFieldPoints (L := ℂ) π z = 0, coord (z.toMul.left ≫ i.left) = origin (point z h))
    (Fiber : E → Type*) [∀ a, AddCommGroup (Fiber a)] [∀ a, Module ℂ (Fiber a)]
    (frame : ∀ a, Fiber a ≃ₗ[ℂ] ℂ)
    (vec : ∀ y : G, Fiber (mapFieldPoints (L := ℂ) π y))
    (mul : ∀ a, Fiber a →ₗ[ℂ] B →ₗ[ℂ] Fiber a)
    (unit : ∀ a x, mul a x one = x)
    (prod : ∀ y z : G, ∀ h : mapFieldPoints (L := ℂ) π z = 0,
      coord ((y+z).toMul.left ≫ i.left) =
        frame (mapFieldPoints (L := ℂ) π y) (mul _ (vec y) (point z h)))
    (axisVec : ℂˣ → B) (scale : ∀ l : ℂˣ, axisVec l = (l : ℂ) • one)
    (axisEval : ∀ l : ℂˣ, coord ((unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left) =
      origin (axisVec l)) :
    ActionLocalCartierCharts π inc e r Uₐ U₀ U₁ := by
  refine ⟨L,zero,i,inferInstance,complement,charts,eU,inferInstance,hU,zU,eV,inferInstance,hV,zV,
    eW,inferInstance,hW,zW,coord,vinj,nz,?_,?_,pos,neg,trivial⟩
  · intro y
    exact actionLineLinear (mapFieldPoints (L := ℂ) π) (fun z : G => coord (z.toMul.left ≫ i.left))
      origin one rigid point eval y (frame _) (vec y) (mul _) (unit _) (prod y)
  · exact actionLineAxis coord (fun l => (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left)
      origin one rigid axisVec scale axisEval

#print axioms actionLocalLinear
end Q484.HeightFull

