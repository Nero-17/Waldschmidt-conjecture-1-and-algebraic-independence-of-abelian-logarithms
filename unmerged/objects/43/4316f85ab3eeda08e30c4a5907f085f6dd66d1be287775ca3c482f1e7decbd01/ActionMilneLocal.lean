import Q484.HeightFull.ActionLocalLinear
import Q484.HeightFull.ActionMilneCoordinate
import Q484.HeightFull.ActionMilneExtend
import Q484.HeightFull.ActionMilneTransition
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


theorem actionMilneLocal (π : T ⟶ C.variety) [IsMonHom π]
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

    (M : E → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (dim : ∀ a, Module.finrank ℂ (M a) = 1)
    (raw : ∀ a, M a → (Spec (.of ℂ) ⟶ L.left))
    (inj : Function.Injective (fun p : Σ a, M a => raw p.1 p.2))
    (one : M 0) (hne : one ≠ 0)
    (rep : ∀ y : G, ∀ a, mapFieldPoints (L:=ℂ) π y = a →
      ∃ v : M a, v ≠ 0 ∧ y.toMul.left ≫ i.left = raw a v)
    (mul : ∀ a, M a →ₗ[ℂ] M 0 →ₗ[ℂ] M a)
    (unit : ∀ a v, mul a v one = v)
    (prod : ∀ y z : G, ∀ a (v : M a) (w : M 0), y.toMul.left ≫ i.left = raw a v →
      z.toMul.left ≫ i.left = raw 0 w → (y+z).toMul.left ≫ i.left = raw a (mul a v w))
    (axis : ∀ l : ℂˣ, (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left =
      raw 0 ((l : ℂ) • one))
    (I J : E → Type) [∀ a, AddCommGroup (I a)] [∀ a, Module ℂ (I a)]
    [∀ a, AddCommGroup (J a)] [∀ a, Module ℂ (J a)]
    (tensor : ∀ a, (I a →ₗ[ℂ] ℂ) →ₗ[ℂ] J a →ₗ[ℂ] M a)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀,
      ∃ (old new : I a ≃ₗ[ℂ] ℂ) (b : J a), new.symm 1 = markedPivotParam e a • old.symm 1 ∧
        homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU = raw a (tensor a old.toLinearMap b) ∧
        homOfVector (vectorOpenPoint C U₀ a k).left (fun _ : Unit => 1) ≫ eV = raw a (tensor a new.toLinearMap b))
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁,
      ∃ (d : I a →ₗ[ℂ] ℂ) (old new : J a), new = markedPivotParam e (a+r) • old ∧
        homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU = raw a (tensor a d old) ∧
        homOfVector (vectorOpenPoint C U₁ a k).left (fun _ : Unit => 1) ≫ eW = raw a (tensor a d new)) :
    ActionLocalCartierCharts π inc e r Uₐ U₀ U₁ := by
  obtain ⟨f,hf⟩ := actionMilneCoordinate M dim 0 one hne
  obtain ⟨coord,hcoord⟩ := actionMilneExtend M raw inj f
  let p := mapFieldPoints (L:=ℂ) π
  choose vec nvec eval using fun y : G => rep y (p y) rfl
  choose point _ eval0 using fun z : G => fun h : p z = 0 => rep z 0 h
  refine actionLocalLinear π inc e r Uₐ U₀ U₁ L zero i complement charts eU hU zU eV hV zV
    eW hW zW coord ?_ ?_ ?_ ?_ (M 0) (f 0) one hf point ?_ M f vec mul unit ?_
    (fun l => (l : ℂ) • one) (fun _ => rfl) ?_
  · intro y z he h
    obtain ⟨v,_,hv⟩ := rep y (p z) he
    rw [hv,eval z,hcoord,hcoord] at h
    rw [hv,eval z,(f _).injective h]
  · intro y
    rw [eval y,hcoord]
    exact (map_ne_zero_iff (f _) (f _).injective).mpr (nvec y)
  · intro a h k
    obtain ⟨old,new,b,change,hu,hv⟩ := pos a h k
    rw [hu,hv,hcoord,hcoord]
    exact actionMilnePos (tensor a) (f a) old.toLinearMap new.toLinearMap b _
      (actionCartierDual old new _ change)
  · intro a h k
    obtain ⟨d,old,new,change,hu,hw⟩ := neg a h k
    rw [hu,hw,hcoord,hcoord]
    exact actionMilneNeg (tensor a) (f a) d old new _ change
  · intro z h
    rw [eval0 z h,hcoord]
  · intro y z h
    rw [prod y z _ _ _ (eval y) (eval0 z h),hcoord]
  · intro l
    rw [axis,hcoord]
#print axioms actionMilneLocal
end Q484.HeightFull
