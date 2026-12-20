import Q484.HeightFull.VectorOpenPivotGerm
import Q484.HeightFull.VectorOpenTower
import Q484.HeightFull.VectorOpenSmooth
import Q484.HeightFull.VectorOpenRatioEq

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option quotPrecheck false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (V : A.variety.left.Opens)
local notation "O" => (e ⁻¹ᵁ U K 1)
local notation "Y₀" => (vectorOpen A O)
local notation "V₀" => (vectorOpen A V)

theorem vectorPlaneSmooth (hV : V ≤ O)
    (u : ℂ → A.pointsOver ℂ) {S D X Y ζ : ℂ → ℂ} (d : SlopeDisc S D X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (h₀ : (u 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O)
    (p₀ : pivotRatios e 1 (u 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O,
        pivotRatios e 1 (u t) h = ![2 * X t / Y t,1,2 / Y t])
    (a₄ a₆ : K) :
    letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
    let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
    let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
    let h := 1 - algebraMap K Γ((O).toScheme,⊤) a₄ * s * w - algebraMap K Γ((O).toScheme,⊤) a₆ * w^2
    V = (O).ι ''ᵁ ((O).toScheme.basicOpen h) →
    Algebra.adjoin K ({s,w} : Set Γ((O).toScheme,⊤)) = ⊤ →
    ∀ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ V₀),
      (∀ᶠ z in 𝓝 (0 : ℂ), y z ≫ vectorOpenMap A V = (u z).toMul) →
      ∀ f, AnalyticAt ℂ (fun z => ev (y z) f) 0 := by
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
  intro s w h eV gen y hy
  letI := vectorOpenAlgebra V₀
  letI : Algebra Γ((O).toScheme,⊤) Γ((V₀).left,⊤) := (vectorOpenLE A hV).left.appTop.hom.toAlgebra
  obtain ⟨tower,loc,_⟩ := vectorOpenTower A O V hV (hyperplane_affine e 1) h eV
  letI : IsLocalization.Away h Γ((V₀).left,⊤) := loc
  letI : IsScalarTower K Γ((O).toScheme,⊤) Γ((V₀).left,⊤) := tower
  obtain ⟨x,b,_,hx,hb,_,_,_,_,_,evs⟩ := vectorOpenPivotGerm e u d simple h₀ p₀ near a₄ a₆
  have he : ∀ᶠ z in 𝓝 (0 : ℂ),
      ev (y z) ((vectorOpenLE A hV).left.appTop s) = x z ∧
      ev (y z) ((vectorOpenLE A hV).left.appTop w) = b z := by
    filter_upwards [hy,evs] with z hz ez
    obtain ⟨_,hm,ex,eb⟩ := ez
    have eq : y z ≫ vectorOpenLE A hV = vectorOpenPoint A O (u z) hm := by
      apply vectorOpenPoint_unique
      rw [Category.assoc,show vectorOpenLE A hV ≫ vectorOpenMap A O = vectorOpenMap A V from
        Over.OverMorphism.ext (Scheme.homOfLE_ι A.variety.left hV),hz]
    change ev (y z ≫ vectorOpenLE A hV) s = x z ∧ ev (y z ≫ vectorOpenLE A hV) w = b z
    rw [eq]
    rw [vectorOpenRatioEq] at ex eb
    exact ⟨ex,eb⟩
  have compat (k : K) : baseConstant V₀ k =
      algebraMap Γ((O).toScheme,⊤) Γ((V₀).left,⊤) (algebraMap K Γ((O).toScheme,⊤) k) :=
    IsScalarTower.algebraMap_apply K Γ((O).toScheme,⊤) Γ((V₀).left,⊤) k
  letI : Algebra K Γ((V₀).left,⊤) := sectionAlgebra (A := V₀) ⊤
  letI : IsScalarTower K Γ((O).toScheme,⊤) Γ((V₀).left,⊤) := by
    apply IsScalarTower.of_algebraMap_eq
    intro k
    rw [← compat]
    change (V₀).hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of K)).inv k) = baseConstant V₀ k
    erw [Scheme.Hom.appLE_eq_app (V₀).hom (U := ⊤)]
    rfl
  exact vectorOpenSmooth V₀ s w h gen y (hx.congr (he.mono fun _ eq => eq.1.symm))
    (hb.congr (he.mono fun _ eq => eq.2.symm))

#print axioms vectorPlaneSmooth
end Q484.HeightFull
