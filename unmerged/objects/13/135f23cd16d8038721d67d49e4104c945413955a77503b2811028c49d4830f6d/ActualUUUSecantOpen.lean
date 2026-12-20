import Q484.HeightFull.ActualUUUSecant
import Q484.HeightFull.ActualUUVBase
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "σ" => A.variety.hom
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "T" => (Over.mk (fieldSpecMap K ℂ))
variable {U V : A.variety.left.Opens}
  {i : 𝔸(Unit; U.toScheme) ⟶ E} {j : 𝔸(Unit; V.toScheme) ⟶ E}
  {uniform : ℂ → A.pointsOver ℂ}

open CartesianMonoidalCategory

theorem actualUUUSecantOpen {L : (pullback σ σ).Opens}
    (f g : L.toScheme ⟶ U.toScheme)
    (hf : f ≫ U.ι = L.ι ≫ pullback.fst σ σ)
    (hg : g ≫ U.ι = L.ι ≫ pullback.snd σ σ)
    (ξ yCoord : Γ(U.toScheme,⊤)) :
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection U V σ B),
      p ≫ L.ι = B.ι ∧ c.first = .inl (p ≫ f) ∧ c.secondInput = .inl (p ≫ g) ∧
      c.value * ((p ≫ g).appTop ξ-(p ≫ f).appTop ξ) =
        (p ≫ f).appTop yCoord-(p ≫ g).appTop yCoord ∧
      ∀ w : Spec (.of ℂ) ⟶ L.toScheme,
        picGeoComplexRing ((w ≫ f).appTop ξ) ≠ picGeoComplexRing ((w ≫ g).appTop ξ) →
        ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = w ≫ L.ι := by
  let D := g.appTop ξ-f.appTop ξ
  obtain ⟨B,p,hp,mem,unit⟩ := actualUUVBasic L D
  obtain ⟨c,hc,hd,he⟩ := actualUUUSecantCorrection (V:=V) (A:=A) (p ≫ f) (p ≫ g)
    (by rw [Category.assoc,hf,← Category.assoc,hp])
    (by rw [Category.assoc,hg,← Category.assoc,hp]) ξ yCoord (by
      simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,← map_sub]
      exact unit)
  refine ⟨B,p,c,hp,hc,hd,he,?_⟩
  intro w ne
  have nz : picGeoComplexRing (w.appTop D) ≠ 0 := by
    simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply] at ne
    unfold D
    rw [map_sub,map_sub]
    exact sub_ne_zero.mpr ne.symm
  have hu : IsUnit (w.appTop D) := by
    rw [← picGeoComplexRing.symm_apply_apply (w.appTop D)]
    exact
      (isUnit_iff_ne_zero.mpr nz).map picGeoComplexRing.symm.toRingHom
  have incl : Set.range (w ≫ L.ι) ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    apply mem (w z)
    change z ∈ w ⁻¹ᵁ L.toScheme.basicOpen D
    rw [Scheme.preimage_basicOpen_top]
    apply ((Spec (.of ℂ)).mem_basicOpen (w.appTop D) z (by trivial)).mpr
    exact hu.map ((Spec (.of ℂ)).presheaf.germ ⊤ z (by trivial)).hom
  exact ⟨_,IsOpenImmersion.lift_fac B.ι (w ≫ L.ι) incl⟩

#print axioms actualUUUSecantOpen
end Q484.HeightFull

