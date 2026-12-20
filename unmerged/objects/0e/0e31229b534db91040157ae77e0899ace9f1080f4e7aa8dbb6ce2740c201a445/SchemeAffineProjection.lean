import Q484.HeightComplex.SchemeAffineDatum
import Q484.Geometry.Universal
import Q484.Geometry.MonHom
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Local
open Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2800000

variable {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F]
    [Algebra F ℂ] [Algebra K ℂ] [IsScalarTower K F ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (W : WeierstrassCurve.Affine K)
    (φ : A.pointsOver F →+ Point (W.baseChange F))
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)

    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (X Y : ℂ → ℂ)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1])
    (u : ℂ →+ Point ((W.baseChange F).baseChange ℂ))
    (aff : ∀ z ∉ L.lattice, ∃ h, u z = Point.some (X z) (Y z/2) h)
    (zero : ∀ z ∈ L.lattice, u z = 0)
    (compat : ∀ (v : A.pointsOver F) z,
      l z = restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) v →
      complexPointEmbedding W F (φ v) = u z)
    (inj : Function.Injective φ)
    {I : Type} {J : I → Type} {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (E : VectorExtension A) (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    (mark : ∀ i, J i → A.points)

local instance projectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive

theorem schemeAffineProjection :
    let D := schemeAffineDatum e W φ L l surj hz mem X Y coords u aff zero compat inj
      (fun i => liftV i ≫ E.projection) (fun _ => inferInstance) mark
    D.base = (fun z i => E.project _ (mapFieldPoints (liftV i) z)) ∧
    D.affine = ⇑φ ∧
    D.marks = (fun i j => restrictPoints A.variety (fieldPointArrow K F) (mark i j)) := by
  intro D
  refine ⟨?_,schemeAffineDatum_model e W φ L l surj hz mem X Y coords u aff zero compat inj
    (fun i => liftV i ≫ E.projection) (fun _ => inferInstance) mark,rfl⟩
  funext z i
  exact congrArg Additive.ofMul (Category.assoc z.toMul (liftV i) E.projection).symm

#print axioms schemeAffineProjection
end Q484.Height
