import Q484.HeightFull.VectorPlaneRealization
import Q484.JointCrystal.CurveComplexPresentation
namespace Q484.HeightFull
open Q484.AddChange Q484.AddSection Q484.Local Q484.JointCrystal Q484.Geometry Q484.HeightGrid Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F]
  [Algebra F ℂ] [Algebra K ℂ] {W : WeierstrassCurve.Affine K} (r : CurvePresentation W F)
noncomputable def vectorPresentationLog : ℂ →+ r.A.pointsOver ℂ :=
  r.c.symm.toAddMonoidHom.comp r.exp

theorem vectorPresentationLogSpec (L : PeriodPair)
    (lat : ∀ z, z ∈ L.lattice ↔ ∃ v, r.Λ v = z)
    {S : ℂ → ℂ} (zeroes : ∀ z, S z = 0 ↔ r.exp z = 0) :
    let l := vectorPresentationLog r
    Function.Surjective l ∧ (∀ z, S z = 0 ↔ l z = 0) ∧
      (∀ z, l z = 0 ↔ z ∈ L.lattice) ∧ (∀ z, l z = 0 ↔ ∃ v, r.Λ v = z) := by
  intro l
  have eq (z : ℂ) : l z = 0 ↔ r.exp z = 0 := by
    change r.c.symm (r.exp z) = 0 ↔ _
    exact map_eq_zero_iff _ r.c.symm.injective
  exact ⟨r.c.symm.surjective.comp r.hexp,fun z => (zeroes z).trans (eq z).symm,
    fun z => (eq z).trans ((r.exactness z).trans (lat z).symm),
    fun z => (eq z).trans (r.exactness z)⟩

theorem vectorPresentationCoordinates (e : r.A.variety.left ⟶ space (Fin 3) K)
    (L : PeriodPair) (lat : ∀ z, z ∈ L.lattice ↔ ∃ v, r.Λ v = z)
    {X Y : ℂ → ℂ}
    (aff : ∀ z, r.exp z ≠ 0 → ∃ h, r.exp z = .some (X z) (Y z/2) h)
    (chart : ∀ y : r.A.pointsOver ℂ, ∀ x b h, r.c y = .some x b h →
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 y hy = ![x,b,1]) :
    let l := vectorPresentationLog r
    ∃ mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
      ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1] := by
  intro l
  have spec (z : ℂ) (hn : z ∉ L.lattice) : ∃ hy : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 (l z) hy = ![X z,Y z / 2,1] := by
    obtain ⟨h,he⟩ := aff z (mt ((r.exactness z).trans (lat z).symm).mp hn)
    exact chart (l z) _ _ h ((r.c.apply_symm_apply (r.exp z)).trans he)
  choose mem coord using spec
  exact ⟨mem,coord⟩
#print axioms vectorPresentationLogSpec
#print axioms vectorPresentationCoordinates
end Q484.HeightFull


