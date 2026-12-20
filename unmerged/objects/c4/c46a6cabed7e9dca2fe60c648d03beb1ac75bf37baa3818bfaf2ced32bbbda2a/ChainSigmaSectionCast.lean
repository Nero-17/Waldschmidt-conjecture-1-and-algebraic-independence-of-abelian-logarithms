import Q484.HeightFull.MarkedArchInclInj
import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.SingleCrystal.ChainVectorSection
import Q484.HeightFull.GridAffineValue
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [CharZero F] [DecidableEq F]
    [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1)
set_option quotPrecheck false
local notation "W" => (markedShort g₂ g₃)
local notation "τ" => (IsScalarTower.toAlgHom K F ℂ)

private theorem sectionQuotientCompare {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (p : ℂ →+ U) (q : ℂ →+ V) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ z, p z = 0 ↔ q z = 0) : ∃ ρ : U ≃+ V, ∀ z, ρ (p z) = q z := by
  choose r hr using hp
  have eq (a b : ℂ) : p a = p b ↔ q a = q b := by
    simpa only [map_sub,sub_eq_zero] using h (a-b)
  let f : U →+ V := {
    toFun := fun a => q (r a)
    map_zero' := (h _).mp (hr 0)
    map_add' := fun a b => by rw [← map_add]; exact (eq _ _).mp (by rw [map_add,hr,hr,hr]) }
  have law (z : ℂ) : f (p z) = q z := (eq _ _).mp (hr _)
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩,law⟩
  · intro a b hab
    exact (hr a).symm.trans (((eq _ _).mpr hab).trans (hr b))
  · intro b
    obtain ⟨z,rfl⟩ := hq b
    exact ⟨_,law z⟩

include inj compat in
theorem chainSigmaSectionCast
    (u : ℂ →+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ)) (onto : Function.Surjective u)
    (aff : ∀ z, D.S z ≠ 0 → ∃ he, u z = Point.some (D.X z) (D.Y z/2) he)
    (zeroes : ∀ z, D.S z = 0 ↔ u z = 0) :
    ∃ ρ : M.A.pointsOver ℂ ≃+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ),
      (∀ z, ρ (D.projC z) = u z) ∧
      ∀ y, ρ (restrictPoints M.A.variety (changeArrow τ) y) = complexPointEmbedding W F (φ y) := by
  obtain ⟨ρ,law⟩ := sectionQuotientCompare D.projC u D.onto onto
    (fun z => (D.hz z).symm.trans (zeroes z))
  refine ⟨ρ,law,?_⟩
  intro y
  by_cases hy : y = 0
  · rw [hy,map_zero,map_zero,map_zero,map_zero]
  obtain ⟨z,hz⟩ := D.onto (restrictPoints M.A.variety (changeArrow τ) y)
  rw [← hz,law]
  have hn := (map_ne_zero_iff _ (markedArchInclInj M.A τ)).mpr hy
  obtain ⟨he,hu⟩ := aff z (fun h => hn (hz.symm.trans ((D.hz z).mp h)))
  have hc := D.chart z (hz.symm ▸ hn)
  rw [hz] at hc
  obtain ⟨hy',heq⟩ := hc
  cases hφ : φ y with
  | zero => exact ((map_ne_zero_iff φ inj).mpr hy hφ).elim
  | some a b h =>
    obtain ⟨mem,hc'⟩ := compat y a b h hφ
    have hxy : ![D.X z,D.Y z/2,1] = ![algebraMap F ℂ a,algebraMap F ℂ b,1] := by
      rw [← heq]
      funext j
      have hv : τ (pivotRatios M.e 2 y mem j) =
          pivotRatios M.e 2 (restrictPoints M.A.variety (changeArrow τ) y) hy' j :=
        change_eval τ _ y.toMul mem hy' _
      rw [← hv,hc']
      fin_cases j <;> simp <;> rfl
    have hx : D.X z = algebraMap F ℂ a := congrFun hxy 0
    have hb : D.Y z/2 = algebraMap F ℂ b := congrFun hxy 1
    rw [hu]
    change Point.some (D.X z) (D.Y z/2) he = Point.some (algebraMap F ℂ a) (algebraMap F ℂ b) _
    simp only [Point.some.injEq]; exact ⟨hx,hb⟩
#print axioms chainSigmaSectionCast
end
end Q484.JointCrystal.ManyNodeVectorModel
