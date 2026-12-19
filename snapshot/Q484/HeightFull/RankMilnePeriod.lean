import Q484.JointCrystal.Entry75ReferencePresentation
namespace Q484.HeightFull
open Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 1800000

def RankMilnePeriodSource : Prop :=
  entry75LatticeExistence ∧ entry75ShortUniformization

theorem rankMilnePeriod (source : RankMilnePeriodSource)
    (E : WeierstrassCurve.Affine ℂ) [E.IsElliptic] :
    ∃ (L : PeriodPair) (π : ℂ →+ E.Point),
      L.g₂ = E.c₄/12 ∧ L.g₃ = E.c₆/216 ∧ Function.Surjective π ∧
      (∀ z, π z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z, z ∉ L.lattice → ∃ x y h, π z = .some x y h ∧
        x + E.b₂/12 = L.weierstrassP z ∧ 2*y + E.a₁*x + E.a₃ = L.derivWeierstrassP z := by
  obtain ⟨L,h₂,h₃⟩ := source.1 _ _ (entry75LongDiscriminant E)
  obtain ⟨π,surj,ker,coord⟩ := entry75ShortCover source.2 _ _ L h₂ h₃
  obtain ⟨u,onto,hu,aff⟩ := entry75LongExp E π L surj ker
    (fun z hz => ⟨entry75ShortNonsingularOfLong E L h₂ h₃ z hz,coord z hz _⟩)
  refine ⟨L,u,h₂,h₃,onto,hu,?_⟩
  intro z hz
  obtain ⟨h,eq⟩ := aff z hz
  refine ⟨_,_,h,eq,?_,?_⟩ <;> ring
#print axioms rankMilnePeriod
end Q484.HeightFull
