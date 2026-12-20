import Q484.JointCrystal.Entry75FromShort
import Q484.JointCrystal.Entry75ShortNonsingular
import Q484.JointCrystal.Entry75LongDiscriminant
import Q484.JointCrystal.Entry75OrientedPeriods
import Q484.JointCrystal.CurveComplexPresentation
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Geometry WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj PeriodPair
set_option maxHeartbeats 2000000
noncomputable section

/-- DLMF 23.3(i), immediately following (23.3.7). -/
def entry75LatticeExistence : Prop :=
  ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 →
    ∃ p : PeriodPair, p.g₂ = g₂ ∧ p.g₃ = g₃

/-- MIT 18.783 (Spring 2021), Theorem 15.1, with affine y = Y/2. -/
def entry75ShortUniformization : Prop :=
  ∀ p : PeriodPair, ∃ e : (ℂ ⧸ p.lattice.toAddSubgroup) ≃+ (markedShort p.g₂ p.g₃).Point,
    ∀ z ∉ p.lattice, ∀ hn : (markedShort p.g₂ p.g₃).Nonsingular (℘[p] z) (℘'[p] z / 2),
      e (QuotientAddGroup.mk' p.lattice.toAddSubgroup z) = .some _ _ hn

theorem entry75ShortCover (uniform : entry75ShortUniformization)
    (g₂ g₃ : ℂ) (p : PeriodPair) (h₂ : p.g₂ = g₂) (h₃ : p.g₃ = g₃) :
    ∃ π : ℂ →+ (markedShort g₂ g₃).Point, Function.Surjective π ∧
      (∀ z, π z = 0 ↔ z ∈ p.lattice) ∧
      ∀ z ∉ p.lattice, ∀ hn : (markedShort g₂ g₃).Nonsingular (℘[p] z) (℘'[p] z / 2),
        π z = .some _ _ hn := by
  subst g₂
  subst g₃
  obtain ⟨e,he⟩ := uniform p
  refine ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' p.lattice.toAddSubgroup),
    e.surjective.comp (QuotientAddGroup.mk'_surjective _),?_,he⟩
  intro z
  change e (QuotientAddGroup.mk' p.lattice.toAddSubgroup z) = 0 ↔ _
  rw [← map_zero e, e.injective.eq_iff]
  exact QuotientAddGroup.eq_zero_iff _

theorem entry75ReferencePresentation (lattice : entry75LatticeExistence)
    (uniform : entry75ShortUniformization)
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Algebra K ℂ]
    (W₀ : WeierstrassCurve.Affine K) [((W₀.baseChange L).baseChange ℂ).toAffine.IsElliptic]
    (A : AbelianVariety K) (b : A.pointsOver L ≃+ (W₀.baseChange L).Point)
    (c : A.pointsOver ℂ ≃+ ((W₀.baseChange L).baseChange ℂ).Point) :
    ∃ reference : CurvePresentation W₀ L, reference.A = A ∧ HEq reference.b b ∧ HEq reference.c c ∧
      ∃ pp : PeriodPair, Set.range reference.Λ = (pp.lattice : Set ℂ) ∧
      0 < (reference.Λ (1,0) / reference.Λ (0,1)).im ∧
      ∀ v ∉ pp.lattice, ∃ hn : (markedShort (((W₀.baseChange L).baseChange ℂ).c₄/12)
        (((W₀.baseChange L).baseChange ℂ).c₆/216)).Nonsingular (℘[pp] v) (℘'[pp] v / 2),
        entry75ShortEquiv ((W₀.baseChange L).baseChange ℂ) (reference.exp v) = .some _ _ hn := by
  let W := (W₀.baseChange L).baseChange ℂ
  obtain ⟨pp,h₂,h₃⟩ := lattice _ _ (entry75LongDiscriminant W)
  obtain ⟨π,surj,ker,coord⟩ := entry75ShortCover uniform _ _ pp h₂ h₃
  obtain ⟨Λ,inj,periods,orient⟩ := entry75OrientedPeriods pp
  let e := entry75ShortEquiv W
  have exactness : ∀ v, e.symm (π v) = 0 ↔ ∃ z, Λ z = v := by
    intro v
    rw [← map_zero e.symm,e.symm.injective.eq_iff,ker]
    change v ∈ (pp.lattice : Set ℂ) ↔ v ∈ Set.range Λ
    rw [periods]
  refine ⟨⟨A,b,c,e.symm.toAddMonoidHom.comp π,Λ,e.symm.surjective.comp surj,inj,exactness⟩,
    rfl, HEq.rfl, HEq.rfl, pp, periods, orient, ?_⟩
  intro v hv
  refine ⟨entry75ShortNonsingularOfLong W pp h₂ h₃ v hv,?_⟩
  change e (e.symm (π v)) = _
  rw [e.apply_symm_apply]
  exact coord v hv _
#print axioms entry75ShortCover
#print axioms entry75ReferencePresentation
end
end Q484.JointCrystal

