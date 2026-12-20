import Q484.JointCrystal.Entry75ReferencePresentation
import Q484.HeightFull.MarkedComplexEmbed
namespace Q484.HeightFull
open Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical PeriodPair
set_option maxHeartbeats 1500000

theorem actionArchExp (lattice : entry75LatticeExistence)
    (uniform : entry75ShortUniformization)
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic] :
    ∃ p : PeriodPair, ∃ exp : ℂ →+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.Point,
      Function.Surjective exp ∧ (∀ z, exp z = 0 ↔ z ∈ p.lattice) ∧
      ∀ z ∉ p.lattice, ∃ h, exp z = .some (℘[p] z) (℘'[p] z / 2) h := by
  haveI : (markedShort (algebraMap K ℂ g₂) (algebraMap K ℂ g₃)).IsElliptic := by
    rw [← markedComplexCurve (F := K)]
    constructor
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.IsElliptic.isUnit (W := markedShort g₂ g₃)).map
      (algebraMap K K)).map (algebraMap K ℂ)
  rw [markedComplexCurve (F := K)]
  have disc : (algebraMap K ℂ g₂)^3 - 27*(algebraMap K ℂ g₃)^2 ≠ 0 := by
    have he : (algebraMap K ℂ g₂)^3 - 27*(algebraMap K ℂ g₃)^2 =
        (markedShort (algebraMap K ℂ g₂) (algebraMap K ℂ g₃)).Δ := by
      simp only [markedShort, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    exact he.trans_ne (markedShort _ _).isUnit_Δ.ne_zero
  obtain ⟨p,h₂,h₃⟩ := lattice _ _ disc
  obtain ⟨exp,surj,ker,aff⟩ := entry75ShortCover uniform _ _ p h₂ h₃
  exact ⟨p,exp,surj,ker,fun z hz =>
    ⟨entry75ShortNonsingular p h₂ h₃ z hz,aff z hz _⟩⟩

#print axioms actionArchExp
end Q484.HeightFull

