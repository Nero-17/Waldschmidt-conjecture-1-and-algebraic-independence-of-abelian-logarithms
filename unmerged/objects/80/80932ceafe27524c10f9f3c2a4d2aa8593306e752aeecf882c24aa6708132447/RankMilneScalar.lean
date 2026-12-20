import Q484.JointCrystal.Entry75FromShort
import Q484.JointCrystal.Entry75ShortNonsingular
namespace Q484.HeightFull
open Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical PeriodPair
set_option maxHeartbeats 2200000

/-- External input. A. Sutherland, MIT 18.783 (Fall 2023), Lecture 16,
Theorem 16.4 and Corollary 16.5, pp. 3–5, same lattice, existence only.
https://math.mit.edu/classes/18.783/2023/LectureNotes16.pdf
The MIT ordinate is twice the short-model ordinate. The algebraic
endomorphism on the short model is presented by conjugating a regular
group endomorphism by the explicit Weierstrass change of variables.
Regular is to mean an algebraic morphism on the complete curve. -/
def RankMilneScalarSource
    (Regular : (E : WeierstrassCurve.Affine ℂ) → (E.Point → E.Point) → Prop) : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℂ) [E.IsElliptic] (L : PeriodPair),
    L.g₂ = E.c₄/12 → L.g₃ = E.c₆/216 →
    ∀ Φ : ℂ →+ (markedShort (E.c₄/12) (E.c₆/216)).Point,
    (∀ z, Φ z = 0 ↔ z ∈ L.lattice) →
    (∀ z ∉ L.lattice, ∃ hn : (markedShort (E.c₄/12) (E.c₆/216)).Nonsingular
      (℘[L] z) (℘'[L] z/2), Φ z = .some _ _ hn) →
    ∀ g : AddMonoid.End E.Point, Regular E g →
    ∃ a : ℂ, (∀ w ∈ L.lattice, a*w ∈ L.lattice) ∧
      ∀ z, Φ (a*z) = entry75ShortEquiv E (g ((entry75ShortEquiv E).symm (Φ z)))

theorem rankMilneScalar
    (Regular : (E : WeierstrassCurve.Affine ℂ) → (E.Point → E.Point) → Prop)
    (source : RankMilneScalarSource Regular)
    (E : WeierstrassCurve.Affine ℂ) [E.IsElliptic] (L : PeriodPair)
    (π : ℂ →+ E.Point) (hg₂ : L.g₂ = E.c₄/12) (hg₃ : L.g₃ = E.c₆/216)
    (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coords : ∀ z, z ∉ L.lattice → ∃ x y h, π z = .some x y h ∧
      x + E.b₂/12 = L.weierstrassP z ∧ 2*y + E.a₁*x + E.a₃ = L.derivWeierstrassP z)
    (g : AddMonoid.End E.Point) (reg : Regular E g) :
    ∃ a : ℂ, ∀ z, π (a*z) = g (π z) := by
  let e := entry75ShortEquiv E
  let Φ := e.toAddMonoidHom.comp π
  have kernel : ∀ z, Φ z = 0 ↔ z ∈ L.lattice := by
    intro z
    change e (π z) = 0 ↔ _
    rw [← ker z, ← map_zero e, e.injective.eq_iff]
  have short : ∀ z ∉ L.lattice, ∃ hn : (markedShort (E.c₄/12) (E.c₆/216)).Nonsingular
      (℘[L] z) (℘'[L] z/2), Φ z = .some _ _ hn := by
    intro z hz
    obtain ⟨x,y,h,he,hx,hy⟩ := coords z hz
    refine ⟨entry75ShortNonsingularOfLong E L hg₂ hg₃ z hz,?_⟩
    change e (π z) = _
    rw [he]
    have aux {u v u' v' : ℂ}
        {h : (markedShort (E.c₄/12) (E.c₆/216)).Nonsingular u v}
        {h' : (markedShort (E.c₄/12) (E.c₆/216)).Nonsingular u' v'}
        (hu : u = u') (hv : v = v') : Point.some u v h = Point.some u' v' h' := by
      subst u'
      subst v'
      rfl
    apply aux
    · exact hx
    · change y + (E.a₁*x + E.a₃)/2 = L.derivWeierstrassP z/2
      rw [← hy]
      ring
  obtain ⟨a,_,ha⟩ := source E L hg₂ hg₃ Φ kernel short g reg
  refine ⟨a,fun z => e.injective ?_⟩
  have h := ha z
  change e (π (a*z)) = e (g (e.symm (e (π z)))) at h
  rwa [e.symm_apply_apply] at h

#print axioms rankMilneScalar
end Q484.HeightFull
