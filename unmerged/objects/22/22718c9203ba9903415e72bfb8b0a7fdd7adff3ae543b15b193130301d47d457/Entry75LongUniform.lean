import Q484.CrystalFull.JetComplexLabel
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped PeriodPair
set_option maxHeartbeats 900000
theorem entry75LongUniform {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (E : WeierstrassCurve F) (W : WeierstrassCurve ℂ)
    (h : E.map (algebraMap F ℂ) = W)
    (exp : ℂ →+ W.toAffine.Point) (L : PeriodPair)
    (param : ∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn) :
    (∀ v ∉ L.lattice, affineCoords W.toAffine (exp v) false =
      ℘[L] v - algebraMap F ℂ (E.b₂/12)) ∧
    (∀ v ∉ L.lattice, 2*affineCoords W.toAffine (exp v) true +
      algebraMap F ℂ E.a₁*affineCoords W.toAffine (exp v) false +
      algebraMap F ℂ E.a₃ = ℘'[L] v) := by
  subst W
  constructor
  · intro v hv
    obtain ⟨hn,he⟩ := param v hv
    rw [he, map_div₀, map_ofNat, ← WeierstrassCurve.map_b₂]
    rfl
  · intro v hv
    obtain ⟨hn,he⟩ := param v hv
    rw [he]
    let x := ℘[L] v - (E.map (algebraMap F ℂ)).b₂ / 12
    change 2*((℘'[L] v - algebraMap F ℂ E.a₁*x - algebraMap F ℂ E.a₃)/2) +
      algebraMap F ℂ E.a₁*x + algebraMap F ℂ E.a₃ = ℘'[L] v
    ring
#print axioms entry75LongUniform
end Q484.JointCrystal
