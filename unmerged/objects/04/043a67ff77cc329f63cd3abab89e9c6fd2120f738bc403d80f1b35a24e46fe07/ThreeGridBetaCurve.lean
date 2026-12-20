import Q484.MixedSlots.ThreeGridBetaRead
import Q484.JointCrystal.Entry75LocalCoords
namespace Q484.ChartPhysical
open Q484.Crystal Q484.JointCrystal
open scoped PeriodPair
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}

theorem threeGridBetaCurve (E : WeierstrassCurve F)
    (card : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (pos : 0 < N) (T : E.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :
    ∃ β : F, ∀ (φ : F →+* ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map φ).toAffine.Point)
    (ker : ∀ u, π u = 0 ↔ u ∈ L.lattice)
    (param : ∀ u ∉ L.lattice,
      let x := ℘[L] u - (E.map φ).b₂ / 12
      let y := (℘'[L] u - (E.map φ).a₁*x - (E.map φ).a₃) / 2
      ∃ hn : (E.map φ).toAffine.Nonsingular x y, π u = .some x y hn)
    (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ L.lattice, ∀ v : L.lattice.toAddSubgroup,
      tracePeriodZeta L (u+v.val) = tracePeriodZeta L u + η v)
    (r : E.toAffine.Point →+ (E.map φ).toAffine.Point)
    (inj : Function.Injective r)
    (xy : ∀ P, P ≠ 0 → ∀ a, affineCoords (E.map φ).toAffine (r P) a = φ (affineCoords E.toAffine P a))
    (z : E.toAffine.Point → ℂ)
    (hz : ∀ P, N • P = 0 → π (z P) =
      r P)
    (v : L.lattice.toAddSubgroup), v.val = N • z T →
      φ β = η v / N - tracePeriodZeta L (z T) := by
  let X := fun P => affineCoords E.toAffine P false + E.b₂/12
  let Y := fun P => 2*affineCoords E.toAffine P true + E.a₁*affineCoords E.toAffine P false + E.a₃
  obtain ⟨β,hβ⟩ := threeGridBetaRead card pos X Y T ht nt (by
    intro P _ np ne nn
    exact fun h => (trace_slope_coordinate E.toAffine T P nt np ne nn).symm (add_right_cancel h))
  refine ⟨β,?_⟩
  intro φ L π ker param η shift r inj xy z hz v hv
  have coord (u : ℂ) (hu : u ∉ L.lattice) :
      ℘[L] u = affineCoords (E.map φ).toAffine (π u) false + (E.map φ).b₂/12 ∧
      ℘'[L] u = 2*affineCoords (E.map φ).toAffine (π u) true +
        (E.map φ).a₁*affineCoords (E.map φ).toAffine (π u) false + (E.map φ).a₃ := by
    obtain ⟨hx,_,hy⟩ := entry75LocalCoords (E.map φ) π L param u hu
    exact ⟨by rw [hx.self_of_nhds.2,sub_add_cancel],hy.symm⟩
  have mem (P : E.toAffine.Point) (hp : N • P = 0) (np : P ≠ 0) : z P ∉ L.lattice := by
    intro h
    exact np (inj ((hz P hp).symm.trans (((ker _).mpr h).trans (map_zero r).symm)))
  refine hβ φ L (trace_period_secant _ L π ker coord) z η shift ?_ mem ?_ v hv
  · intro P Q hp hq
    apply (ker _).mp
    have hs : N • (P+Q) = 0 := by rw [nsmul_add,hp,hq,add_zero]
    rw [map_sub,map_add,hz P hp,hz Q hq,hz _ hs,map_add,sub_self]
  · intro P hp np
    obtain ⟨hx,hy⟩ := coord (z P) (mem P hp np)
    rw [hz _ hp,xy _ np,WeierstrassCurve.map_b₂] at hx
    rw [hz _ hp,xy _ np,xy _ np] at hy
    simp only [X,Y,map_add,map_mul,map_div₀,map_ofNat]
    exact ⟨hx,hy⟩
#print axioms threeGridBetaCurve
end Q484.ChartPhysical

