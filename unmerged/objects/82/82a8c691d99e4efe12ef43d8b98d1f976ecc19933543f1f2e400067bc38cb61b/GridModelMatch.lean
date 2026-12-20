import Q484.HeightFull.GridModelEquiv
import Q484.HeightFull.GridAffineValue
import Q484.HeightFull.LongDivisionLabel
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {D K L : Type} [Field D] [Field K] [CharZero K] [DecidableEq K] [Algebra D K]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (C₀ : WeierstrassCurve.Affine D) [(C₀.baseChange K).IsElliptic]
    (M : WeierstrassCurve K) [M.IsElliptic] (g : K →+* L)
    (h1 : (C₀.baseChange K).a₁ = 0) (h2 : (C₀.baseChange K).a₂ = 0)
    (h3 : (C₀.baseChange K).a₃ = 0) (h4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (h6 : (C₀.baseChange K).a₆ = -M.c₆/864)

theorem gridModelMatch (Q : Point (C₀.baseChange K)) (hn : Q ≠ 0)
    (R : M.toAffine.Point) (U : (M.map g).toAffine.Point)
    (diff : jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm Q - R) = U) :
    let E := M.map g
    let P := jetPointMap M g R
    g (gridAffineX C₀ Q) = affineCoords E.toAffine (P+U) false + E.b₂/12 ∧
    g (gridAffineY C₀ Q) = 2*affineCoords E.toAffine (P+U) true +
      E.a₁*affineCoords E.toAffine (P+U) false + E.a₃ := by
  intro E P
  rw [map_sub] at diff
  unfold P E
  rw [← diff,add_sub_cancel,jetPointMap_coords,jetPointMap_coords]
  cases Q with
  | zero => exact (hn rfl).elim
  | some x y h =>
    change g x = g (x-M.b₂/12) + (M.map g).b₂/12 ∧
      g (2*y) = 2*g (y-(M.a₁*(x-M.b₂/12)+M.a₃)/2) +
        g M.a₁*g (x-M.b₂/12) + g M.a₃
    simp only [WeierstrassCurve.b₂,WeierstrassCurve.map,map_add,map_mul,map_sub,map_div₀,
      map_ofNat,map_pow]
    constructor <;> ring
#print axioms gridModelMatch
end Q484.Height
