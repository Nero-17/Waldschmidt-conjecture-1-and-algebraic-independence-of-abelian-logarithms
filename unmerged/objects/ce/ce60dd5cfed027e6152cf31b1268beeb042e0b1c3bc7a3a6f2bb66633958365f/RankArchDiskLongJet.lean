import Q484.HeightComplex.RankArchDiskLong
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk Q484.HeightFull WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
theorem rankArchDiskLongJet {F L : Type} [Field F] [CharZero F] [DecidableEq F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (M : WeierstrassCurve F) (D : WeierstrassCurve.Affine F) [M.IsElliptic] [D.IsElliptic]
    (σ : F →+* L) [(M.map σ).IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -M.c₄/48) (h6 : D.a₆ = -M.c₆/864)
    (s4 : σ D.a₄ = -(M.map σ).c₄/48) (s6 : σ D.a₆ = -(M.map σ).c₆/864)
    (Q : D.Point) :
    rankArchDiskLong D σ (M.map σ) h1 h2 h3 s4 s6 Q =
      jetPointMap M σ ((gridModelEquiv M.toAffine D h1 h2 h3 h4 h6).symm Q) := by
  cases Q with
  | zero => rfl
  | some x y h =>
    have aux {x y x' y' : L} {h : (M.map σ).toAffine.Nonsingular x y}
        {h' : (M.map σ).toAffine.Nonsingular x' y'} (ex : x = x') (ey : y = y') :
        Point.some x y h = Point.some x' y' h' := by
      subst x'
      subst y'
      rfl
    apply aux
    · change σ x - (M.map σ).b₂/12 = σ (x-M.b₂/12)
      simp only [WeierstrassCurve.b₂,WeierstrassCurve.map,map_add,map_mul,map_sub,map_div₀,
        map_ofNat,map_pow]
    · change σ y - (σ M.a₁*(σ x-(M.map σ).b₂/12)+σ M.a₃)/2 =
        σ (y-(M.a₁*(x-M.b₂/12)+M.a₃)/2)
      simp only [WeierstrassCurve.b₂,WeierstrassCurve.map,map_add,map_mul,map_sub,map_div₀,
        map_ofNat,map_pow]
#print axioms rankArchDiskLongJet
end Q484.Height
