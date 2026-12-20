import Q484.HeightFull.GridModelMatch
import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk Q484.HeightFull WeierstrassCurve.Affine
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {F L : Type} [Field F] [DecidableEq F] [NontriviallyNormedField L] [CharZero L]
  [IsUltrametricDist L] [CompleteSpace L]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic] (σ : F →+* L)
  (E : WeierstrassCurve L) [E.IsElliptic]
  (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
  (h4 : σ W.a₄ = -E.c₄/48) (h6 : σ W.a₆ = -E.c₆/864)

def rankArchDiskLong : W.Point →+ E.toAffine.Point := by
  letI : (W.map σ).IsElliptic := by
    constructor
    change IsUnit (((W : WeierstrassCurve F).map σ).Δ)
    rw [WeierstrassCurve.map_Δ]
    exact W.isUnit_Δ.map σ
  let e := gridModelEquiv E.toAffine (W.map σ)
    ((congrArg σ h1).trans (map_zero σ)) ((congrArg σ h2).trans (map_zero σ))
    ((congrArg σ h3).trans (map_zero σ)) h4 h6
  exact e.symm.toAddMonoidHom.comp (jetPointMap W σ)

theorem rankArchDiskLong_spec :
    let P := rankArchDiskLong W σ E h1 h2 h3 h4 h6
    Function.Injective P ∧
    (∀ u, u ≠ 0 → σ (markedX u) = affineCoords E.toAffine (P u) false + E.b₂/12) ∧
    (∀ u, u ≠ 0 → σ (markedY u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃) := by
  intro P
  refine ⟨?_,?_,?_⟩
  · unfold P rankArchDiskLong
    have aux (e : E.toAffine.Point ≃+ (W.map σ).Point) :
        Function.Injective (e.symm.toAddMonoidHom.comp (jetPointMap W σ)) :=
      e.symm.injective.comp (jetPointMap_inj W σ)
    apply aux
  · rintro (_ | ⟨x,y,h⟩) hn
    · exact (hn rfl).elim
    change σ x = σ x - E.b₂/12 + E.b₂/12
    ring
  · rintro (_ | ⟨x,y,h⟩) hn
    · exact (hn rfl).elim
    change σ (2*y) = 2*(σ y-(E.a₁*(σ x-E.b₂/12)+E.a₃)/2) + E.a₁*(σ x-E.b₂/12)+E.a₃
    rw [map_mul,map_ofNat]
    ring

theorem rankArchDiskLong_invariants [CharZero F] (D : WeierstrassCurve.Affine ℤ) :
    let M := D.map (Int.castRingHom L)
    σ ((D.c₄:F)/12) = M.c₄/12 ∧ σ ((D.c₆:F)/216) = M.c₆/216 := by
  intro M
  simp [M,map_ofNat,WeierstrassCurve.Affine.map,WeierstrassCurve.map_c₄,WeierstrassCurve.map_c₆]

theorem rankArchDiskLong_marked [CharZero F] (D : WeierstrassCurve.Affine ℤ) (g₂ g₃ : F)
    (eq₂ : g₂ = (D.c₄:F)/12) (eq₃ : g₃ = (D.c₆:F)/216) :
    let M := D.map (Int.castRingHom L)
    σ g₂ = M.c₄/12 ∧ σ g₃ = M.c₆/216 ∧
    σ (markedShort g₂ g₃).a₄ = -M.c₄/48 ∧ σ (markedShort g₂ g₃).a₆ = -M.c₆/864 := by
  intro M
  obtain ⟨h,k⟩ := rankArchDiskLong_invariants σ D
  rw [eq₂,eq₃]
  refine ⟨h,k,?_,?_⟩
  · change σ (-((D.c₄:F)/12)/4) = _
    rw [map_div₀,map_neg,h,map_ofNat]
    unfold M
    ring
  · change σ (-((D.c₆:F)/216)/4) = _
    rw [map_div₀,map_neg,k,map_ofNat]
    unfold M
    ring

#print axioms rankArchDiskLong_marked
#print axioms rankArchDiskLong_spec
#print axioms rankArchDiskLong_invariants
end
end Q484.Height






