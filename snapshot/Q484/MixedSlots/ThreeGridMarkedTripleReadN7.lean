import Q484.MixedSlots.ThreeGridMarkedBetaReadN7

namespace Q484.ChartPhysical
open Q484.Crystal WeierstrassCurve.Affine
open scoped PeriodPair

variable {F : Type} [Field F] [DecidableEq F]

noncomputable def threeGridMarkedValueN7 (E : WeierstrassCurve F)
    (P Q : E.toAffine.Point) (T B : Fin 3 → F) : Fin 3 → F :=
  ![affineCoords E.toAffine (P + Q) false + E.b₂ / 12,
    2 * affineCoords E.toAffine (P + Q) true +
      E.a₁ * affineCoords E.toAffine (P + Q) false + E.a₃,
    T 0 + B 0 - (T 2 - B 2) / (2 * (T 1 - B 1))]

theorem threeGridMarkedTripleReadN7 [DecidableEq ℂ] (E : WeierstrassCurve F)
    (φ : F →+* ℂ) (L : PeriodPair) (π : ℂ →+ (E.map φ).toAffine.Point)
    (ker : ∀ u, π u = 0 ↔ u ∈ L.lattice)
    (coord : ∀ u ∉ L.lattice,
      ℘[L] u = affineCoords (E.map φ).toAffine (π u) false + (E.map φ).b₂/12 ∧
      ℘'[L] u = 2*affineCoords (E.map φ).toAffine (π u) true +
        (E.map φ).a₁*affineCoords (E.map φ).toAffine (π u) false + (E.map φ).a₃)
    (r : E.toAffine.Point →+ (E.map φ).toAffine.Point)
    (xy : ∀ R, R ≠ 0 → ∀ a, affineCoords (E.map φ).toAffine (r R) a =
      φ (affineCoords E.toAffine R a))
    (P Q : E.toAffine.Point) (N : ℕ) (η : L.lattice.toAddSubgroup →+ ℂ)
    (v : L.lattice.toAddSubgroup) (z b c : ℂ) (hz : z ∉ L.lattice)
    (hv : v.val = N • z) (hNb : N • π b ≠ 0) (hp : π z = r P) (hq : π b = r Q)
    (T B : Fin 3 → F)
    (ht : ∀ j, φ (T j) = ![η v / (N : ℂ) - tracePeriodZeta L z, ℘[L] z, ℘'[L] z] j)
    (hb : ∀ j, φ (B j) = ![c - tracePeriodZeta L b, ℘[L] b, ℘'[L] b] j) :
    ∀ j : Fin 3, φ (threeGridMarkedValueN7 E P Q T B ((![2,0,1] : Fin 3 → Fin 3) j)) =
      ![η v / (N : ℂ) + c - tracePeriodZeta L (z+b), ℘[L] (z+b), ℘'[L] (z+b)] j := by
  obtain ⟨_, hs, _, hβ⟩ := threeGridMarkedBetaReadN7 φ (E.map φ).toAffine L π ker
    coord N η v z b c hz hv hNb T B ht hb
  have he : π (z + b) = r (P + Q) := by rw [map_add, hp, hq, map_add]
  have hn : P + Q ≠ 0 := by
    intro h
    exact hs ((ker _).mp (by rw [he, h, map_zero]))
  obtain ⟨hx, hy⟩ := coord (z+b) hs
  rw [he, xy _ hn, WeierstrassCurve.map_b₂] at hx
  rw [he, xy _ hn, xy _ hn] at hy
  intro j
  fin_cases j
  · exact hβ
  · change φ (affineCoords E.toAffine (P + Q) false + E.b₂ / 12) = ℘[L] (z+b)
    rw [map_add, map_div₀, map_ofNat]
    exact hx.symm
  · change φ (2 * affineCoords E.toAffine (P + Q) true +
      E.a₁ * affineCoords E.toAffine (P + Q) false + E.a₃) = ℘'[L] (z+b)
    simp only [map_add, map_mul, map_ofNat]
    exact hy.symm

#print axioms threeGridMarkedTripleReadN7
end Q484.ChartPhysical
