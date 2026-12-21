import Q484.SignedFull.SignedPTAnalytic22
import Q484.Signed.ElementaryCharacteristic

namespace Q484.Signed
open PowerSeries
open scoped Classical

/- PT22. At the witness returned by specialACClear22 the denominator is p^r.
Use its local equality directly, without choosing a second global lift. -/
set_option maxHeartbeats 3200000 in
theorem signed_pt_ac_clear_class {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
    [DistribMulAction N M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [AddCommGroup H] (away : AddSubgroup (N → M)) (locInf : (N → M) → H)
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    {J : Type*} [AddCommGroup J] {p : ℕ} [Fact p.Prime]
    [Module (PowerSeries ℤ_[p]) J] (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (perfect : Function.Surjective tate) 
    {G : Type*} [AddCommGroup G] [Module (PowerSeries ℤ_[p]) G]
    (restriction : G →ₗ[PowerSeries ℤ_[p]] J) :
    let S := selmerStrictGroup away locInf hloc
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    let inc := fun j => selmerStrictInclusion away locInf hloc tate (col j)
    let loc := fun j => selmerStrictLoc away locInf hloc tate (col j) hz
    ∀ [Module (PowerSeries ℤ_[p]) (KummerChar S)]
      [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))]
      (hsmul : ∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
        (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x)
      (lin : ∀ j (r : PowerSeries ℤ_[p]) (z : J),
        kummerPull (loc j) (tate (r • z)) = r • kummerPull (loc j) (tate z))
      [Module.IsTorsionFree (PowerSeries ℤ_[p]) G]
      (rank : Module.rank (PowerSeries ℤ_[p]) G = 1)
      (κ : G) (surj : ∀ i, Function.Surjective (col i))
      {L T : Type*} [Field L] [CharZero L] [AddCommGroup T]
      (φ : ℤ_[p] →+* L) (ι : J →+ T) (z : T) (r : ℕ)
      (clear : ι (restriction κ) = (p ^ r : ℕ) • z)
      (rationalCol : Fin 2 → T →+ PowerSeries L)
      (compat : ∀ i x, rationalCol i (ι x) = PowerSeries.map φ (col i x))
      (nonzero : ∀ i, rationalCol i z ≠ 0)
      (sprung : ∀ i, rationalCol i z ≠ 0 → ∀ x,
        (∀ b, tate x (loc i b) = 0) ↔ ∃ m, col i (restriction m) = col i x)
      (htor : Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar S))
      {h g : PowerSeries ℤ_[p]} {ξ : Fin 2 → PowerSeries ℤ_[p]}
      (hh : HasElementaryCharacteristic (G ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
      (hg : HasElementaryCharacteristic (KummerChar S) g)
      (hx : ∀ i, Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar (B i)) →
        HasElementaryCharacteristic (KummerChar (B i)) (ξ i)),
      ∀ i, Associated (col i (restriction κ) * g) (ξ i * h) := by
  intro S B inc loc _ _ hsmul lin _ rank κ surj L T _ _ _ φ ι z r clear rationalCol compat
  intro nonzero sprung htor h g ξ hh hg hx
  have hd : φ ((p : ℤ_[p]) ^ r) ≠ 0 := by
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have coleman (i : Fin 2) : PowerSeries.map φ (col i (restriction κ)) =
      C (φ ((p : ℤ_[p]) ^ r)) * rationalCol i z := by
    rw [← compat, clear, map_nsmul, nsmul_eq_mul]
    simp only [Nat.cast_pow, map_pow, map_natCast]
  exact signed_pt_analytic_common_class away locInf hloc tate col hz perfect restriction
    hsmul lin rank κ surj φ (fun i => rationalCol i z) nonzero _ hd coleman sprung
    htor hh.toLocal hg.toLocal (fun i ht => (hx i ht).toLocal)

#print axioms signed_pt_ac_clear_class
end Q484.Signed