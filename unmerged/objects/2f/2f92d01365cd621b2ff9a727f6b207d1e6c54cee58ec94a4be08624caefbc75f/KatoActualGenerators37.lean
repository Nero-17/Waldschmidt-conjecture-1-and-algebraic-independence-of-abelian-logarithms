import Q484.SignedFull.KatoSignedGenerators36
import Q484.SignedFull.SignedPTAnalytic22
import Q484.Signed.ElementaryCharacteristic

namespace Q484.Signed
open PowerSeries
open scoped Classical
attribute [local instance] lambdaNormalization

/- PT22. At the witness returned by specialACClear22 the denominator is p^r.
Use its local equality directly, without choosing a second global lift. -/
set_option maxHeartbeats 3200000 in
theorem katoActualGenerators37 {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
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
      {h g : PowerSeries ℤ_[p]}
      (hh : HasElementaryCharacteristic (G ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
      (hg : HasElementaryCharacteristic (KummerChar S) g),
      ∃ ξ : Fin 2 → PowerSeries ℤ_[p], ∀ i, IsLocalCharacteristic (KummerChar (B i)) (ξ i) ∧
        col i (restriction κ) * g = ξ i * h ∧
        ∀ t, IsLocalCharacteristic (KummerChar (B i)) t →
          Associated (col i (restriction κ) * g) (t * h) := by
  intro S B inc loc _ _ hsmul lin _ rank κ surj L T _ _ _ φ ι z r clear rationalCol compat
  intro nonzero sprung h g hh hg
  have hd : φ ((p : ℤ_[p]) ^ r) ≠ 0 := by
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have coleman (i : Fin 2) : PowerSeries.map φ (col i (restriction κ)) =
      C (φ ((p : ℤ_[p]) ^ r)) * rationalCol i z := by
    rw [← compat, clear, map_nsmul, nsmul_eq_mul]
    simp only [Nat.cast_pow, map_pow, map_natCast]
  have pt := selmer_actual_pt away locInf hloc tate col hz perfect restriction hsmul lin
    (fun i => rationalCol i z) sprung
  have hc : (C (φ ((p : ℤ_[p]) ^ r)) : PowerSeries L) ≠ 0 := by
    intro eq
    exact hd (by simpa using congrArg (constantCoeff (R := L)) eq)
  have nz (i : Fin 2) : col i (restriction κ) ≠ 0 := by
    intro he
    exact mul_ne_zero hc (nonzero i) (by rw [← coleman, he, map_zero])
  exact katoSignedGenerators36 (S := fun i => KummerChar (B i)) rank κ restriction col surj
    (fun i => selmerStrictRestrict (PowerSeries ℤ_[p]) S (B i)
      (selmerStrict_le away locInf hloc tate (col i)) (hsmul i))
    (fun i => pt i (nonzero i)) nz hh hg

#print axioms katoActualGenerators37
end Q484.Signed
