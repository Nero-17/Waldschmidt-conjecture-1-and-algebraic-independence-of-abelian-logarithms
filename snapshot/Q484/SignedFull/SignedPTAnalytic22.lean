import Q484.SignedFull.SignedPT22
import Q484.SignedFull.PTActual
import Q484.Signed.ElementaryLength

namespace Q484.Signed
open PowerSeries
open scoped Classical
attribute [local instance] lambdaNormalization

/- Sprung 7.14 (3) in its annihilator formulation at the local term.
The same global integral class is restricted before applying either Coleman map. -/
set_option maxHeartbeats 3200000 in
theorem signed_pt_analytic_common_class {N M H : Type*} [Group N] [TopologicalSpace N] [AddCommGroup M]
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
      {L : Type*} [Field L] (φ : ℤ_[p] →+* L)
      (f : Fin 2 → PowerSeries L) (nonzero : ∀ i, f i ≠ 0)
      (d : L) (hd : d ≠ 0)
      (coleman : ∀ i, PowerSeries.map φ (col i (restriction κ)) = C d * f i)
      (sprung : ∀ i, f i ≠ 0 → ∀ z,
        (∀ b, tate z (loc i b) = 0) ↔ ∃ m, col i (restriction m) = col i z)
      (htor : Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar S))
      {h g : PowerSeries ℤ_[p]} {ξ : Fin 2 → PowerSeries ℤ_[p]}
      (hh : IsLocalCharacteristic (G ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
      (hg : IsLocalCharacteristic (KummerChar S) g)
      (hx : ∀ i, Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar (B i)) →
        IsLocalCharacteristic (KummerChar (B i)) (ξ i)),
      ∀ i, Associated (col i (restriction κ) * g) (ξ i * h) := by
  intro S B inc loc _ _ hsmul lin _ rank κ surj L _ φ f nonzero d hd coleman sprung
  intro htor h g ξ hh hg hx
  have pt := selmer_actual_pt away locInf hloc tate col hz perfect restriction hsmul lin f sprung
  have hc : (C d : PowerSeries L) ≠ 0 := by
    intro eq
    exact hd (by simpa using congrArg (constantCoeff (R := L)) eq)
  have nz (i : Fin 2) : col i (restriction κ) ≠ 0 := by
    intro he
    exact mul_ne_zero hc (nonzero i) (by rw [← coleman, he, map_zero])
  exact signed_pt_common_global_class (X := fun i => KummerChar (B i))
    rank κ restriction col surj
    (fun i => selmerStrictRestrict (PowerSeries ℤ_[p]) S (B i)
      (selmerStrict_le away locInf hloc tate (col i)) (hsmul i))
    (fun i => pt i (nonzero i)) nz htor hh hg
    (fun i => isLocalCharacteristic_cyclic (nz i)) hx

#print axioms signed_pt_analytic_common_class
end Q484.Signed