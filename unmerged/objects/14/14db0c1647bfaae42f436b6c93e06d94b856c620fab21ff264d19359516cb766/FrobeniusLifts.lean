import Q484.SingleCrystal.BernardiMarks
import Q484.SignedOrders.Basis

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Q484.Signed Module
open scoped TensorProduct
variable {I K : Type} [LinearOrder I] [Field K] [CharZero K]
variable {G : Type} [AddCommGroup G] [Module ℚ G]
local notation "J" => PairIndex I
local notation "Pts" => BernardiRationalPoints

theorem bernardi_lifts_ne {L : Type} [AddCommGroup L]
    (P : Basis I ℚ G) (lift : I → L) (incl : L →+ G)
    (rep : ∀ i, incl (lift i) = P i) {d : ℕ} (hd : 0 < d) :
    (∀ i, d • lift i ≠ 0) ∧ (∀ i j, d • lift i + d • lift j ≠ 0) := by
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  have coord (i j : I) :
      P.repr (incl (d • lift j)) i = if j = i then (d : ℚ) else 0 := by
    simp [map_nsmul, rep, Finsupp.smul_apply, Finsupp.single_apply, nsmul_eq_mul]
  constructor
  · intro i h
    have c := coord i i
    rw [h, map_zero, map_zero, if_pos rfl] at c
    exact pos.ne c
  · intro i j h
    have c := congrArg (fun x => P.repr (incl x) i) h
    change P.repr (incl (d • lift i + d • lift j)) i = P.repr (incl 0) i at c
    rw [map_add, map_add, Finsupp.add_apply, coord, coord, if_pos rfl, map_zero,
      map_zero, Finsupp.zero_apply] at c
    split at c <;> linarith

def bernardiInclusion (W : WeierstrassCurve.Affine ℤ) :
    Pts W →+ (ℚ ⊗[ℤ] Pts W) where
  toFun x := (1 : ℚ) ⊗ₜ[ℤ] x
  map_zero' := by simp
  map_add' x y := TensorProduct.tmul_add _ _ _

theorem bernardi_mordell_lifts (W : WeierstrassCurve.Affine ℤ)
    [Module.Finite ℤ (Pts W)] :
    ∃ (P : Basis (Fin (finrank ℤ (Pts W))) ℚ (ℚ ⊗[ℤ] Pts W))
      (lift : Fin (finrank ℤ (Pts W)) → Pts W),
      ∀ i, bernardiInclusion W (lift i) = P i := by
  obtain ⟨b, x, h⟩ := mordell_basis_lifts (Pts W)
  obtain ⟨P, rep, _⟩ := mordell_ordered_basis (Pts W) b x h
  exact ⟨P, x, fun i => (rep i).symm⟩

set_option maxHeartbeats 2000000
def BernardiMarks.of_lifts {W : WeierstrassCurve.Affine ℤ}
    {Q : G →ₗ[ℚ] K} {R : G →ₗ[ℚ] G →ₗ[ℚ] K} {P : Basis I ℚ G}
    {t : I → K} {g : J → K} {d : ℕ} (hd : 0 < d)
    (lift : I → Pts W) (incl : Pts W →+ G)
    (rep : ∀ i, incl (lift i) = P i)
    (logUnit : Kˣ →* Multiplicative K) (sigma correction : Pts W → K)
    (normalized : BernardiNormalized
      (bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun x => sigma x * correction x))
      (fun x => R (incl x) (incl x)))
    (disc : AddSubgroup (Pts W))
    (quad : ∀ x y : disc,
      let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX
        (fun z => sigma z * correction z)
      b ↑(x+y) + b ↑(x-y) = 2*b ↑x + 2*b ↑y)
    (small : ∀ i, d • lift i ∈ disc)
    (regular : ∀ x ∈ disc, x ≠ 0 →
      (Nat.sqrt (bernardiX x).den : K) ≠ 0 ∧ sigma x ≠ 0 ∧ correction x ≠ 0 ∧
      bernardiUpperLog logUnit (correction x) = (W.b₂ : K) * Q (incl x)^2 / 24)
    (ratio : ∀ j : J,
      let x := d • lift j.val.1
      let y := d • lift j.val.2
      let den := fun z : Pts W => (Nat.sqrt (bernardiX z).den : K)
      g j = bernardiUpperLog logUnit
        (den (x+y)*sigma x*sigma y/(den x*den y*sigma (x+y))) + t j.val.1 * Q (incl y)) :
    BernardiMarks W Q R P t g d :=
  ⟨lift, incl, rep, logUnit, sigma, correction, normalized, disc, quad, small, regular,
    (bernardi_lifts_ne P lift incl rep hd).1, (bernardi_lifts_ne P lift incl rep hd).2, ratio⟩

#print axioms bernardi_mordell_lifts
#print axioms BernardiMarks.of_lifts
end Q484.JointCrystal
