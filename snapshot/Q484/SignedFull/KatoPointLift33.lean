import Q484.SignedFull.KatoPointDown32

namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
local notation "Ω" => AlgebraicClosure ℚ

theorem katoTowerLift33 (n : ℕ) {X : ℕ → Type*}
    (d : ∀ i, X (i+1) → X i) (onto : ∀ i, Function.Surjective (d i))
    (x : X n) : ∃ t : ∀ i, X i, (∀ i, d i (t (i+1)) = t i) ∧ t n = x := by
  induction n generalizing X with
  | zero =>
    choose s hs using onto
    let t : ∀ i, X i := Nat.rec (motive := X) x (fun i y => s i y)
    exact ⟨t, fun i => hs i (t i), rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,hx⟩ := ih (X := fun i => X (i+1))
      (fun i => d (i+1)) (fun i => onto (i+1)) x
    let t : ∀ i, X i := fun j => Nat.casesOn (motive := X) j (d 0 (u 0)) u
    refine ⟨t, ?_, hx⟩
    intro i
    cases i with
    | zero => rfl
    | succ i => exact hu i

def katoPointProjection33 (p : ℕ) (E : Type*) [AddCommGroup E] (n : ℕ) :
    katoTateActual28 p E →+ killedBy (p^n) E where
  toFun t := t.val n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem katoPointProjectionSurj33 (p : ℕ) [Fact p.Prime]
    {W : WeierstrassCurve.Affine ℚ} [DecidableEq Ω] [Algebra Ω ℂ]
    (betti : CurveBetti W Ω) (n : ℕ) :
    Function.Surjective (katoPointProjection33 p (Point (W.baseChange Ω)) n) := by
  intro x
  obtain ⟨t,ht,hx⟩ := katoTowerLift33 n
    (X := fun i => ↥(killedBy (p^i) (Point (W.baseChange Ω))))
    (fun i => katoPointDown32 p i (Point (W.baseChange Ω)))
    (katoPointDownSurj32 p betti) x
  exact ⟨⟨t,fun i => congrArg Subtype.val (ht i)⟩,hx⟩

#print axioms katoPointProjectionSurj33
end Q484.Signed
