import Q484.JointCrystal.Entry75JinPureShort
import Q484.JointCrystal.CurveBoxChartPoints
namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Tensor Q484.HeightDisk MvPolynomial Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 2400000
variable {F K V I : Type} [Field F] [CharZero F] [DecidableEq F] [NontriviallyNormedField K]
    [DecidableEq K] [CharZero K] [IsUltrametricDist K] [LinearOrder I]
    {N : ℕ} [NeZero N]
theorem entry75JinBoxAtoms
    (D : Bool → WeierstrassCurve.Affine F) (M : Bool → WeierstrassCurve F)
    [∀ b, (M b).IsElliptic] [∀ b, (D b).IsElliptic]
    (a1 : ∀ b, (D b).a₁ = 0) (a2 : ∀ b, (D b).a₂ = 0) (a3 : ∀ b, (D b).a₃ = 0)
    (a4 : ∀ b, (D b).a₄ = -(M b).c₄/48) (a6 : ∀ b, (D b).a₆ = -(M b).c₆/864)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (σ : F →+* K)
    (h : ∀ b, ‖σ (M b).a₁‖ ≤ 1 ∧ ‖σ (M b).a₂‖ ≤ 1 ∧ ‖σ (M b).a₃‖ ≤ 1 ∧
      ‖σ (M b).a₄‖ ≤ 1 ∧ ‖σ (M b).a₆‖ ≤ 1) (cop : ¬ p ∣ N)
    (A : Bool → Type) [∀ b, AddCommGroup (A b)]
    (β : ∀ b, killedBy N (A b) ≃+ ZMod N × ZMod N) (f : ∀ b, A b →+ (D b).Point)
    (y w : Col I (PairIndex I) → ZMod N)
    (hpure : (columnSplit I N w).2 = (columnSplit I N y).2)
    (x : V → K) {δ : ℝ} (hd : 0 ≤ δ)
    (marked : I → F) (poly : I → MvPolynomial V F)
    (hm : ∀ i, localPair 1 δ (σ (marked i)) (eval x (MvPolynomial.map σ (poly i)))) :
    let a := fun u b j => (p:F)^3 * markedX (f b (orbitPurePoint (β b) u b j))
    let atom : CurveBoxBlock I → F := Sum.elim marked (Sum.elim (a y true) (a y false))
    let approx : CurveBoxBlock I → MvPolynomial V F :=
      Sum.elim poly (Sum.elim (C ∘ a w true) (C ∘ a w false))
    ∀ j, localPair 1 δ (σ (atom j)) (eval x (MvPolynomial.map σ (approx j))) := by
  intro a atom approx
  have both (b : Bool) (j : Fin 2) :
      localPair 1 δ (σ (a y b j)) (eval x (MvPolynomial.map σ (C (a w b j)))) := by
    obtain ⟨h1,h2,h3,h4,h6⟩ := h b
    exact entry75JinPureShort (D b) (M b) (a1 b) (a2 b) (a3 b) (a4 b) (a6 b)
      p σ h1 h2 h3 h4 h6 cop (β b) (f b) y w hpure b j x hd
  rintro (i | (j | j))
  · exact hm i
  · exact both true j
  · exact both false j
#print axioms entry75JinBoxAtoms
end Q484.HeightGrid
