import Q484.Katz.Entry77CMBetti
import Q484.Katz.Entry77ChartDefined

namespace Q484.Katz
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction

theorem entry77_cm_chart_image {L : Type} [Field L] [DecidableEq L] [CharZero L]
    [IsAlgClosed L] [Algebra L ℂ] (F : IntermediateField ℚ L)
    {W W₀ : WeierstrassCurve.Affine F} [(W₀.baseChange L).IsElliptic]
    (d : CurveBetti W₀ L) (moving : CurveBetti W L)
    (hdet : ∀ g p, (moving.tate g p).val.det = (d.tate g p).val.det)
    (opened : moving.tate.range.FiniteIndex)
    (P Q : Bool → MvPolynomial Bool L) (mem : ∀ z ∈ entry77ChartCoeffs P Q, z ∈ F)
    (f : AddMonoid.End (Point (W₀.baseChange L))) (D : Set (Point (W₀.baseChange L)))
    (hd : Dᶜ.Finite) (chart : ∀ x ∈ D, onGraph (W₀.baseChange L) P Q x (f x))
    (ns : ∀ n : ℤ, ¬ ∀ x, f x = n • x)
    (a : ℂ) (acts : ∀ x z, complexPointEmbedding W₀ L x = d.exp z →
      complexPointEmbedding W₀ L (f x) = d.exp (a*z)) :
    (moving.tate.range.FiniteIndex ∧
      ∃ B : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), B p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, B p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d.tate g p).val * B p) ∨
      (moving.sameDetTate d hdet).range.FiniteIndex := by
  obtain ⟨A,nsA,rep⟩ := entry77_cm_betti d f ns a acts
  exact entry77_cm_image d moving hdet opened A nsA f
    (entry77_chart_defined F W₀ P Q mem f D hd chart) rep

#print axioms entry77_cm_chart_image
end Q484.Katz
