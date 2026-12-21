import Q484.MixedFull.PolyFiniteRate

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial NumberField IsDedekindDomain
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

theorem mixedGridPolynomial_receive {dim n l N : ℕ} [NeZero N] {T ρ : Type} [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (A J : ℕ)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) (j : Fin l → ℕ)
    (hj : (∑ i, j i) ≤ J) (B : ℝ)
    (hb : ∀ m, ‖algebraMap F (receiveField F p place v)
      ((discJet h ((y.1.val : F) / N) A J
        (letterCoeff q (mixedCoordinates e h C D ((y.1.val : F) / N)
          (fun i => (gridBlock 0 label y (i.map e)).1))) j).coeff m)‖ ≤ (2 : ℝ)^B)
    (m : (Fin n ⊕ T) →₀ ℕ) :
    ‖algebraMap F (receiveField F p place v)
      ((mixedGridPolynomial e h C D label y A (max J (∑ i, j i)) q j).coeff m)‖ ≤ (2 : ℝ)^B := by
  rw [max_eq_left hj]
  apply (receive_scale_le F p place v _ _ (by positivity)).mp
  exact mixedDiscJet_finite e h _ A J _ j _ _ (by positivity)
    (fun a => (receive_scale_le F p place v _ _ (by positivity)).mpr (hb a)) m

end Q484.Mixed
