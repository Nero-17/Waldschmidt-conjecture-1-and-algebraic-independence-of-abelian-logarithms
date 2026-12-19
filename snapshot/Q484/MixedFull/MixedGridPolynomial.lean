import Q484.ReceivingFull.MixedCoord
import Q484.ReceivingFull.MixedRename

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.ReceivingFull Q484.Readout Q484.Geometry Q484.Local Q484.Smooth
open Q484.Criterion Q484.PositiveSection Q484.Spread Q484.Division MvPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n dim l N : ℕ} [NeZero N] {T : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (A J : ℕ)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) (j : Fin l → ℕ)

def mixedGridPolynomial : MvPolynomial (Fin n ⊕ T) F :=
  mixedDiscJet e h ((y.1.val : F) / N) A J
    (letterCoeff q (mixedCoordinates e h C D ((y.1.val : F) / N)
      (fun i => (gridBlock 0 label y (i.map e)).1))) j

theorem mixedGridPolynomial_max (hj : ∑ i, j i ≤ J) :
    mixedGridPolynomial e h C D label y A (max J (∑ i, j i)) q j =
      mixedGridPolynomial e h C D label y A J q j := by
  rw [max_eq_left hj]

theorem mixedGridPolynomial_degree :
    (mixedGridPolynomial e h C D label y A J q j).totalDegree ≤ 2 * (A + J) + A :=
  mixedDiscJet_degree e h _ A J _ j

theorem mixedGridPolynomial_eval (v : Fin n ⊕ T → F) :
    eval v (mixedGridPolynomial e h C D label y A J q j) =
      eval (discParameter (v ∘ e)) (discJet h ((y.1.val : F) / N) A J
        (letterCoeff q (mixedCoordinates e h C D ((y.1.val : F) / N)
          (fun i => (gridBlock 0 label y (i.map e)).1))) j) :=
  mixedDiscJet_eval e h _ A J _ j v

theorem mixedGridPolynomial_map_eval {L : Type} [Field L] (σ : F →+* L) (v : Fin n ⊕ T → L) :
    eval v (MvPolynomial.map σ (mixedGridPolynomial e h C D label y A J q j)) =
      eval (discParameter (v ∘ e)) (discJet h (σ ((y.1.val : F) / N)) A J
        (σ ∘ letterCoeff q (mixedCoordinates e h C D ((y.1.val : F) / N)
          (fun i => (gridBlock 0 label y (i.map e)).1))) j) :=
  mixedDiscJet_map_eval e h _ A J _ j σ v

end
end Q484.Mixed
