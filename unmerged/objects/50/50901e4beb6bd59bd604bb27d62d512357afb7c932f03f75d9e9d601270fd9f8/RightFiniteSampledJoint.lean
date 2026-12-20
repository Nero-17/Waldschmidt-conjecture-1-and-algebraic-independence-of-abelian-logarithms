import Q484.SignedFull.RightSampleSite
import Q484.SignedFull.RightSampledJoint
namespace Q484.HeightGrid
open Q484.Spectral Q484.Readout Q484.Smooth Q484.MovingCompare Q484.Criterion Q484.Tensor Q484.Local Q484.AddChange Q484.Upper MvPolynomial
variable {F V P Z Ξ X A : Type} [Field F] [NumberField F] [Fintype V] [Fintype X] [DecidableEq X]

open scoped Classical
set_option maxHeartbeats 3000000
theorem right_finite_sampled_joint {m s : ℕ} {Y W : Type} (S : Finset P) (letters : ↥S → Ξ → Matrix X X (MvPolynomial V F))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (T : Finset ℕ) (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F)
    {p d : ℕ} (hdeg : ∀ v, ∀ z i j, (letters v z i j).totalDegree ≤ d)
    (hlen : ∀ t a, a ∈ T → (digits t (u t a)).length ≤ p) {H G E : ℝ}
    (hop : jointEnvelope (fun z => ∃ v, ∃ t i j e, (letters v t i j).coeff e = z) H)
    (hw : jointEnvelope (fun z => ∃ t a, a ∈ T ∧ w t a = z) G)
    (hc : jointEnvelope (fun z => ∃ t i j, c t i j = z) E)
    (words : W → List (Fin (m*s) × Bool)) (out : Matrix Y X F) (input : Matrix X Y F) (α : F)
    {n : ℕ} (hwords : ∀ w, (words w).length ≤ n) {U D R : ℝ}
    (ho : jointEnvelope (fun z => ∃ i j, out i j = z) U)
    (hi : jointEnvelope (fun z => ∃ i j, input i j = z) D)
    (hα : jointEnvelope (fun z => α = z) R) :
    let ext := fun v => if hv : v ∈ S then letters ⟨v,hv⟩ else 0
    let base := entryBasis (Ξ := Ξ) (X := X) (F := F)
    let coeff := fun v a (b : X × X) => ext v a b.1 b.2
    let rawOp := fun v => sampledOps (weightedLetters base (coeff v) Finset.univ) digits u
    let ops := fun v t => (∑ a ∈ T, (C (w t a) : MvPolynomial V F) • rawOp v t a) + (c t).map C
    let cost := p * (H + Real.log (max 1 (Fintype.card X : ℝ) * ((d : ℝ)+1)^Fintype.card V))
       + G + Real.log ((T.card : ℝ)+1) + E + Real.log 2
    jointEnvelope (fun z => ∃ v ∈ S, ∃ l k e,
      ((C α : MvPolynomial V F) * sliceMatrix (ops v) words (out.map C) (input.map C) l k).coeff e = z)
      (n * (cost + Real.log (max 1 (Fintype.card X : ℝ) * (((p*d : ℕ) : ℝ)+1)^Fintype.card V))
       + D + Real.log ((Fintype.card X : ℝ)+1) + U + Real.log ((Fintype.card X : ℝ)+1) + R) := by
  intro ext base coeff rawOp ops cost
  refine right_sampled_joint S ext digits u T w c (d := d) (H := H) ?_ hlen ?_ hw hc
    words out input α hwords ho hi hα
  · intro v hv z i j
    simp only [ext,dif_pos hv]
    exact hdeg ⟨v,hv⟩ z i j
  · refine hop.mono ?_ le_rfl
    rintro z ⟨v,hv,t,i,j,e,he⟩
    simp only [ext,dif_pos hv] at he
    exact ⟨⟨v,hv⟩,t,i,j,e,he⟩
#print axioms right_finite_sampled_joint
end Q484.HeightGrid

