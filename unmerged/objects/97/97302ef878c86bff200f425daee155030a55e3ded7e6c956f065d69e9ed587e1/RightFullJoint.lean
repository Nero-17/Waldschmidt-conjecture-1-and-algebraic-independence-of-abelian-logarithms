import Q484.SignedFull.RightSampleJoint
import Q484.SignedFull.RightPlacesJoint
import Q484.SignedFull.RightJointAdd
namespace Q484.HeightGrid
open Q484.Tensor Q484.Local Q484.AddChange Q484.Upper MvPolynomial
variable {F V P Z Ξ X A : Type} [Field F] [NumberField F] [Fintype V] [Fintype X] [DecidableEq X]

theorem right_full_joint {Y W : Type} (S : Finset P) (letters : P → Ξ → Matrix X X (MvPolynomial V F))
    (digits : Z → A → List Ξ) (T : Finset A) (w : Z → A → F) (c : Z → Matrix X X F)
    {p d : ℕ} (hdeg : ∀ v ∈ S, ∀ z i j, (letters v z i j).totalDegree ≤ d)
    (hlen : ∀ t a, a ∈ T → (digits t a).length ≤ p) {H G E : ℝ}
    (hop : jointEnvelope (fun z => ∃ v ∈ S, ∃ t i j e, (letters v t i j).coeff e = z) H)
    (hw : jointEnvelope (fun z => ∃ t a, a ∈ T ∧ w t a = z) G)
    (hc : jointEnvelope (fun z => ∃ t i j, c t i j = z) E)
    (words : W → List Z) (out : Matrix Y X F) (input : Matrix X Y F) (α : F)
    {n : ℕ} (hwords : ∀ w, (words w).length ≤ n) {U D R : ℝ}
    (ho : jointEnvelope (fun z => ∃ i j, out i j = z) U)
    (hi : jointEnvelope (fun z => ∃ i j, input i j = z) D)
    (hα : jointEnvelope (fun z => α = z) R) :
    let ops := fun v t => (∑ a ∈ T, (C (w t a) : MvPolynomial V F) •
      ((digits t a).map (letters v)).prod) + (c t).map (C : F →+* MvPolynomial V F)
    let cost := p * (H + Real.log (max 1 (Fintype.card X : ℝ) * ((d : ℝ)+1)^Fintype.card V))
       + G + Real.log ((T.card : ℝ)+1) + E + Real.log 2
    jointEnvelope (fun z => ∃ v ∈ S, ∃ l k e,
      (C α * sliceMatrix (ops v) words (out.map C) (input.map C) l k).coeff e = z)
      (n * (cost + Real.log (max 1 (Fintype.card X : ℝ) * (((p*d : ℕ) : ℝ)+1)^Fintype.card V))
       + D + Real.log ((Fintype.card X : ℝ)+1) + U + Real.log ((Fintype.card X : ℝ)+1) + R) := by
  intro ops cost
  refine right_places_joint S ops words out input α (d := p*d) ?_ hwords
    (right_sample_joint S letters digits T w c hdeg hlen hop hw hc) ho hi hα
  intro v hv t i j
  simp only [ops,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (polyWordDegree (letters v) (digits t a) (hdeg v hv) i j).trans
    (Nat.mul_le_mul_right _ (hlen t a ha))
end Q484.HeightGrid

