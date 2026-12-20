import Q484.HeightFull.ChosenSignedWeightedRow
import Q484.HeightFull.ChosenSignedLiftedBits
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open Q484.Tensor
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y Λ W V Z : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] [Fintype Y] {n : ℕ}

theorem finalJetManyWeighted_slice (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : Z → Finset Λ) (f : Z → Λ → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (power : Z → Λ → ℕ) (expo : Z → Λ → J₀ → ℤ) (tor : Y → J₀ → Fˣ)
    (shift B J d : ℕ) (H M D X₀ : ℝ) (T : Z → Λ → ℝ)
    (hd : ∀ u l, l ∈ s u → (f u l).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hp : ∀ u l, l ∈ s u → nodeMass σ 1 (f u l) ≤ H)
    (hmχ : ∀ i, nodeMass σ 1 (χ i) ≤ M) (hmq : ∀ i, nodeMass σ 1 (q₀ i) ≤ M)
    (hc : ∀ i, ‖σ (c i)‖ ≤ D) (hz : ∀ y i, ‖σ (z y i)‖ ≤ (B:ℝ))
    (hx : ∀ y, ‖σ (scalar y)‖ ≤ X₀) (ht : ∀ u l, l ∈ s u → ∀ y, ‖σ (∏ j, (tor y j : F)^expo u l j)‖ ≤ T u l)
    (factor : Z → Λ → MvPolynomial (FinalParam I J₀ C₀) F) (C₁ : ℝ)
    (hfac : ∀ u l, l ∈ s u → nodeMass σ (1+2*shift) (factor u l) ≤ C₁)
    (k len : ℕ) (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F) (words : W → List Z)
    (out : Matrix V (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) V F)
    (ab bb cb ob ib price : ℝ)
    (hr : ∀ i, ∑ j, ‖σ (right i j)‖ ≤ (2:ℝ)^bb)
    (hl : ∀ u i, ∑ j, ‖σ (lift u i j)‖ ≤ (2:ℝ)^cb)
    (hlen : ∀ w, (words w).length ≤ len)
    (ho : ∀ y, ∑ i, ‖σ (out y i)‖ ≤ (2:ℝ)^ob) (hi : ∀ i j, ‖σ (input i j)‖ ≤ (2:ℝ)^ib)
    (hcost : 1 + ob + ((len:ℝ) * max 0 (1 + max (ab+bb) cb) + ib) ≤ price) :
    let L := 1 + 2*shift
    let A := (((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+M))) * ((d+J*4:ℕ):ℝ)))^J * H *
        ((max L (max B 1):ℕ):ℝ)^(d+J*4)
    let E := fun u l => ((J:ℝ)+1)^n * (1+X₀)^(power u l) *
      (T u l * max 1 ((∑ j, |(expo u l j : ℝ)|)*(2*(1+(n₀:ℝ)+M)))^J) * (L:ℝ)^J
    let P := fun u => Matrix.of fun a b : JetIndex n J × Y =>
      finalJetTranslate shift (∑ l ∈ s u, factor u l * productJet J (fun y =>
        jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l))
          (finalJetExtra e (scalar y) (power u l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor y)))) a b)
    (∀ u, (Fintype.card (JetIndex n J) : ℝ) * ((s u).card * (((J:ℝ)+1)^n * A * globalMass (s u) (E u)) * C₁) ≤ (2:ℝ)^ab) →
    ∀ (l : W × V) (j : V),
    let ops := fun u => (P u * right.map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F)).map (rename signedSlot)
    nodeMass σ 1 (sliceMatrix ops words
      (manyScalarPolynomial F C₀ (SignedSlot I J₀ C₀) k Sum.inr • out.map C) (input.map C) l j) ≤
      (2:ℝ)^price := by
  intro L A E P hbound l j
  refine signed_lifted_bits σ k P (fun _ => right) lift words out input
    (fun _ => (2:ℝ)^ab) (fun _ => (2:ℝ)^bb) (fun _ => (2:ℝ)^cb)
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    ?_ (fun _ => hr) hl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    hlen ho hi hcost l j
  intro u a
  exact (finalJetManyWeighted_row σ curve u₀ n₀ row col χ q₀ label e c z (s u) (f u) scalar (power u)
    (expo u) tor 1 shift B J d H M D X₀ (T u) (by omega) (hd u) hχ hq hH hM hD (hp u) hmχ hmq
    hc hz hx (ht u) (factor u) C₁ (hfac u) a).trans (hbound u)
#print axioms finalJetManyWeighted_slice
end Q484.Signed.Direct
