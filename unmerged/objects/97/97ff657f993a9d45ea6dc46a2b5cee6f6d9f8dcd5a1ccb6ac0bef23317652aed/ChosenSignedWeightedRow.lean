import Q484.SignedFull.DirectFinalJetManyWeightedMass
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y Λ : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] {n : ℕ}


theorem weighted_sparse_row {U V : Type} [Fintype Y] {J : ℕ}
    (σ : F →ₐ[ℚ] ℂ) (R : ℕ) (idx : U → V)
    (translate : MvPolynomial U F →+* MvPolynomial U F)
    (s : Finset Λ) (factor : Λ → MvPolynomial U F)
    (coeffs : Λ → Y → (Fin n → ℕ) → MvPolynomial U F)
    (a : JetIndex n J × Y) (H : ℝ)
    (hb : ∀ b, nodeMass σ R (rename idx (translate (∑ l ∈ s, factor l * productJet J (coeffs l) a b))) ≤ H) :
    (∑ b, nodeMass σ R (rename idx (translate (∑ l ∈ s, factor l * productJet J (coeffs l) a b)))) ≤
      (Fintype.card (JetIndex n J) : ℝ)*H := by
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const] 
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_eq_single a.2]
  · exact hb (b,a.2)
  · intro y _ hy
    have hz (l : Λ) : productJet J (coeffs l) a (b,y) = 0 := by
      simp [productJet,shiftedJet,globalJetOrder,Ne.symm hy]
    simp [hz,nodeMass]
  · simp

theorem finalJetManyWeighted_row [Fintype Y] (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : Finset Λ) (f : Λ → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (power : Λ → ℕ) (expo : Λ → J₀ → ℤ) (tor : Y → J₀ → Fˣ)
    (R shift B J d : ℕ) (H M D X₀ : ℝ) (T : Λ → ℝ) (hR : 1 ≤ R + 2*shift)
    (hd : ∀ l ∈ s, (f l).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hp : ∀ l ∈ s, nodeMass σ 1 (f l) ≤ H)
    (hmχ : ∀ i, nodeMass σ 1 (χ i) ≤ M) (hmq : ∀ i, nodeMass σ 1 (q₀ i) ≤ M)
    (hc : ∀ i, ‖σ (c i)‖ ≤ D) (hz : ∀ y i, ‖σ (z y i)‖ ≤ (B:ℝ))
    (hx : ∀ y, ‖σ (scalar y)‖ ≤ X₀) (ht : ∀ l ∈ s, ∀ y, ‖σ (∏ j, (tor y j : F)^expo l j)‖ ≤ T l)
    (factor : Λ → MvPolynomial (FinalParam I J₀ C₀) F) (Z : ℝ)
    (hfac : ∀ l ∈ s, nodeMass σ (R+2*shift) (factor l) ≤ Z)
    (a : JetIndex n J × Y) :
    let L := R + 2*shift
    let A := (((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+M))) * ((d+J*4:ℕ):ℝ)))^J * H *
        ((max L (max B 1):ℕ):ℝ)^(d+J*4)
    let E := fun l => ((J:ℝ)+1)^n * (1+X₀)^(power l) *
      (T l * max 1 ((∑ j, |(expo l j : ℝ)|)*(2*(1+(n₀:ℝ)+M)))^J) * (L:ℝ)^J
    let P := fun l b => productJet J (fun y =>
      jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f l))
        (finalJetExtra e (scalar y) (power l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo l) (tor y)))) a b
    (∑ b, nodeMass σ R (rename signedSlot (finalJetTranslate shift (∑ l ∈ s, factor l * P l b)))) ≤
      (Fintype.card (JetIndex n J) : ℝ) * (
      (s.card:ℝ) * (((J:ℝ)+1)^n * A * globalMass s E) * Z) := by
  intro L A E P
  refine weighted_sparse_row σ R signedSlot (finalJetTranslate shift) s factor
    (fun l y => jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f l))
      (finalJetExtra e (scalar y) (power l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo l) (tor y)))) a _ ?_
  exact fun b => finalJetManyWeighted_mass σ curve u₀ n₀ row col χ q₀ label e c z s f scalar power expo tor
    R shift B J d H M D X₀ T hR hd hχ hq hH hM hD hp hmχ hmq hc hz hx ht factor Z hfac a b

#print axioms finalJetManyWeighted_row
end Q484.Signed.Direct
