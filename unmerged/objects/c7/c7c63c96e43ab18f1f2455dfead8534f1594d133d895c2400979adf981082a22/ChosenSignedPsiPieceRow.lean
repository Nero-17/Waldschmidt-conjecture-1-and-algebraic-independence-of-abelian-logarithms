import Q484.HeightFull.ChosenSignedPsiRow
import Q484.SignedFull.DirectPsiPieceDegree
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open Q484.Tensor
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {I J₀ C₀ F Y W V Z : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] [Fintype Y] {n : ℕ}

theorem finalJetManyPsi_piece_row (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (scale factorScale : I → F)
    (e : Fin n ≃ Col I J₀) (c : (I ⊕ Fin 2) → F)
    (z : Y → (I ⊕ Fin 2) × Fin 3 → F)
    {h : ℕ} (idx : Fin h → MarkParam I J₀) (q : MvPolynomial (ChosenGenerator I J₀) F)
    (m : ChosenGenerator I J₀ →₀ ℕ) (hm : m ∈ q.support)
    (f : ((MarkIndex I J₀ ⊕ ((I ⊕ Fin 2) × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) → MvPolynomial ((I ⊕ Fin 2) × Fin 3) F)
    (scalar : Y → F) (tor : Y → J₀ → Fˣ)
    (shift B J d deg b₀ den : ℕ) (cost coeffBound M D : ℝ)
    (hcuteq : h + q.totalDegree ≤ deg)
    (hcoef : ∀ l ∈ (directPsiPiece factorScale idx q m).support,
      ‖σ ((directPsiPiece factorScale idx q m).coeff l)‖ ≤ coeffBound)
    (hd : ∀ l ∈ (directPsiPiece factorScale idx q m).support, (f l).totalDegree ≤ d)
    (hden : ∀ l ∈ (directPsiPiece factorScale idx q m).support, 0 < den)
    (hlog : ∀ l ∈ (directPsiPiece factorScale idx q m).support,
      Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom (C (den:F)*f l)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom
        (monomial (finalJetPsiEll l) ((directPsiPiece factorScale idx q m).coeff l))))) + 2*cost)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hs : ∀ i, ‖(σ (scale i))⁻¹‖ ≤ M)
    (hc : ∀ i, ‖σ (c i)‖ ≤ D) (hz : ∀ y i, ‖σ (z y i)‖ ≤ (B:ℝ))
    {N : ℕ} (a : Y → ℕ) (ha : ∀ y, a y < N) (hx : ∀ y, scalar y = (a y : F)/(N:F))
    {ord : ℕ} (ho' : ord ≠ 0) (ht : ∀ y j, (tor y j : F)^ord = 1)
    (R T : ℝ)
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hn : (n:ℝ) ≤ R)
    (hv : (Fintype.card (MarkIndex I J₀ ⊕ ((I ⊕ Fin 2) × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)):ℝ) ≤ R)
    (hdt : (d:ℝ) ≤ T) (hjt : (J:ℝ) ≤ T) (hgt : (deg:ℝ) ≤ T)
    (hxr : ((n:ℝ)+1)*(1+Fintype.card (((I ⊕ Fin 2) × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+(1+M)))) * ((d+J*4:ℕ):ℝ)) ≤ (2:ℝ)^R)
    (hyr : ((max (1+2*shift) (max B 1):ℕ):ℝ) ≤ (2:ℝ)^R)
    (hzr : max 1 ((deg:ℝ)*(2*(1+(n₀:ℝ)+(1+M)))) ≤ (2:ℝ)^R)
    (hht : Real.exp (Real.log b₀ + Real.log (max 1 coeffBound) + 2*cost) ≤ (2:ℝ)^T)
    (hjr : (J:ℝ)+1 ≤ (2:ℝ)^R) (hgr : (deg:ℝ)+1 ≤ (2:ℝ)^R) :
    let χ := finalJetMarkedChi (J:=J₀) (S:=C₀) scale
    let q₀ := finalJetMarkedQ (J:=J₀) (S:=C₀) F
    let Ψ := directPsiPiece factorScale idx q m
    let power := @finalJetPsiScalar (MarkIndex I J₀) ((I ⊕ Fin 2) × Fin 3) J₀
    let expo := @finalJetPsiWeight (MarkIndex I J₀) ((I ⊕ Fin 2) × Fin 3) J₀
    let factor := fun (l : (MarkIndex I J₀ ⊕ PsiMoving I J₀) →₀ ℕ) =>
      rename (Sum.inl : MarkIndex I J₀ → FinalParam I J₀ C₀) (monomial (finalJetPsiMark l) (1:F))
    let P := Matrix.of fun a b : JetIndex n J × Y =>
      finalJetTranslate shift (∑ l ∈ Ψ.support, factor l * productJet J (fun y =>
        jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ id e c (z y) (f l))
          (finalJetExtra e (scalar y) (power l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo l) (tor y)))) a b)
    ∀ i, ∑ j, nodeMass σ 1 (rename signedSlot (P i j)) ≤ (2:ℝ)^(16*T*R^2) := by
  intro χ q₀ Ψ power expo factor P i
  exact finalJetManyPsi_row σ curve u₀ n₀ row col scale id e c z (fun _ : Unit => Ψ) (fun _ => f) scalar tor
    shift B J d deg b₀ den cost coeffBound M D (fun _ => (directPsiPiece_degree factorScale idx q m hm).trans hcuteq)
    (fun _ => hcoef) (fun _ => hd) (fun _ => hden) (fun _ => hlog) hM hD hs hc hz a ha hx ho' ht
    R T hT hR hn hv hdt hjt hgt hxr hyr hzr hht hjr hgr () i
#print axioms finalJetManyPsi_piece_row
end Q484.Signed.Direct
