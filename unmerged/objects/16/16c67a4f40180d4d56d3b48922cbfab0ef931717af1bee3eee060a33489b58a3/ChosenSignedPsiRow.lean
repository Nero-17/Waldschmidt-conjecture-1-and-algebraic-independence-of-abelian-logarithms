import Q484.HeightFull.ChosenSignedPsiMarked
import Q484.HeightFull.ChosenSignedFixedRows
import Q484.HeightFull.ChosenSignedFixedProduct
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open Q484.Tensor
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y W V Z : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] [Fintype Y] {n : ℕ}

theorem finalJetManyPsi_row (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (scale : I → F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (Ψ : Z → MvPolynomial (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) F)
    (f : Z → ((MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (tor : Y → J₀ → Fˣ)
    (shift B J d deg b₀ den : ℕ) (cost coeffBound M D : ℝ)
    (hdeg : ∀ u, (Ψ u).totalDegree ≤ deg)
    (hcoef : ∀ u l, l ∈ (Ψ u).support → ‖σ ((Ψ u).coeff l)‖ ≤ coeffBound)
    (hd : ∀ u l, l ∈ (Ψ u).support → (f u l).totalDegree ≤ d)
    (hden : ∀ u l, l ∈ (Ψ u).support → 0 < den)
    (hlog : ∀ u l, l ∈ (Ψ u).support →
      Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom (C (den:F)*f u l)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map σ.toRingHom
        (monomial (finalJetPsiEll l) ((Ψ u).coeff l))))) + 2*cost)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hs : ∀ i, ‖(σ (scale i))⁻¹‖ ≤ M)
    (hc : ∀ i, ‖σ (c i)‖ ≤ D) (hz : ∀ y i, ‖σ (z y i)‖ ≤ (B:ℝ))
    {N : ℕ} (a : Y → ℕ) (ha : ∀ y, a y < N) (hx : ∀ y, scalar y = (a y : F)/(N:F))
    {ord : ℕ} (ho' : ord ≠ 0) (ht : ∀ y j, (tor y j : F)^ord = 1)
    (R T : ℝ)
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hn : (n:ℝ) ≤ R)
    (hv : (Fintype.card (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)):ℝ) ≤ R)
    (hdt : (d:ℝ) ≤ T) (hjt : (J:ℝ) ≤ T) (hgt : (deg:ℝ) ≤ T)
    (hxr : ((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+(1+M)))) * ((d+J*4:ℕ):ℝ)) ≤ (2:ℝ)^R)
    (hyr : ((max (1+2*shift) (max B 1):ℕ):ℝ) ≤ (2:ℝ)^R)
    (hzr : max 1 ((deg:ℝ)*(2*(1+(n₀:ℝ)+(1+M)))) ≤ (2:ℝ)^R)
    (hht : Real.exp (Real.log b₀ + Real.log (max 1 coeffBound) + 2*cost) ≤ (2:ℝ)^T)
    (hjr : (J:ℝ)+1 ≤ (2:ℝ)^R) (hgr : (deg:ℝ)+1 ≤ (2:ℝ)^R) :
    let χ := finalJetMarkedChi (J:=J₀) (S:=C₀) scale
    let q₀ := finalJetMarkedQ (J:=J₀) (S:=C₀) F
    let s := fun u => (Ψ u).support
    let power := fun _ : Z => @finalJetPsiScalar (MarkIndex I J₀) (ι × Fin 3) J₀
    let expo := fun _ : Z => @finalJetPsiWeight (MarkIndex I J₀) (ι × Fin 3) J₀
    let factor := fun (_ : Z) (l : (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) =>
      rename (Sum.inl : MarkIndex I J₀ → FinalParam I J₀ C₀) (monomial (finalJetPsiMark l) (1:F))
    let P := fun u => Matrix.of fun a b : JetIndex n J × Y =>
      finalJetTranslate shift (∑ l ∈ s u, factor u l * productJet J (fun y =>
        jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l))
          (finalJetExtra e (scalar y) (power u l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor y)))) a b)
    ∀ u i, ∑ j, nodeMass σ 1 (rename signedSlot (P u i j)) ≤ (2:ℝ)^(16*T*R^2) := by
  intro χ q₀ s power expo factor P u i
  obtain ⟨hmχ,hmq⟩ := finalJetMarked_mass (J:=J₀) (S:=C₀) σ scale hs
  have hlr : ((1+2*shift:ℕ):ℝ) ≤ (2:ℝ)^R := (Nat.cast_le.mpr (le_max_left _ _)).trans hyr
  obtain ⟨hs',htor⟩ := finalJetManyPsi_unit σ scalar a ha hx tor ho' ht s expo
  let L := 1+2*shift
  let H := Real.exp (Real.log b₀ + Real.log (max 1 coeffBound) + 2*cost)
  have hmass := finalJetManyWeighted_row σ curve u₀ n₀ row col χ q₀ label e c z (s u) (f u) scalar (power u)
    (expo u) tor 1 shift B J d H (1+M) D 1 (fun _ => 1) (by omega) (hd u)
    (fun i => (finalJetMarkedChi_degree scale i).le) (fun i => (finalJetMarkedQ_degree i).le)
    (Real.exp_pos _).le (by positivity) hD
    (fun l hl => signed_psi_transport_mass σ (f u l) (finalJetPsiEll l) ((Ψ u).coeff l)
      (hden u l hl) (hcoef u l hl) (hlog u l hl)) hmχ hmq hc hz hs' (htor u) (factor u) ((L:ℝ)^deg)
    (fun l hl => chosen_signed_psi_factor_mass (S:=C₀) (Ψ:=Ψ u) σ shift (hdeg u) hl) i
  refine hmass.trans (le_trans ?_ (finalJetPsi_total_power hT hR hn hv hdt hjt hgt (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) hxr hyr hzr hlr hht hjr hgr))
  have hc' : ((s u).card : ℝ) ≤ ((deg:ℝ)+1)^Fintype.card (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) := by
    exact_mod_cast Q484.Quant.supportCardBound (Ψ u) (hdeg u)
  have hE := chosen_signed_psi_global n n₀ J L (by positivity : 0 ≤ 1+M) (hdeg u)
  dsimp only
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE ?_) (Nat.cast_nonneg _)).trans ?_
  · unfold H; positivity
  · exact mul_le_mul_of_nonneg_right hc' (by positivity)
#print axioms finalJetManyPsi_row
end Q484.Signed.Direct
