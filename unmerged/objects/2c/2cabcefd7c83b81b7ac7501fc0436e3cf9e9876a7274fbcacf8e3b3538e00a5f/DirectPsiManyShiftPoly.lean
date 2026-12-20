import Q484.SignedFull.DirectPsiManyRawLift
import Q484.SignedFull.DirectPsiManyGeneratorPoint

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.Upper Q484.Height
open Q484.Height.MarkedProjection Q484.Readout MvPolynomial
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true
noncomputable section
variable {I F K : Type} [Fintype I] [LinearOrder I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Nonempty (MarkParam I (PairIndex I))]
    {d N : ℕ} [NeZero N]
    {B₀ : PsiAxis I → Type} [∀ i, AddCommGroup (B₀ i)]
    (e : Fin d ≃ Col I (PairIndex I))
    (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N)
    (coord : ∀ i, B₀ i → Fin 3 → F) (root : ZMod N → F)
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem psiManyShiftPoly
    (shift : Equiv.Perm G) (y : G)
    (row col : PairIndex I → I) (n : K) (n₀ : ℕ) (g₂ : PsiAxis I → K)
    (E : I → WeierstrassCurve ℚ) (S : I → PowerSeries F)
    {L : PsiAxis I → Type} (axis : Sigma L ≃ PairIndex I)
    (f : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ) (c : I → F)
    (cut : ℕ) (gain P₀ : ℝ)
    (hn : algebraMap K F n = (n₀:F))
    (hg : ∀ i, algebraMap K F (g₂ (.inl i)) = algebraMap ℚ F ((E i).c₄/12))
    (hcut : cut = seriesCutOrder gain P₀) :
    let g := fun t => algebraMap K F (g₂ t)
    let x := fun z : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd z)
    let U := psiManyChartSeries (fun i => algebraMap ℚ F ((E i).c₄/12)) n₀ row col S axis f
    let W := chosenManyGeneratorField (I:=I) (J:=PairIndex I) (algebraMap K F n) g
    let poly := fun z => jetCut ((chosenPsiSeries e row col W (x z) (chosenTotalTerms U)
      (chosenTotalCoeff U) chosenTotalIndex k).layer c) cut
    let T := psiManyChartSeries (fun i => g (.inl i)) n₀ row col S axis f
    let W₀ := chosenManyGeneratorField (I:=I) (J:=PairIndex I) (n₀:F) g
    poly (shift y).toAdd = jetCut ((chosenPsiSeries e row col W₀
      (chosenManyGeneratorPoint e β coord root (shift y)) (chosenTotalTerms T)
      (chosenTotalCoeff T) chosenTotalIndex k).layer c) (seriesCutOrder gain P₀) := by
  intro g x U W poly T W₀
  have hT : T = U := by
    unfold T U
    rw [show (fun i => g (.inl i)) = _ from funext hg]
  unfold poly W
  rw [hT,hn,hcut] <;> rfl
#print axioms psiManyShiftPoly
end
end Q484.Signed.Direct
