import Q484.SignedFull.DirectPsiManyTorsionUniform
import Q484.SignedFull.DirectPsiRowSample
import Q484.SignedFull.DirectPsiRowCost
import Q484.SignedFull.DirectPsiRowRec
import Q484.SignedFull.DirectPsiRowArch
import Q484.SignedFull.DirectPsiRowFactor
import Q484.SignedFull.DirectPsiRowCount
import Q484.SignedFull.DirectPsiRowNumbers
namespace Q484.Signed.Direct
open Q484.HeightGrid
open Q484.Local Q484.Smooth Q484.Mixed NumberField IsDedekindDomain Q484.Division
open Q484.Crystal Q484.Readout MvPolynomial Q484.Upper Q484.Height Q484.Height.MarkedProjection
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {I₀ K Base : Type} [Fintype I₀] [LinearOrder I₀]
    [Field K] [NumberField K] [Field Base] [NumberField Base]
    [Fintype (Col I₀ (PairIndex I₀))] [DecidableEq (Col I₀ (PairIndex I₀))]
    {d : ℕ}
local notation "ρ" => ChosenGenerator I₀ (PairIndex I₀)


theorem psiManyTorsionRows [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (n : K) (g₂ : PsiAxis I₀ → K) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {N : ℕ} [NeZero N] {B₀ : PsiAxis I₀ → Type} {S : Type} [∀ i, AddCommGroup (B₀ i)] [Fintype S] (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F]
      (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B₀ i → Fin 3 → F) (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenManyGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap K F n) (fun t => algebraMap K F (g₂ t))
    ∀ (U : S → ChosenTotalSeries I₀ (PairIndex I₀) ρ F),
    let terms := fun u => chosenTotalTerms (U u)
    let P := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : S) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (hom : ∀ u h, (PowerSeries.coeff h (U u)).IsHomogeneous h)
    (z : I₀ → F) (cut J D₀ : ℕ)
    (Q : Ideal (𝓞 F)) (hQ : Q ≠ ⊥)
    (H₀ : ℝ)
    (hd : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, (P u n t).totalDegree ≤ D₀)
    (hq : ∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, IdealClears Q ((P u n t).coeff m))
    (hqA : ∀ (ψ : F →+* ℂ) u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m,
      ‖ψ ((P u n t).coeff m)‖ ≤ Real.exp H₀)
    (R : ℝ) (c : ℕ) (Z₁ M L H₁ R₀ Y : ℝ)
    (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ i P, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))
    (hM : 0 ≤ M) (hL : 1 ≤ L)
    (harch : ∀ (σ : F →+* ℂ) i P, N • P = 0 → ∀ r, ‖σ (coord i P r)‖ ≤ Real.exp M)
    (hz : jointEnvelope (K:=F) (fun a => ∃ i, z i = a) Z₁)
    (hzA : ∀ (v : InfinitePlace F) i, ‖v.embedding (z i)‖ ≤ L)
    (hH₁ : 0 ≤ H₁) (hR₀ : 1 ≤ R₀),
    let X₂ := Real.log ((12*N^4:ℕ):ℝ)
    let X₁ := X₂ + M
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer (z)) cut
    let a := fun u y k m => (poly u y k).coeff m
    let price := fun (M N : ℝ) => normalizedLogNorm Q + D₀*M +
      J*(G + 2*M) + Real.log (J.factorial:ℝ) + cut*N
    let growth := H₀ + Real.log (((D₀:ℝ)+1)^Fintype.card ρ) +
      J * (G + Real.log ((((Fintype.card ρ:ℝ)+1)*((2:ℝ)+1)^Fintype.card ρ) *
        (((D₀+J*2:ℕ):ℝ)+1)))

    let s := psiRowCount (Fintype.card (MarkParam I₀ (PairIndex I₀))) (Fintype.card ρ)
      cut d J D₀ growth M L
    let recvHeight := psiRowRecvHeight D₀ J q cut G H₁ X₂ R₀
    ∀ (hrec : ∀ (v : ↥(receivingPlaces F place)),
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ u n, n ≤ cut → ∀ t ∈ terms u n, ∀ m, ‖σ ((P u n t).coeff m)‖ ≤ Real.exp H₁) ∧
      (‖σ ((12*N^4:ℕ):F)‖⁻¹ ≤ Real.exp X₂) ∧ (∀ i, ‖σ (z i)‖ ≤ R₀))
    (hdim : 1 ≤ d) (hN : ⌈R^31⌉₊^2 ≤ N) (hr : 2 ≤ R) (hy : R^200 ≤ Y)
    (hcard : c ≤ ⌈R^31⌉₊^2)
    (hf : ballThreshold F / Real.log 2 ≤ Y)
    (hprice : price X₁ Z₁ + s ≤ Y*Real.log 2)
    (hs : s ≤ Y*Real.log 2) (hrecv : recvHeight ≤ Y),
    jetRowCosts q place J a R c (Y*R^70) (Y*R^70) (Y*R^70) ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  obtain ⟨G,hG,h⟩ := chosenManyTorsionPsiRows_uniform e row col q place n g₂
  refine ⟨G,hG,?_⟩
  intro N _ B₀ S _ _ F _ _ _ _ β coord root x W U terms P index hom z cut J D₀ Q hQ H₀ hd hq hqA R c
    Z₁ M L H₁ R₀ Y hroot hc hM hL harch hz hzA hH₁ hR₀ X₂ X₁ poly a price growth s
    recvHeight hrec hdim hN hr hy hcard hf hprice hs hrecv
  have hy1 : 1 ≤ Y := (one_le_pow₀ (by linarith : 1 ≤ R)).trans hy
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs0 : 0 ≤ s := psiRowCount_nonneg _ _ _ _ _ _ _ _ _ hM hL
  have hX : 0 ≤ X₂ := Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ 12*N^4 from Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne N)))))
  obtain ⟨hheight,hrate⟩ := psiRowRec D₀ J q cut G H₁ X₂ R₀
    (Fact.out : q.Prime).one_le hG hH₁ hX hR₀
  let H := max 0 (price X₁ Z₁ + s)
  obtain ⟨sample,B,hsize,ne,hp,hp',hH,hball,hnum,hB⟩ :=
    psiRowSample (F:=F) (d:=d) (N:=N) R Y H hdim hN hr hy1 hf
      (le_max_left _ _) (max_le (by positivity) hprice)
  have hcn : c ≤ sample.card := hcard.trans hp
  obtain ⟨hfac,ha⟩ := psiRowFactor sample.card c R Y hr hy hnum hcn
  have hA := (directPsiRowA_le sample.card c hcn).trans ha
  have ham := (div_le_iff₀ hlog).mpr hs
  have hpr : price X₂ Z₁ + s ≤ Y * Real.log 2 := by
    refine le_trans (add_le_add_left ?_ _) hprice
    unfold price X₁
    gcongr <;> linarith
  obtain ⟨hco,hre,har⟩ := psiRowNumbers sample.card c B R Y (price X₂ Z₁+s)
    recvHeight (directPsiRowA sample.card c) (s / Real.log 2) hr hy1 hB hpr hfac hA ham hrecv
  refine h (N:=N) (S:=S) (T:=MarkParam I₀ (PairIndex I₀) →₀ ℕ) (B₀:=B₀) F β coord root terms P index z cut J D₀ Q hQ H₀ hd hq hqA R c _ _ _
    sample ⌈R^31⌉₊ B H (directPsiRowA sample.card c) recvHeight (s / Real.log 2) Z₁ M L
    hroot hc hM hL harch hz hzA (fun _ => s) (fun _ => hs0)
    (fun _ u => psiRowCount_bound (U u) (hom u) _ _ _ _ _ _ _ _ hL) ?_ ?_ ?_
  · intro v
    obtain ⟨hP,hV,hz'⟩ := hrec v
    exact ⟨H₁,X₂,R₀,hH₁,hX,hR₀,hP,hV,hz',hrate⟩
  · rw [psiRowCost_const]
    exact le_max_right _ _
  · refine ⟨ne,hp,hp',hH,hball,directPsiRowA_nonneg _ _,directPsiRowA_bound _ _,
      hheight,fun _ => le_rfl,?_,hre,(directPsiRowArch sample.card c
        (div_nonneg hs0 hlog.le)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) har)⟩
    rw [psiRowCost_const F s]
    exact hco
#print axioms psiManyTorsionRows
end Q484.Signed.Direct
