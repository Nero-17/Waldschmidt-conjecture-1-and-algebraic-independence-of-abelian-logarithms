import Q484.HeightFull.ChosenManyPsiSeries
import Q484.SignedFull.DirectPsiManyRowStage
import Q484.SignedFull.DirectPsiRowFieldSize
import Q484.SignedFull.DirectPsiRowLog
import Q484.HeightFull.ChosenPsiDyadicStage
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


open Q484.Scales Filter
theorem psiManyTorsionRows_actual [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (n : K) (g₂ : PsiAxis I₀ → K) (g : I₀ → ℚ) (n₀ : ℕ) (ξ : I₀ → PowerSeries ℚ) (L : PsiAxis I₀ → Type) (χ : Sigma L ≃ PairIndex I₀) (z₀ : I₀ → ℚ)
    (r b : ℕ) (hr : 1 ≤ r) (hdim : 1 ≤ d)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (eF : ℕ) (BF : ℝ) {α C₁ : ℝ} (hα : 0 ≤ α) :

    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let pack := precision α m (Δ i)
    let cut := ⌈C₁*pack⌉₊
    let A := pack*R^(b+14)
    let N := m^(2*r)
    ∀ [NeZero N] {B₀ : PsiAxis I₀ → Type} {S : Type} [∀ i, AddCommGroup (B₀ i)] [Fintype S] (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F]
      (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B₀ i → Fin 3 → F) (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenManyGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap K F n) (fun t => algebraMap K F (g₂ t))
    ∀ (p : S → MvPolynomial (Unit × P L) F),
    let U := fun u => psiManyChartSeries (fun i => algebraMap ℚ F (g i)) n₀ row col
      (fun i => PowerSeries.map (algebraMap ℚ F) (ξ i)) χ (p u)
    let terms := fun u => chosenTotalTerms (U u)
    let P := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : S) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (J bits c : ℕ) (M : ℝ),
    let Q := Ideal.span {((2:𝓞 F)^bits)} * Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)}
    let z := fun i => algebraMap ℚ F (z₀ i)
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer z) cut
    let a := fun u y k j => (poly u y k).coeff j
    let price := A*R^(b+11)*R^70
    (cut:ℝ) ≤ pack*R^2 → Q ≠ ⊥ → normalizedLogNorm Q ≤ pack*R^(b+8) →
    (∀ u h, h ≤ cut → ∀ t, gridIdealClear Q (P u h t) ∧ ((P u h t).totalDegree:ℝ) ≤ pack*R^(b+8) ∧
      ∀ φ : F →+* ℂ, simplexMass (MvPolynomial.map φ (P u h t)) ≤ Real.exp A) →
    (∀ t, root t ^ N = 1) →
    (∀ i P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P j)) →
    (∀ (σ : F →+* ℂ) i P, N • P = 0 → ∀ j, ‖σ (coord i P j)‖ ≤ Real.exp M) →
    (J:ℝ) ≤ A → 0 ≤ M → M ≤ R^(b+2) →
    c ≤ ⌈R^31⌉₊^2 → (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
    jetRowCosts q place J a R c price price price ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  filter_upwards [scale.m_top.eventually (psiManyTorsionRows_stage e row col q place n g₂ z₀ r (b+1) hr hdim),
      scale.m_top.eventually (psiRowLog r), psiRowFieldSize scale eF BF hα,
      scale.precision_square α ((b+14:ℕ):ℝ),scale.D_top.eventually (eventually_ge_atTop 1),
      (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i stage hlog field hs hd hr'
  intro m R pack cut A N _ B₀ S _ _ F _ _ _ _ β coord root x W p U terms P index J bits c M Q z poly a
    price hcut hQ hcost hdata hroot hcoord harch hj hM hM' hcard hf
  have hp : (m:ℝ) ≤ pack := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (show 0 ≤ 2*α by positivity))
  have hp' := (Nat.cast_nonneg m (α:=ℝ)).trans hp
  have hR : 1 ≤ R := hr'
  have hw : pack ≤ A := le_mul_of_one_le_right hp' (one_le_pow₀ hR)
  have aux : ∀ t : ℕ, t ≤ b+14 → pack*R^t ≤ A := fun t ht =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR ht) hp'
  refine stage (B₀:=B₀) (S:=S) F β coord root U
    (fun u => psiManyChartSeries_hom _ _ _ _ _ _ (p u)) cut J ⌊A⌋₊ bits c M A hQ
    (hcost.trans (aux _ (by omega))) ?_ hroot hcoord harch (hp.trans hw) ?_
    (hcut.trans (aux _ (by omega))) hj (Nat.floor_le (hp'.trans hw)) hM hM'
    (le_trans hlog (pow_le_pow_right₀ hR (by omega))) hcard ((field F hf).1.trans hw)
  · intro u h hh t
    obtain ⟨clear,deg,mass⟩ := hdata u h hh t
    exact ⟨clear,Nat.le_floor (deg.trans (aux _ (by omega))),mass⟩
  · simpa only [Real.rpow_natCast] using hs
#print axioms psiManyTorsionRows_actual
end Q484.Signed.Direct
