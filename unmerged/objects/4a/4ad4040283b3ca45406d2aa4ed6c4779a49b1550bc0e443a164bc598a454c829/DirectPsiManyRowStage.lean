import Q484.SignedFull.DirectPsiManyRowChain
import Q484.SignedFull.DirectPsiRowFullScale
import Q484.SignedFull.DirectPsiRowPrimes
import Q484.SignedFull.DirectPsiRowClear
import Q484.SignedFull.DirectPsiRowScale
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
theorem psiManyTorsionRows_stage [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (n : K) (g₂ : PsiAxis I₀ → K) (z₀ : I₀ → ℚ)
    (r b : ℕ) (hr : 1 ≤ r) (hdim : 1 ≤ d) :

    ∀ᶠ m : ℕ in atTop, let R := smoothR m
    let N := m^(2*r)
    ∀ [NeZero N] {B₀ : PsiAxis I₀ → Type} {S : Type} [∀ i, AddCommGroup (B₀ i)] [Fintype S] (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F]
      (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B₀ i → Fin 3 → F) (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenManyGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap K F n) (fun t => algebraMap K F (g₂ t))
    ∀ (U : S → ChosenTotalSeries I₀ (PairIndex I₀) ρ F),
    let terms := fun u => chosenTotalTerms (U u)
    let P := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : S) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (hom : ∀ u h, (PowerSeries.coeff h (U u)).IsHomogeneous h)

    (cut J D₀ bits c : ℕ) (M A : ℝ),
    let Q := Ideal.span {((2:𝓞 F)^bits)} * Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)}
    let z := fun i => algebraMap ℚ F (z₀ i)
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer z) cut
    let a := fun u y k j => (poly u y k).coeff j
    let price := A*R^(b+10)*R^70
    Q ≠ ⊥ → normalizedLogNorm Q ≤ A →
    (∀ u h, h ≤ cut → ∀ t, gridIdealClear Q (P u h t) ∧ (P u h t).totalDegree ≤ D₀ ∧
      ∀ φ : F →+* ℂ, simplexMass (MvPolynomial.map φ (P u h t)) ≤ Real.exp A) →
    (∀ t, root t ^ N = 1) →
    (∀ i P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P j)) →
    (∀ (σ : F →+* ℂ) i P, N • P = 0 → ∀ j, ‖σ (coord i P j)‖ ≤ Real.exp M) →
    (m:ℝ) ≤ A → A ≤ (m:ℝ)^2 → (cut:ℝ) ≤ A → (J:ℝ) ≤ A → (D₀:ℝ) ≤ A →
    0 ≤ M → M ≤ R^(b+1) → Real.log ((12*N^4:ℕ):ℝ) ≤ R^(b+1) →
    c ≤ ⌈R^31⌉₊^2 → ballThreshold F / Real.log 2 ≤ A →
    jetRowCosts q place J a R c price price price ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  obtain ⟨G,hG,h⟩ := psiManyTorsionRows e row col q place n g₂
  obtain ⟨Z₁,L,_,hL,hz⟩ := psiRowCost_rat z₀
  obtain ⟨R₀,hR₀,hz'⟩ := psiRowPrimes z₀
  filter_upwards [psiRowFullScale (Fintype.card (MarkParam I₀ (PairIndex I₀)))
      (Fintype.card ρ) d (b+1),psiRowScale,smooth_top.eventually (eventually_ge_atTop G),
    smooth_top.eventually (eventually_ge_atTop Z₁),smooth_top.eventually (eventually_ge_atTop (Real.log L)),
    smooth_top.eventually (eventually_ge_atTop (Real.log R₀)),smooth_top.eventually
      (eventually_ge_atTop (Real.log q))] with m hs hscale hg hz₁ hl hr₀ hq
  intro R N _ B₀ S _ _ F _ _ _ _ β coord root x W U terms P index hom cut J D₀ bits c M A
    Q z poly a price hQ hcost hdata hroot hcoord harch hm ha hc hj hd hM hM' hX hcard hf
  obtain ⟨hrm,hN,hR⟩ := hscale r hr
  have he : R ≤ R^(b+1) := le_self_pow₀ (by exact le_trans (by norm_num : (1:ℝ)≤2) hR) (by omega)
  have hX₀ : 0 ≤ Real.log ((12*N^4:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 12*N^4 from Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne N)))))
  have hn : 0 ≤ normalizedLogNorm Q := by
    unfold Q
    rw [psiRowDenLog]
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (by
      have ht := Nat.factorial_pos (2*cut)
      positivity)))
  obtain ⟨hY,hprice,hsum,hrecv⟩ := hs A cut J D₀ q (normalizedLogNorm Q) A (normalizedLogNorm Q)
    _ M G Z₁ L R₀ hm ha hc hj hd hcost le_rfl hcost hX₀ hX hM hM' hG (le_trans hg he)
    (le_trans hz₁ he) hL (le_trans hl he) (le_trans hr₀ he) (le_trans hq he)
  have clear : ∀ u h, h ≤ cut → ∀ t, gridIdealClear Q (P u h t) := fun u h hh t => (hdata u h hh t).1
  obtain ⟨hzf,hza⟩ := hz F
  refine h (N:=N) (S:=S) (B₀:=B₀) F β coord root U hom z cut J D₀ Q hQ A
    (fun u h hh t _ => (hdata u h hh t).2.1) (psiRowIdeal F cut terms P clear) ?_
    R c Z₁ M L (normalizedLogNorm Q) R₀ (A*R^(b+10)) hroot hcoord hM hL harch
    (by simpa [z] using hzf) (by simpa [z] using hza) hn hR₀
    (psiRowClear F q place bits cut N terms P z R₀ clear (hz' Base F q place))
    hdim hN hR (hrm.trans (hm.trans hY)) hcard (hf.trans hY) hprice hsum hrecv
  intro φ u i hi t _ j
  have hu := simplexMass_partial (MvPolynomial.map φ (P u i t)) {j}
  rw [Finset.sum_singleton,coeff_map] at hu
  exact hu.trans ((hdata u i hi t).2.2 φ)
#print axioms psiManyTorsionRows_stage
end Q484.Signed.Direct
