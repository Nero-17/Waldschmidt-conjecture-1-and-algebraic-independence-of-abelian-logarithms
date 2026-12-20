import Q484.HeightFull.ChosenStageRows
import Q484.SignedFull.DirectPsiRowDyadic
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


open Q484.Scales Filter Q484.HeightDisk Q484.TraceNext Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Criterion
theorem chosenTowerRows [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : PowerSeries.derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField E W))
 (n₀ : ℕ) (L : PsiAxis I₀ → Type) [∀ i, Fintype (L i)] (χ : Sigma L ≃ PairIndex I₀) (z₀ : I₀ → ℚ)
    (r b : ℕ) (hr : 1 ≤ r) (hdim : 1 ≤ d)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (eF : ℕ) (BF : ℝ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁) :
    let ξ := scalarSeries (longX W⁻¹ T E.b₂)

    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let pack := precision α m (Δ i)
    let cut := ⌈C₁*pack⌉₊
    let A := pack*R^(b+14)
    let N := m^(2*r)
    ∀ [NeZero N] {B₀ : Type} [AddCommGroup B₀] [Fintype (BoundedFrequency d m)] (F : Type) [Field F] [NumberField F] [Algebra Base F]
      (β : killedBy N B₀ ≃+ ZMod N × ZMod N) (coord : B₀ → Fin 3 → F) (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenGeneratorField (I:=I₀) (J:=PairIndex I₀) (n₀:F) (algebraMap ℚ F (E.c₄/12))
    ∀ (p : BoundedFrequency d m → MvPolynomial (Unit × P L) F),
    let U := fun u => psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
      (PowerSeries.map (algebraMap ℚ F) ξ) χ (p u)
    let terms := fun u => chosenTotalTerms (U u)
    let coeffs := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : BoundedFrequency d m) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (J bits : ℕ) (M : ℝ),
    let z := fun i => algebraMap ℚ F (z₀ i)
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (coeffs u) (index u) k).layer z) cut

    let price := A*R^(b+11)*R^70
    ∀ (φ₀ : F →+* ℂ) (ii : F), φ₀ ii = Complex.I →
    ∀ (D : ℕ) (G : ℝ), 0 ≤ G → (∀ a, (p a).totalDegree ≤ D) →
    (∀ a j, ∃ x y : ℤ, (2:F)^bits * (p a).coeff j = (x:F)+(y:F)*ii) →
    (∀ (ψ : F →+* ℂ) a j, ‖ψ ((p a).coeff j)‖ ≤ Real.exp G) →
    (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
    (∀ t, root t ^ N = 1) →
    (∀ P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P j)) →
    (∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ j, ‖σ (coord P j)‖ ≤ Real.exp M) →
    (J:ℝ) ≤ A → 0 ≤ M → M ≤ R^(b+2) →
    (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
    ∀ [Nonempty (↥(primesOverFinset place (𝓞 F)))] [Nonempty (JetIndex d J)]
      (a₀ c : ℕ) (ok : Multiplicative (Fin d → ZMod N) → Prop)
      (entries : BoundedFrequency d m → Multiplicative (Fin d → ZMod N) → (Fin d → ℕ) → F),
    let values := fun u y k => if ok y then entries u y k else 0
    let costU := (m:ℝ)*R^(b+a₀+200)*R^70
    let recvHeight := (m:ℝ)*R^(b+200)
    let bound := (m:ℝ)*R^(b+a₀+271)
    2 ≤ R → 1 ≤ m →
    jetRowCosts q place J (fun u (y : Fin d → ZMod N) k (_ : Unit) => values u (Multiplicative.ofAdd y) k) R c costU costU costU →
    jetRowCosts (I:=Multiplicative (Fin d → ZMod N)) q place J
      (fun u y k (_ : Unit) => values u y k) R c costU costU costU ∧
    jetRowCosts (I:=Multiplicative (Fin d → ZMod N)) q place J
      (fun u y k j => (poly u y.toAdd k).coeff j) R 0 price price price ∧
    (∀ u (y : Multiplicative (Fin d → ZMod N)) k, (∑ t, k t) ≤ J →
      (poly u y.toAdd k).totalDegree ≤ cut+J) ∧
    0 ≤ recvHeight ∧ 0 ≤ bound ∧ costU ≤ bound ∧ recvHeight+R^192 ≤ bound := by
  intro ξ
  filter_upwards [psiTorsionRows_dyadic e row col q place (n₀:ℚ) E W T h1 h2 h3 h4 h6
    hw hflow n₀ L χ z₀ r b hr hdim scale eF BF hα hc] with i rows
  intro m R pack cut A N _ B₀ _ _ F _ _ _ β coord root x W₀ p U terms P index J bits M z poly price
    φ₀ ii hii D G hg hdeg hdy ha hD hG hroot hcoord harch hj hm₀ hm₁ hf _ _ a₀ c ok entries values costU
    recvHeight bound hR hm data
  have paid := rows (B₀:=B₀) (S:=BoundedFrequency d m) F β coord root p J bits 0 M
    φ₀ ii hii D G hg hdeg hdy ha hD hG hroot hcoord harch hj hm₀ hm₁ (Nat.zero_le _) hf
  simp only [map_natCast] at paid
  obtain ⟨h₁,h₂⟩ := psiRowField_pair (J:=J) q place
    (fun u y => values u (Multiplicative.ofAdd y)) poly data paid.1
  exact ⟨h₁,h₂,fun u y => paid.2 u y.toAdd,psiRowM m R b a₀ hR hm⟩

#print axioms chosenTowerRows
end Q484.Signed.Direct
