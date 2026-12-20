import Q484.SignedFull.DirectPsiDyadicAll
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


open Q484.Scales Filter Q484.HeightDisk
open Q484.CrystalFull Q484.HeightFull
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
theorem psiManyTorsionRows_shared [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (E : I₀ → WeierstrassCurve ℚ)
    (fixed : Fin 2 ⊕ Fin 2 → WeierstrassCurve K)
    (a1 : ∀ i, IsIntegral ℤ (fixed i).a₁) (a2 : ∀ i, IsIntegral ℤ (fixed i).a₂)
    (a3 : ∀ i, IsIntegral ℤ (fixed i).a₃) (a4 : ∀ i, IsIntegral ℤ (fixed i).a₄)
    (a6 : ∀ i, IsIntegral ℤ (fixed i).a₆)
    (W T : I₀ → PowerSeries ℚ)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂) (h3 : ∀ i, IsIntegral ℤ (E i).a₃)
    (h4 : ∀ i, IsIntegral ℤ (E i).a₄) (h6 : ∀ i, IsIntegral ℤ (E i).a₆)
    (hw : ∀ i, LongWEquation (E i) (W i)) (hflow : ∀ i, PowerSeries.derivative (PowerSeries.X*T i) = PowerSeries.subst (PowerSeries.X*T i) (longField (E i) (W i)))
 (n₀ : ℕ) (L : PsiAxis I₀ → Type) [∀ i, Fintype (L i)] (χ : Sigma L ≃ PairIndex I₀) (z₀ : I₀ → ℚ)
    (r b : ℕ) (hr : 1 ≤ r) (hdim : 1 ≤ d)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (eF : ℕ) (BF : ℝ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁) :
    ∀ (B : PsiAxis I₀ → WeierstrassCurve K) (_ : B = Sum.elim (fun i => (E i).baseChange K) fixed)
      [∀ i, (B i).IsElliptic] [∀ i, (markedShort ((B i).c₄/12) ((B i).c₆/216)).IsElliptic]
      {A₀ : PsiAxis I₀ → AbelianVariety K}
      (e₀ : ∀ i, (A₀ i).variety.left ⟶ space (Fin 3) K)
      (_ : ∀ i (σ : K →+* ℂ), letI := σ.toAlgebra
                              letI := vectorArchShortElliptic ((B i).c₄/12) ((B i).c₆/216) σ
                              VectorArchInput (A:=A₀ i) (e₀ i) (markedShort ((B i).c₄/12) ((B i).c₆/216))),
    (∀ i : I₀, (B (.inl i)).c₄/12 = algebraMap ℚ K ((E i).c₄/12)) ∧
    let ξ := fun i => scalarSeries (longX (W i)⁻¹ (T i) (E i).b₂)

    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let pack := precision α m (Δ i)
    let cut := ⌈C₁*pack⌉₊
    let A := pack*R^(b+14)
    let N := m^(2*r)
    ∀ [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F] [DecidableEq F]
      (k : Type) [Field k] [DecidableEq k] (D₀ : PsiAxis I₀ → WeierstrassCurve k)
      (_ : ∀ i, Nat.card {P : (D₀ i).toAffine.Point // N • P = 0} = N^2),
      let E' := fun i => (B i).baseChange F
      ∀ equiv : ∀ i, killedBy N (E' i).toAffine.Point ≃+ killedBy N (D₀ i).toAffine.Point,
      ∃ slopes : ∀ i, (D₀ i).toAffine.Point → F,
      let coord := fun i => psiManyCoord (D₀ i) (E' i) (equiv i) (slopes i)
      (∀ i, JetModelSlopeLaw (D₀ i) (E' i) (equiv i) (slopes i)) ∧
        (∀ i P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P j)) ∧
        (∀ (σ : F →+* ℂ) i P, N • P = 0 → ∀ j, ‖σ (coord i P j)‖ ≤ Real.exp (R^2)) ∧
      ∀ {S : Type} [Fintype S] (β : ∀ i, killedBy N (D₀ i).toAffine.Point ≃+ ZMod N × ZMod N)
        (root : ZMod N → F),
    let x := fun y : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd y)
    let W := chosenManyGeneratorField (I:=I₀) (J:=PairIndex I₀) (algebraMap K F (n₀:K)) (fun t => algebraMap K F ((B t).c₄/12))
    ∀ (p : S → MvPolynomial (Unit × P L) F),
    let U := fun u => psiManyChartSeries (fun i => algebraMap ℚ F ((E i).c₄/12)) n₀ row col
      (fun i => PowerSeries.map (algebraMap ℚ F) (ξ i)) χ (p u)
    let terms := fun u => chosenTotalTerms (U u)
    let P := fun u => chosenTotalCoeff (U u)
    let index := fun (_ : S) => @chosenTotalIndex (MarkParam I₀ (PairIndex I₀)) _
    ∀ (J bits c : ℕ),
    let z := fun i => algebraMap ℚ F (z₀ i)
    let poly := fun u y k => jetCut
      ((chosenPsiSeries e row col W (x y) (terms u) (P u) (index u) k).layer z) cut
    let a := fun u y k j => (poly u y k).coeff j
    let price := A*R^(b+11)*R^70
    ∀ (φ₀ : F →+* ℂ) (ii : F), φ₀ ii = Complex.I →
    ∀ (D : ℕ) (G : ℝ), 0 ≤ G → (∀ a, (p a).totalDegree ≤ D) →
    (∀ a j, ∃ x y : ℤ, (2:F)^bits * (p a).coeff j = (x:F)+(y:F)*ii) →
    (∀ a j, ‖φ₀ ((p a).coeff j)‖ ≤ Real.exp G) →
    (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
    (∀ t, root t ^ N = 1) →
    (J:ℝ) ≤ A →
    c ≤ ⌈R^31⌉₊^2 → (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
    jetRowCosts q place J a R c price price price ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  intro B heq _ _ A₀ e₀ input
  subst B
  let B : PsiAxis I₀ → WeierstrassCurve K := Sum.elim (fun i => (E i).baseChange K) fixed
  refine ⟨fun i => psiManyCoord_base_c4 K (E i), ?_⟩
  intro ξ
  filter_upwards [psiManyTorsionRows_dyadic e row col q place (n₀:K) (fun i => (B i).c₄/12)
    E W T h1 h2 h3 h4 h6 hw hflow n₀ L χ z₀ r b hr hdim scale eF BF hα hc,
    scale.m_top.eventually (psiManyCoord_long_bounds B
    (fun i σ => psiManyCoord_period_input (e₀ i) (B i) σ (input i σ))
    (fun j => by cases j with | inl i => exact psiManyCoord_base_a1 K (E i) (h1 i) | inr i => exact a1 i)
    (fun j => by cases j with | inl i => exact psiManyCoord_base_a2 K (E i) (h2 i) | inr i => exact a2 i)
    (fun j => by cases j with | inl i => exact psiManyCoord_base_a3 K (E i) (h3 i) | inr i => exact a3 i)
    (fun j => by cases j with | inl i => exact psiManyCoord_base_a4 K (E i) (h4 i) | inr i => exact a4 i)
    (fun j => by cases j with | inl i => exact psiManyCoord_base_a6 K (E i) (h6 i) | inr i => exact a6 i)
    r b)] with i rows bound
  intro m R pack cut A N _ F _ _ _ _ _ k _ _ D₀ card E' equiv
  obtain ⟨slopes,law,hcoord,harch,hM,hM'⟩ := bound F k D₀ card equiv
  refine ⟨slopes,?_⟩
  intro coord
  refine ⟨law,hcoord,harch,?_⟩
  intro S _ β root x W₀ p U terms P index J bits c z poly a price φ₀ ii hii D G hg hdeg hdy ha hD hG hroot hj hcard hf
  exact rows (B₀:=fun i => (D₀ i).toAffine.Point) (S:=S) F β coord root p J bits c (R^2)
    φ₀ ii hii D G hg hdeg hdy (psiDyadic_all φ₀ ii hii p bits G hdy ha) hD hG hroot hcoord harch hj hM hM' hcard hf
#print axioms psiManyTorsionRows_shared
end Q484.Signed.Direct
