import Q484.SignedFull.DirectPsiManyRowBoth
import Q484.SignedFull.DirectPsiMaskedStreamWindow
open Q484.MovingCompare Q484.TraceNext
import Q484.SignedFull.DirectPsiManyModelMap
import Q484.SignedFull.DirectPsiManyDepth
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
theorem psiManyTorsionRows_window [Nonempty (MarkParam I₀ (PairIndex I₀))] (e : Fin d ≃ Col I₀ (PairIndex I₀)) (row col : PairIndex I₀ → I₀)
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
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (eF : ℕ) (BF : ℝ) {α : ℝ} (hα : 0 < α) (k₀ a₀ : ℕ) (ha : α ≤ exponent d k₀) (hb : k₀+59 ≤ b) :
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
    let cut := ⌈41*pack⌉₊
    let A := pack*R^(b+14)
    let N := m^(2*r)
    ∀ [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra Base F] [DecidableEq F]
      (k : Type) [Field k] [DecidableEq k] (D₀ : PsiAxis I₀ → WeierstrassCurve k)
      (_ : ∀ i, Nat.card {P : (D₀ i).toAffine.Point // N • P = 0} = N^2),
      let E' := fun i => (B i).baseChange F
      ∀ equiv : ∀ i, killedBy N (E' i).toAffine.Point ≃+ killedBy N (D₀ i).toAffine.Point,
      let E₁ := psiManyModelMap F E fixed
      let g₂ := fun t => algebraMap K F ((B t).c₄/12)
      (∀ i, IsIntegral ℤ (E₁ i).a₁) ∧ (∀ i, IsIntegral ℤ (E₁ i).a₂) ∧
      (∀ i, IsIntegral ℤ (E₁ i).a₃) ∧ (∀ i, IsIntegral ℤ (E₁ i).a₄) ∧
      (∀ i, g₂ i = (E₁ i).c₄/12) ∧
      (∀ i, g₂ (.inl i) = algebraMap ℚ F ((E i).c₄/12)) ∧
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
    ∀ (J bits : ℕ),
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
    J ≤ m*⌈R⌉₊^(k₀+65) → (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
    let M := (m:ℝ)*R^(b+a₀+271)
    let costU := (m:ℝ)*R^(b+a₀+200)*R^70
    let lim := ((m:ℝ)*(Δ i:ℝ)^(2*exponent d k₀))*R^(((2*b+a₀+200+130:ℕ):ℝ)-1)
    M ≤ pack ∧ costU+2*price ≤ lim ∧
    jetRowCosts q place J a R 0 price price price ∧
      ∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  intro B heq _ _ A₀ e₀ input
  obtain ⟨halign,rows⟩ := psiManyTorsionRows_both e row col q place E fixed a1 a2 a3 a4 a6
    W T h1 h2 h3 h4 h6 hw hflow n₀ L χ z₀ r b hr hdim scale eF BF hα.le B heq e₀ input
  refine ⟨halign,?_⟩
  intro ξ
  filter_upwards [rows,psiMaskedStreamWindow scale hα ha b a₀ hb] with i h win
  intro m R pack cut A N _ F _ _ _ _ _ k _ _ D₀ card E' equiv E₁ g₂
  obtain ⟨ha₁,ha₂,ha₃,ha₄,hg,hm,slopes,law,hcoord,harch,hrows⟩ := h F k D₀ card equiv
  refine ⟨ha₁,ha₂,ha₃,ha₄,hg,hm,slopes,?_⟩
  intro coord
  refine ⟨law,hcoord,harch,?_⟩
  intro S _ β root x W₀ p U terms P index J bits z poly a price φ₀ ii hii D G hg₀ hdeg hdy ha₀ hD hG hroot hj hf M costU lim
  obtain ⟨hr₂,_,_,hmp,_,_,_,_,_,hjet,hlim,_⟩ := win
  have hr₁ : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) hr₂
  have hpack : (m:ℝ) ≤ pack := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg m)
    (one_le_pow₀ hr₁ : 1 ≤ R^(b+a₀+271))) hmp
  refine ⟨hmp,hlim,?_⟩
  have H := hrows β root p J bits φ₀ ii hii D G hg₀ hdeg hdy ha₀ hD hG hroot (hjet J hj) hpack hr₁ hf
  rw [psiManyCut] at H
  exact H
#print axioms psiManyTorsionRows_window
end Q484.Signed.Direct
