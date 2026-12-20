import Q484.SignedFull.TrimmedLiftedReceive
import Q484.SignedFull.RightFiniteSampledJoint
import Q484.HeightGrid.MarkDyadic

namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor Q484.Crystal Q484.Readout Q484.Local Q484.Division IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {I J F X Y L W V Ξ : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] [Nonempty (MarkParam I J)]
    {base N factor cut d e p q : ℕ} {A B : ℝ}


open Q484.Spectral Q484.Smooth Q484.MovingCompare Q484.Criterion
def JointStationSeries {m s₀ : ℕ} {U : Type} [Fintype U] (r : ℕ)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (ℓ : ℕ) [Fact ℓ.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(ℓ : ℤ)})] (c : I → F) : Prop :=
    let places := primesOverFinset place (𝓞 F)
    let K := receiveField F ℓ place
    let σ := fun v => algebraMap F (K v)
    ∀ (x : ∀ v, MarkParam I J → K v) (R : ↥places → MarkParam I J → ℝ),
    let φ := fun v => (eval (x v)).comp (MvPolynomial.map (σ v))
    ∀ (z : F) (ops : Fin (m*s₀) × Bool → Matrix X X F) (out : ∀ v, Word I J r → Matrix Y X (K v))
    (input : Matrix X Y F) (left : Matrix Y X F)
    (hleft : ∀ v, (z • left).map (σ v) = ∑ t, pureCoordinates (2*r) (direction I J (K v)) t • out v t)
    (words : W → List (Fin (m*s₀) × Bool)) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (letters : ∀ v, Ξ → Matrix X X (K v)) (coeff : Fin (m*s₀) × Bool → ℕ → F) (corr : Fin (m*s₀) × Bool → Matrix X X F)
    (s : Finset ℕ) (digits : Fin (m*s₀) × Bool → ℤ → List Ξ) (u : Fin (m*s₀) × Bool → ℕ → ℤ) (len : ℕ)
    (hm : ∀ v z, MatrixExpansion c (φ v) (R v) base N factor cut d p A (letters v z))
    (hw : ∀ l i, i ∈ s → ∃ t : 𝓞 F, coeff l i = algebraMap (𝓞 F) F t)
    (hc : ∀ l i j, ∃ t : 𝓞 F, corr l i j = algebraMap (𝓞 F) F t)
    (hdig : ∀ l i, i ∈ s → (digits l (u l i)).length ≤ len)
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v)))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (letter : ↥places → Ξ → Matrix X X (MvPolynomial U F)) {d₀ : ℕ}
    (hdeg : ∀ v a i j, (letter v a i j).totalDegree ≤ d₀)
    {H G E D₁ D₂ D₃ : ℝ}
    (hop : jointEnvelope (fun b => ∃ v t i j e, (letter v t i j).coeff e = b) H)
    (hcoeff : jointEnvelope (fun b => ∃ t a, a ∈ s ∧ coeff t a = b) G)
    (hcorr : jointEnvelope (fun b => ∃ t i j, corr t i j = b) E)
    (hout : jointEnvelope (fun b => ∃ i j, left i j = b) D₁)
    (hin : jointEnvelope (fun b => ∃ i j, input i j = b) D₂)
    (hz : jointEnvelope (fun b => z = b) D₃)
    (δ : ℝ) (hd₀ : 0 ≤ δ) (hδ : δ ≤ A^len),
    let ext := fun v => if hv : v ∈ places then letter ⟨v,hv⟩ else 0
    let basis := entryBasis (Ξ := Ξ) (X := X) (F := F)
    let cf := fun v a (b : X × X) => ext v a b.1 b.2
    let rawOp := fun v => sampledOps (weightedLetters basis (cf v) Finset.univ) digits u
    let poly := fun v t => (∑ a ∈ s, (C (coeff t a) : MvPolynomial U F) • rawOp v t a) + (corr t).map C
    let shift := fun v i j => (C z : MvPolynomial U F) * sliceMatrix (poly v) words (left.map C) (input.map C) i j
    let inner := len * (H + Real.log (max 1 (Fintype.card X : ℝ) * ((d₀ : ℝ)+1)^Fintype.card U))
       + G + Real.log ((s.card : ℝ)+1) + E + Real.log 2
    let cost := length * (inner + Real.log (max 1 (Fintype.card X : ℝ) * (((len*d₀ : ℕ) : ℝ)+1)^Fintype.card U))
       + D₂ + Real.log ((Fintype.card X : ℝ)+1) + D₁ + Real.log ((Fintype.card X : ℝ)+1) + D₃
    let model := fun v l => (∑ i ∈ s, σ v (coeff l i) • ((digits l (u l i)).map (letters v)).prod) + (corr l).map (σ v)
    let deg := e + (length * (len*d) + e)
    let jet := max deg (q + (length * (len*p) + q))
    (∀ v l i j, ‖σ v (ops l i j) - model v l i j‖ ≤ δ) →
    ∃ Term : Type, ∃ P : Ideal (𝓞 F) → (W × Y) → Y → Word I J r → MarkSeries I J F Term,
      (∀ (v : ↥places) i j, ‖σ v ((z • sliceMatrix ops words left input) i j) -
        ∑ t, (∑' h, φ v ((P v.val i j t).layer c h)) * pureCoordinates (2*r) (direction I J (K v)) t‖ ≤
        B * (δ * (A^len)^length * B)) ∧
      (∀ (v : ↥places) i j t h, ∀ b ∈ (P v.val i j t).terms h,
        ‖φ v ((P v.val i j t).jet h b)‖ * ∏ l, R v ((P v.val i j t).index h b l) ≤ B*((A^len)^length*B)) ∧
      (∀ v ∈ places, ∀ i j t h, h ≤ cut → ∀ b ∈ (P v i j t).terms h,
        ((P v i j t).jet h b).totalDegree ≤ jet) ∧
      jointEnvelope (fun z => ∃ v ∈ places, ∃ i j d, (shift v i j).coeff d = z) cost ∧
      (∀ v ∈ places, ∀ i j t, (P v i j t).integralTerms c base N factor cut deg jet)
theorem integral_sample_receive {m s₀ : ℕ} {U : Type} [Fintype U] (r : ℕ)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (ℓ : ℕ) [Fact ℓ.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(ℓ : ℤ)})] (c : I → F) :
    JointStationSeries (J := J) (X := X) (Y := Y) (W := W) (Ξ := Ξ) (U := U)
      (base := base) (N := N) (factor := factor) (cut := cut) (d := d) (e := e)
      (p := p) (q := q) (A := A) (B := B) (m := m) (s₀ := s₀) r ℓ place c := by
  unfold JointStationSeries
  intro places K σ x R φ z ops out input left hleft words length hl letters coeff corr s digits u len
    hm hw hc hdig ho hi hR hA hB letter d₀ hdeg H G E D₁ D₂ D₃ hop hcoeff hcorr hout hin hz
    δ hd₀ hδ ext basis cf rawOp poly shift inner cost
  exact integral_station_receive r ℓ place c x R z ops out input left hleft words length hl letters coeff corr s
    (fun l i => digits l (u l i)) len hm hw hc hdig ho hi hR hA hB shift cost
    (right_finite_sampled_joint places letter digits u s coeff corr hdeg hdig hop hcoeff hcorr
      words left input z hl hout hin hz) δ hd₀ hδ
#print axioms integral_sample_receive
end Q484.HeightGrid

