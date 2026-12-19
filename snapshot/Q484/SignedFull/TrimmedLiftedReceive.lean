import Q484.SignedFull.TrimmedLiftedStation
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


theorem station_integral_norm {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (ℓ : ℕ) [Fact ℓ.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(ℓ : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))) {a : F}
    (ha : ∃ t : 𝓞 F, a = algebraMap (𝓞 F) F t) :
    ‖algebraMap F (receiveField F ℓ place v) a‖ ≤ 1 := by
  obtain ⟨t,rfl⟩ := ha
  exact (receive_localRing F ℓ place v _).mpr (Q484.Upper.nodeRing_mem F v.val t)

theorem integral_station_receive {U : Type} (r : ℕ)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (ℓ : ℕ) [Fact ℓ.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(ℓ : ℤ)})] (c : I → F) :
    let places := primesOverFinset place (𝓞 F)
    let K := receiveField F ℓ place
    let σ := fun v => algebraMap F (K v)
    ∀ (x : ∀ v, MarkParam I J → K v) (R : ↥places → MarkParam I J → ℝ),
    let φ := fun v => (eval (x v)).comp (MvPolynomial.map (σ v))
    ∀ (z : F) (ops : L → Matrix X X F) (out : ∀ v, Word I J r → Matrix Y X (K v))
    (input : Matrix X Y F) (left : Matrix Y X F)
    (hleft : ∀ v, (z • left).map (σ v) = ∑ t, pureCoordinates (2*r) (direction I J (K v)) t • out v t)
    (words : W → List L) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (letters : ∀ v, Ξ → Matrix X X (K v)) (coeff : L → ℕ → F) (corr : L → Matrix X X F)
    (s : Finset ℕ) (digits : L → ℕ → List Ξ) (len : ℕ)
    (hm : ∀ v z, MatrixExpansion c (φ v) (R v) base N factor cut d p A (letters v z))
    (hw : ∀ l i, i ∈ s → ∃ t : 𝓞 F, coeff l i = algebraMap (𝓞 F) F t)
    (hc : ∀ l i j, ∃ t : 𝓞 F, corr l i j = algebraMap (𝓞 F) F t)
    (hdig : ∀ l i, i ∈ s → (digits l i).length ≤ len)
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v)))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (shift : Ideal (𝓞 F) → (W × Y) → Y → MvPolynomial U F) (cost : ℝ)
    (env : jointEnvelope (fun z => ∃ v ∈ places, ∃ i j d, (shift v i j).coeff d = z) cost)
    (δ : ℝ) (hd₀ : 0 ≤ δ) (hδ : δ ≤ A^len),
    let model := fun v l => (∑ i ∈ s, σ v (coeff l i) • ((digits l i).map (letters v)).prod) + (corr l).map (σ v)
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
      (∀ v ∈ places, ∀ i j t, (P v i j t).integralTerms c base N factor cut deg jet) := by
  intro places K σ x R φ z ops out input left hleft words length hl letters coeff corr s digits len
    hm hw hc hdig ho hi hR hA hB shift cost env δ hd₀ hδ
  exact integral_station_chart r places c K φ R σ
    (fun v t => by simp only [φ, RingHom.comp_apply, map_C, eval_C])
    z ops out input left hleft words length hl letters coeff corr s digits len hm hw hc
    (fun v l i hi => station_integral_norm ℓ place v (hw l i hi))
    (fun v l i j => (station_integral_norm ℓ place v (hc l i j)).trans (one_le_pow₀ hA))
    hdig ho hi hR hA hB shift cost env δ hd₀ hδ

#print axioms integral_station_receive
end Q484.HeightGrid
