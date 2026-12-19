import Q484.HeightGrid.MarkStationDirection
import Q484.HeightGrid.MarkWeighted
import Q484.HeightGrid.MarkConstant
import Q484.SignedFull.RightSlice
import Q484.Local.FamilyEnvelope

namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor Q484.Crystal Q484.Readout Q484.Local
open scoped Classical NumberField
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {I J F X Y L W V Ξ : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] [Nonempty (MarkParam I J)]
    {base N factor cut d e p q : ℕ} {A B : ℝ}

theorem integral_weighted_model {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (σ : F →+* K) (hφ : ∀ x, φ (C x) = σ x)
    (letters : Ξ → Matrix X X K) (coeff : ℕ → F) (corr : Matrix X X F)
    (s : Finset ℕ) (digits : ℕ → List Ξ) (len : ℕ)
    (hm : ∀ z, MatrixExpansion c φ R base N factor cut d p A (letters z))
    (hw : ∀ i ∈ s, ∃ t : 𝓞 F, coeff i = algebraMap (𝓞 F) F t)
    (hc : ∀ i j, ∃ t : 𝓞 F, corr i j = algebraMap (𝓞 F) F t)
    (hwn : ∀ i ∈ s, ‖σ (coeff i)‖ ≤ 1)
    (hcn : ∀ i j, ‖σ (corr i j)‖ ≤ A^len)
    (hl : ∀ i ∈ s, (digits i).length ≤ len)
    (hR : ∀ i, 0 ≤ R i) (hA : 1 ≤ A) :
    MatrixExpansion c φ R base N factor cut (len*d) (len*p) (A^len)
      ((∑ i ∈ s, σ (coeff i) • ((digits i).map letters).prod) + corr.map σ) := by
  have weight (i) (hi : i ∈ s) : MatrixExpansion c φ R base N factor cut 0 0 1
      (σ (coeff i) • (1 : Matrix X X K)) := by
    have eq : σ (coeff i) • (1 : Matrix X X K) = (coeff i • (1 : Matrix X X F)).map σ := by
      ext j k
      by_cases h : j = k <;> simp [Matrix.one_apply,h]
    rw [eq]
    refine MatrixExpansion.constant c φ R σ hφ _ (Nat.zero_le _) (Nat.zero_le _) zero_le_one ?_ ?_
    · intro j k
      by_cases h : j = k
      · simpa [Matrix.one_apply,h] using hw i hi
      · exact ⟨0, by simp [Matrix.one_apply,h]⟩
    · intro j k
      by_cases h : j = k
      · simpa [Matrix.one_apply,h] using hwn i hi
      · simp [Matrix.one_apply,h]
  have hc' : MatrixExpansion c φ R base N factor cut (len*d+0) (len*p+0) (A^len*1) (corr.map σ) := by
    refine MatrixExpansion.constant c φ R σ hφ _ (Nat.zero_le _) (Nat.zero_le _)
      (by rw [mul_one]; exact pow_nonneg (zero_le_one.trans hA) _) ?_ ?_
    · intro i j
      simpa using hc i j
    · simpa only [mul_one] using hcn
  simpa only [Nat.add_zero,mul_one] using
    MatrixExpansion.weighted s (fun i => σ (coeff i)) digits (corr.map σ) len hm weight hc' hl hR hA zero_le_one

theorem integral_station_chart {U : Type} (r : ℕ)
    (places : Finset V) (c : I → F) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, CharZero (K v)] [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)]
    (φ : ∀ v, MvPolynomial (MarkParam I J) F →+* K v)
    (R : ↥places → MarkParam I J → ℝ)
    (σ : ∀ v, F →+* K v) (hφ : ∀ v x, φ v (C x) = σ v x)
    (z : F) (ops : L → Matrix X X F) (out : ∀ v, Word I J r → Matrix Y X (K v))
    (input : Matrix X Y F) (left : Matrix Y X F)
    (hleft : ∀ v, (z • left).map (σ v) = ∑ t, pureCoordinates (2*r) (direction I J (K v)) t • out v t)
    (words : W → List L) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (letters : ∀ v, Ξ → Matrix X X (K v)) (coeff : L → ℕ → F) (corr : L → Matrix X X F)
    (s : Finset ℕ) (digits : L → ℕ → List Ξ) (len : ℕ)
    (hm : ∀ v z, MatrixExpansion c (φ v) (R v) base N factor cut d p A (letters v z))
    (hw : ∀ l i, i ∈ s → ∃ t : 𝓞 F, coeff l i = algebraMap (𝓞 F) F t)
    (hc : ∀ l i j, ∃ t : 𝓞 F, corr l i j = algebraMap (𝓞 F) F t)
    (hwn : ∀ v l i, i ∈ s → ‖σ v (coeff l i)‖ ≤ 1)
    (hcn : ∀ v l i j, ‖σ v (corr l i j)‖ ≤ A^len)
    (hdig : ∀ l i, i ∈ s → (digits l i).length ≤ len)
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v)))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (shift : V → (W × Y) → Y → MvPolynomial U F) (cost : ℝ)
    (env : jointEnvelope (fun z => ∃ v ∈ places, ∃ i j d, (shift v i j).coeff d = z) cost)
    (δ : ℝ) (hd₀ : 0 ≤ δ) (hδ : δ ≤ A^len) :
    let model := fun v l => (∑ i ∈ s, σ v (coeff l i) • ((digits l i).map (letters v)).prod) + (corr l).map (σ v)
    let deg := e + (length * (len*d) + e)
    let jet := max deg (q + (length * (len*p) + q))
    (∀ v l i j, ‖σ v (ops l i j) - model v l i j‖ ≤ δ) →
    ∃ Term : Type, ∃ P : V → (W × Y) → Y → Word I J r → MarkSeries I J F Term,
      (∀ (v : ↥places) i j, ‖σ v ((z • sliceMatrix ops words left input) i j) -
        ∑ t, (∑' h, φ v ((P v.val i j t).layer c h)) * pureCoordinates (2*r) (direction I J (K v)) t‖ ≤
        B * (δ * (A^len)^length * B)) ∧
      (∀ (v : ↥places) i j t h, ∀ b ∈ (P v.val i j t).terms h,
        ‖φ v ((P v.val i j t).jet h b)‖ * ∏ l, R v ((P v.val i j t).index h b l) ≤ B*((A^len)^length*B)) ∧
      (∀ v ∈ places, ∀ i j t h, h ≤ cut → ∀ b ∈ (P v i j t).terms h,
        ((P v i j t).jet h b).totalDegree ≤ jet) ∧
      jointEnvelope (fun z => ∃ v ∈ places, ∃ i j d, (shift v i j).coeff d = z) cost ∧
      (∀ v ∈ places, ∀ i j t, (P v i j t).integralTerms c base N factor cut deg jet) := by
  intro model deg jet herr
  have hp (v : ↥places) (l : L) := integral_weighted_model c (φ v) (R v) (σ v) (hφ v)
    (letters v) (coeff l) (corr l) s (digits l) len (hm v) (hw l) (hc l)
    (hwn v l) (hcn v l) (hdig l) (hR v) hA
  obtain ⟨Term,P,hs,hg,hdeg,hint⟩ := MatrixExpansion.station_map_residual places c K φ R σ z
    ops out input (fun v t => pureCoordinates (2*r) (direction I J (K v)) t)
    left hleft words length hl model δ hd₀ hδ herr (fun v t => direction_norm r t)
    hp ho hi hR (one_le_pow₀ hA) hB
  refine ⟨Term,P,hs,hg,?_,env,?_⟩
  · exact fun v hv i j t h hh b hb => (hdeg v hv i j t h hh b hb).trans (le_max_left _ _)
  · intro v hv i j t h hh b hb
    obtain ⟨orders,k,u,w,pos,hord,hk,hu,hw,clear⟩ := hint v hv i j t h hh b hb
    have hj : q + (length * (len*p) + q) ≤ jet := le_max_right _ _
    exact ⟨orders,k,u,w,pos,hord,hk.trans hj,hu.trans (Nat.add_le_add_left hj _),
      hw.trans (Nat.add_le_add_left hj _),clear⟩

#print axioms integral_weighted_model
#print axioms integral_station_chart
end Q484.HeightGrid
