import Q484.HeightGrid.MarkStationPrecision
import Q484.HeightFull.ReceiveSeries

namespace Q484.HeightGrid
open MvPolynomial Q484.Tensor Q484.Crystal Q484.Readout
open scoped Classical
noncomputable section

theorem MarkSeries.integralTerms.increaseJet {I J F T : Type} [Field F] [NumberField F]
    {S : MarkSeries I J F T} {x : I → F} {base N factor cut degree jet jet' : ℕ}
    (h : S.integralTerms x base N factor cut degree jet) (le : jet ≤ jet') :
    S.integralTerms x base N factor cut degree jet' := by
  intro n hn b hb
  obtain ⟨orders,k,u,v,pos,hs,hk,hu,hv,hc⟩ := h n hn b hb
  exact ⟨orders,k,u,v,pos,hs,hk.trans le,by omega,by omega,hc⟩

theorem station_receive_order {height b decay : ℝ} (t : ℕ) (hd : 0 < decay) :
    height + ((t : ℝ)+1)*b ≤ ((seriesCutOrder decay (markedPrecision height b t) : ℝ)+1)*decay := by
  have hs := Nat.le_ceil ((41 / decay) * markedPrecision height b t)
  have hc := mul_le_mul_of_nonneg_right hs hd.le
  rw [mul_right_comm,div_mul_cancel₀ _ hd.ne'] at hc
  have h₁ : b ≤ markedPrecision height b t := le_max_left _ _
  have h₂ : (height+b*t)/40 ≤ markedPrecision height b t := le_max_right _ _
  unfold seriesCutOrder
  linarith

variable {I J F X Y L W V : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    {base N factor cut d e p q : ℕ} {A B : ℝ}

set_option maxHeartbeats 2000000 in
theorem MatrixExpansion.station_receive (r : ℕ)
    (places : Finset V) (c : I → F) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, CharZero (K v)] [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)]
    (φ : ∀ v, MvPolynomial (MarkParam I J) F →+* K v)
    (R : ↥places → MarkParam I J → ℝ)
    (σ : ∀ v, F →+* K v) (z : F)
    (ops : L → Matrix X X F) (out : ∀ v, Word I J r → Matrix Y X (K v))
    (input : Matrix X Y F) (left : Matrix Y X F)
    (hleft : ∀ v, (z • left).map (σ v) = ∑ t, pureCoordinates (2*r) (direction I J (K v)) t • out v t)
    (words : W → List L) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (model : ∀ v, L → Matrix X X (K v))
    (height b : ℝ) (t : ℕ) (hb : 0 ≤ b)
    (herr : ∀ v l i j, ‖σ v (ops l i j) - model v l i j‖ ≤ (2 : ℝ)^(-41 * markedPrecision height b t))
    (hβ : B*(A^length*B) ≤ (2 : ℝ)^b)
    (hp : ∀ v l, MatrixExpansion c (φ v) (R v) base N factor cut d p A (model v l))
    (ho : ∀ v t, MatrixExpansion c (φ v) (R v) base N factor cut e q B (out v t))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v)))
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    let jet := max (e+(length*d+e)) (q+(length*p+q))
    ∃ U : Type, ∃ P : V → (W × Y) → Y → Word I J r → MarkSeries I J F U,
      (∀ (v : ↥places) i j, ‖σ v ((z • sliceMatrix ops words left input) i j) -
        ∑ w, (∑' h, φ v ((P v.val i j w).layer c h)) * pureCoordinates (2*r) (direction I J (K v)) w‖ ≤ (2 : ℝ)^(-(height + (t : ℝ)*b))) ∧
      (∀ (v : ↥places) i j w h, ∀ u ∈ (P v.val i j w).terms h,
        ‖φ v ((P v.val i j w).jet h u)‖ * ∏ l, R v ((P v.val i j w).index h u l) ≤ (2 : ℝ)^b) ∧
      (∀ v ∈ places, ∀ i j w h, h ≤ cut → ∀ b ∈ (P v i j w).terms h,
        ((P v i j w).jet h b).totalDegree ≤ jet) ∧
      (∀ v ∈ places, ∀ i j w, (P v i j w).integralTerms c base N factor cut (e+(length*d+e)) jet) := by
  intro jet
  obtain ⟨U,P,residual,coeff,degree,integral⟩ := MatrixExpansion.station_precision r places c K φ R σ z
    ops out input left hleft words length hl model height b t hb herr hβ hp ho hi hR hA hB
  refine ⟨U,P,?_,coeff,fun v hv i j w h hh a ha =>
    (degree v hv i j w h hh a ha).trans (le_max_left _ _),
    fun v hv i j w => (integral v hv i j w).increaseJet (le_max_right _ _)⟩
  intro v i j
  apply (residual v i j).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (height+b*t)/40 ≤ markedPrecision height b t := le_max_right _ _
  linarith

#print axioms MatrixExpansion.station_receive
#print axioms station_receive_order
end
end Q484.HeightGrid
