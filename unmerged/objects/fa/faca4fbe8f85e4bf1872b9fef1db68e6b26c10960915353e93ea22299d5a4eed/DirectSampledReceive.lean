import Q484.HeightFull.ChosenMatrix
import Q484.SignedFull.DirectSampledOpsPair
import Q484.SignedFull.DirectReceiveEndpoint

namespace Q484.HeightGrid.Direct
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor Q484.MovingCompare Q484.Smooth Q484.Spectral MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem sampled_receive {I J F X Y S W V : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    {base N factor cut d e p q : ℕ} {A B : ℝ} (r : ℕ)
    (places : Finset V) (c : I → F) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, CharZero (K v)] [∀ v, CompleteSpace (K v)] [∀ v, IsUltrametricDist (K v)]
    (x : ∀ v, MarkParam I J → K v) (R : ↥places → MarkParam I J → ℝ)
    (σ : ∀ v, F →+* K v) (z : F) (exit : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (letters : ↥places → S → Matrix X X (MvPolynomial (MarkParam I J) F)) (raw : S → Matrix X X F)
    {m s : ℕ} (digits : Fin (m*s) × Bool → ℤ → List S)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (corr : Fin (m*s) × Bool → Matrix X X F) (T : Finset ℕ)
    {a : ℕ} {H D δ : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ δ)
    (hw : ∀ v t j, j ∈ T → ‖σ v (w t j)‖ ≤ H)
    (hc : ∀ v t i j, ‖σ v (corr t i j)‖ ≤ H * D^(a+1))
    (hD : 1 ≤ D) (hdig : ∀ t z, (digits t z).length ≤ a)
    (hop : ∀ v l i j, localPair D δ (σ v (raw l i j)) (eval (x v) (MvPolynomial.map (σ v) (letters v l i j))))
    (words : W → List (Fin (m*s) × Bool)) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (height b : ℝ) (t : ℕ) (hb : 0 ≤ b)
    (herr : H*(δ*D^a) ≤ (2 : ℝ)^(-41 * markedPrecision height b t))
    (hβ : B*(A^length*B) ≤ (2 : ℝ)^b)
    (hR : ∀ v i, 0 ≤ R v i) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    let φ := fun v => (eval (x v)).comp (MvPolynomial.map (σ v))
    let ops := fun t => (∑ j ∈ T, w t j • ((digits t (u t j)).map raw).prod) + corr t
    let poly := fun v t => (∑ j ∈ T, (C (w t j) : MvPolynomial (MarkParam I J) F) •
      ((digits t (u t j)).map (letters v)).prod) + (corr t).map C
    let model := fun v t => (poly v t).map (φ v)
    ∀ (hp : ∀ v l, MatrixExpansion c (φ v) (R v) base N factor cut d p A (model v l))
    (ho : ∀ v w, MatrixExpansion c (φ v) (R v) base N factor cut e q B ((z • exit w).map (σ v)))
    (hi : ∀ v, MatrixExpansion c (φ v) (R v) base N factor cut e q B (input.map (σ v))),
    let jet := max (e+(length*d+e)) (q+(length*p+q))
    ∃ U : Type, ∃ P : V → (W × Y) → Y → Word I J r → MarkSeries I J F U,
      (∀ (v : ↥places) i j, ‖σ v ((z • sliceMatrix ops words (directionEndpoint r exit) input) i j) -
        ∑ w, (∑' h, φ v ((P v.val i j w).layer c h)) * pureCoordinates (2*r) (direction I J (K v)) w‖ ≤ (2 : ℝ)^(-(height + (t : ℝ)*b))) ∧
      (∀ (v : ↥places) i j w h, ∀ u ∈ (P v.val i j w).terms h,
        ‖φ v ((P v.val i j w).jet h u)‖ * ∏ l, R v ((P v.val i j w).index h u l) ≤ (2 : ℝ)^b) ∧
      (∀ v ∈ places, ∀ i j w h, h ≤ cut → ∀ b ∈ (P v i j w).terms h,
        ((P v i j w).jet h b).totalDegree ≤ jet) ∧
      (∀ v ∈ places, ∀ i j w, (P v i j w).integralTerms c base N factor cut (e+(length*d+e)) jet) := by
  intro φ ops poly model hp ho hi
  refine MatrixExpansion.station_receive r places c K φ R σ z ops
    (fun v w => (z • exit w).map (σ v)) input (directionEndpoint r exit)
    (fun v => receive_endpoint r (σ v) z exit) words length hl model height b t hb ?_ hβ hp ho hi hR hA hB
  intro v l i j
  have pair := Q484.Signed.Direct.sampled_ops_pair (σ v) (x v) (letters v) raw digits u w corr T
    hH hd (hw v) (hc v) hD hdig (hop v) l i j
  dsimp only at pair
  rw [weighted_entries] at pair
  exact pair.2.2.trans herr

#print axioms sampled_receive
end Q484.HeightGrid.Direct
