import Q484.Unnumbered20.CommonLayerActual23
import StoppedCommonLayer
namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}
set_option maxHeartbeats 4000000 in
theorem chosen_stopped_common_layer (z : ι → K) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ a : ℤ, ‖(a : K)‖ = (padicNorm p (a : ℚ) : ℝ))
    {d : ℕ} (hr : 2 ≤ r) (hd : 0 < d)
    (he : criticalExponent (Fintype.card ι) (d*r) < E) :
    (ExactHeightMeasure z (d*r) E ∧ IntegralMeasure z (d*r) E ∧ FieldMeasure z r d E) ∨
    ∃ x : QuantitativeInput (d*r) (stoppingDimension (Fintype.card ι) (d*r)) E z,
      x.SmallValue ∧ ∃ A : ℝ, 1 ≤ A ∧
      4*(stoppingDimension (Fintype.card ι) (d*r):ℝ) ≤ A*(Real.log 2/40) ∧
      ∀ (τ : ℂ), τ ≠ 0 → ∀ (U : Matrix ι ι ℂ) (v : ι → ℂ), U.det ≠ 0 →
      let b := Fintype.card (Fin (Fintype.card ι * (d*r)) → Letter ι) + 1
      ∃ C : ℝ, 0 < C ∧ ScaleBound b (stoppingDimension (Fintype.card ι) (d*r)) C ∧
      ∃ stage q m : ℕ → ℕ, Stopped x A C τ U v p stage q m ∧
      ∀ (j : ℕ), j < stoppingDimension (Fintype.card ι) (d*r) →
      ∀ (D₀ : ℕ), 0 < D₀ →
      ∀ (e : (Fin (Fintype.card ι * (d*r)) → Fin D₀) ≃ (Fin (Fintype.card ι * (d*r)) → Letter ι)),
    let k := Fintype.card ι * (d*r)
    let a := exponent D₀ k
    ∃ β L η : ℝ, 0 < β ∧ β < 1 ∧ 0 < L ∧ L*β < a ∧ 0 < η ∧
    ∀ (B : ℕ) (t : ℝ), ∀ᶠ n in atTop, stage n = j →
      let y := x.powerStage A n
      let D := stageD β L (y j)
      let F := powerForms k τ U v C (y (stoppingDimension (Fintype.card ι) (d*r)-1)) y j
      let P := (m n:ℝ)*(⌈D⌉₊:ℝ)^((1+x.θ)*a)
      let W := equationSpace ℚ F
      let V := W ⊓ LinearMap.ker (integralForm ℚ (x.c n))
      ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N)),
        let idx := fun T => ((S ⊔ (rationalLattice T).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
        let group := S.map (permute e N).toAddMonoidHom
        let near := CommonLayerCube23 x.θ group (⌈D⌉₊:ℝ) η ((2:ℝ)^(-(P*smoothR (m n)^t)))
        (D^L ≤ idx W → near (sample k τ U v ∘ e)) ∧
        ((∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
          Real.exp ((Real.log 2/40)*y j) ≤ idx V →
          ∀ w : ι → ℂ, ‖w‖ ≤ (m n:ℝ)^B → near (x.corrected n τ U w ∘ e)) := by
  rcases stopped_common_layer_alternative z hz p hp hnorm hr hd he with h | ⟨x,hx,h⟩
  · exact Or.inl h
  have hp₂ : 0 < Real.log 2 / 40 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let A := max 1 (4*(stoppingDimension (Fintype.card ι) (d*r):ℝ)/(Real.log 2/40))
  have hA : 1 ≤ A := le_max_left _ _
  have hs : 4*(stoppingDimension (Fintype.card ι) (d*r):ℝ) ≤ A*(Real.log 2/40) :=
    (div_le_iff₀ hp₂).mp (le_max_right _ _)
  refine Or.inr ⟨x,hx,A,hA,hs,?_⟩
  intro τ hτ U v hdet b
  obtain ⟨C,hC,hscale,stage,q,m,stop,hj⟩ :=
    h A hA τ hτ U v b (Nat.succ_pos _) (Nat.le_succ _)
  refine ⟨C,hC,hscale,stage,q,m,stop,?_⟩
  intro j hju
  exact hj j hju hs hdet
#print axioms chosen_stopped_common_layer
end Q484.Quant
