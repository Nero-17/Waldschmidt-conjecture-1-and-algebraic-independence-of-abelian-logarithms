import Q484.Unnumbered20.CommonLayerActual23
import Q484.QuantFull.Stopped
namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}
set_option maxHeartbeats 4000000 in
theorem stopped_common_layer_alternative (z : ι → K) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ a : ℤ, ‖(a : K)‖ = (padicNorm p (a : ℚ) : ℝ))
    {d : ℕ} (hr : 2 ≤ r) (hd : 0 < d)
    (he : criticalExponent (Fintype.card ι) (d*r) < E) :
    (ExactHeightMeasure z (d*r) E ∧ IntegralMeasure z (d*r) E ∧ FieldMeasure z r d E) ∨
    ∃ x : QuantitativeInput (d*r) (stoppingDimension (Fintype.card ι) (d*r)) E z,
      x.SmallValue ∧ ∀ (A : ℝ), 1 ≤ A → ∀ (τ : ℂ), τ ≠ 0 →
      ∀ (U : Matrix ι ι ℂ) (v : ι → ℂ) (b : ℕ), 1 ≤ b →
      Fintype.card (Fin (Fintype.card ι * (d*r)) → Letter ι) ≤ b →
      ∃ C : ℝ, 0 < C ∧ ScaleBound b (stoppingDimension (Fintype.card ι) (d*r)) C ∧
      ∃ stage q m : ℕ → ℕ, Stopped x A C τ U v p stage q m ∧
      ∀ (j : ℕ), j < stoppingDimension (Fintype.card ι) (d*r) →
      4*(stoppingDimension (Fintype.card ι) (d*r):ℝ) ≤ A*(Real.log 2/40) →
      U.det ≠ 0 → ∀ (D₀ : ℕ), 0 < D₀ →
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
  rcases stopped_alternative z hz p hp hnorm hr hd he with h | ⟨x,hx,h⟩
  · exact Or.inl h
  right
  refine ⟨x,hx,?_⟩
  intro A hA τ hτ U v b hb hf
  obtain ⟨C,hC,hscale,stage,q,m,stop⟩ := h A hA τ hτ U v b hb hf
  refine ⟨C,hC,hscale,stage,q,m,stop,?_⟩
  intro j hj hsize hdet D₀ hD e
  exact hx.commonLayerActual23 (Nat.mul_pos hd (by omega)) hD e hA hsize hb hscale hτ hdet stop j hj
#print axioms stopped_common_layer_alternative
end Q484.Quant
