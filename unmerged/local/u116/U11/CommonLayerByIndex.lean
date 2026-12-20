import Q484.Unnumbered20.CommonLayerActual23
namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 4000000 in
theorem QuantitativeInput.SmallValue.commonLayerByIndex {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : (Fin (Fintype.card ι * r) → Fin d) ≃ (Fin (Fintype.card ι * r) → Letter ι))
    {A C : ℝ} {b : ℕ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    (hb : 1 ≤ b) (hC : ScaleBound b u C)
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0)
    {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) (j : ℕ) (hj : j < u) :
    let k := Fintype.card ι * r
    let a := exponent d k
    ∃ β L η : ℝ, 0 < β ∧ β < 1 ∧ 0 < L ∧ L*β < a ∧ 0 < η ∧
    ∀ (B : ℕ) (t : ℝ), ∀ᶠ n in atTop, stage n = j →
      let y := x.powerStage A n
      let D := stageD β L (y j)
      let F := powerForms k τ U v C (y (u-1)) y j
      let P := (m n:ℝ)*(⌈D⌉₊:ℝ)^((1+x.θ)*a)
      let W := equationSpace ℚ F
      let V := W ⊓ LinearMap.ker (integralForm ℚ (x.c n))
      ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N)),
        let idx := fun T => ((S ⊔ (rationalLattice T).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
        let group := S.map (permute e N).toAddMonoidHom
        let near := CommonLayerCube23 x.θ group (⌈D⌉₊:ℝ) η ((2:ℝ)^(-(P*smoothR (m n)^t)))
        (D^L ≤ idx W ∨
          ((∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) ∧
           Real.exp ((Real.log 2/40)*y j) ≤ idx V)) →
        near (sample k τ U v ∘ e) ∨
          ∀ w : ι → ℂ, ‖w‖ ≤ (m n:ℝ)^B → near (x.corrected n τ U w ∘ e) := by
  intro k a
  obtain ⟨β,L,η,hβ,hβ',hL,hLβ,hη,h⟩ :=
    hs.commonLayerActual23 hr hd e hA hsize hb hC hτ hu stop j hj
  refine ⟨β,L,η,hβ,hβ',hL,hLβ,hη,?_⟩
  intro B t
  filter_upwards [h B t] with n hn
  intro hjn y D F P W V N S idx group near cases
  rcases cases with hi | ⟨stable,hi⟩
  · exact Or.inl ((hn hjn S).1 hi)
  · exact Or.inr ((hn hjn S).2 stable hi)
#print axioms QuantitativeInput.SmallValue.commonLayerByIndex
end Q484.Quant
