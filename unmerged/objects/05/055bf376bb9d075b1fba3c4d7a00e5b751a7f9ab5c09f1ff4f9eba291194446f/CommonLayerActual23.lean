import Q484.Unnumbered20.CommonLayer

namespace Q484.QuantTheta
open Q484.MovingCompare Q484.Stopping
open scoped Classical
def CommonLayerCube23 (θ : ℝ) {k d N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (D η ε : ℝ) (y : (Fin k → Fin d) → ℂ) : Prop :=
    ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ), Metric.infDist (WithLp.toLp 2 y) (complexSpace W : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ ε ∧
    let idx := ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
    let t := (1+θ)*exponent d k*k
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      ∃ q : ℕ, 0 < q ∧ (∀ i, ‖(v i).val‖ * D^(t+η/(2*w)) ≤ q) ∧
      (∀ m : ℕ, Fintype.card (Fin w → Fin (m*q)) = m^w * q^w) ∧
      ∀ (n : ℕ) (f : Fin w → ℝ) (M ε : ℝ), 0 < M → ε ≤ η/(4*w) →
      (∀ i, |f i| ≤ M * ‖(v i).val‖ * D^(t+ε)) →
      let Q := (q : ℝ)^w
      ((n : ℝ) * (η/2 * Real.log D - w) ≤ Real.log ((⌈idx/Q⌉₊ : ℝ)^n) ∧
        0 < Q ∧ Real.log (Q/idx) ≤ -(η/2 * Real.log D - w)) ∧
      (∑ i, |f i| / (M*q)) + Q/idx ≤
        (w : ℝ) * D^(-(η/(4*w))) + (2 : ℝ)^w * D^(-η/2)
end Q484.QuantTheta
namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 4000000 in
theorem QuantitativeInput.SmallValue.commonLayerActual23 {x : QuantitativeInput r u E z}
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
        (D^L ≤ idx W → near (sample k τ U v ∘ e)) ∧
        ((∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
          Real.exp ((Real.log 2/40)*y j) ≤ idx V →
          ∀ w : ι → ℂ, ‖w‖ ≤ (m n:ℝ)^B → near (x.corrected n τ U w ∘ e)) := by
  intro k a
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos hr
  have ha : 0 < a := by unfold a exponent; positivity
  obtain ⟨β,L,hβ,hβ',hL,hLβ,hgap,_,hrow,_⟩ := x.layer_parameters hr ha hA j hj
  obtain ⟨η,hη,close⟩ := hs.commonLayerCloseFixed hr hd e hA hsize hb hC hτ hu stop j hj hβ hβ' hL hgap hrow
  refine ⟨β,L,η,hβ,hβ',hL,hLβ,hη,?_⟩
  intro B t
  filter_upwards [close B t,
    (x.powerStage_tendsto (zero_lt_one.trans_le hA) hj).eventually
      (eventually_gt_atTop 0)] with n hn hy
  intro hjn y D F P W V N S idx group near
  have hD : 1 ≤ (⌈D⌉₊ : ℝ) := by
    have hpos : 0 < D := Real.rpow_pos_of_pos hy _
    have hnat : 1 ≤ ⌈D⌉₊ := Nat.ceil_pos.mpr hpos
    exact_mod_cast hnat
  have both := hn hjn S
  constructor
  · intro hi
    exact CommonLayerClose.cube hd hk hD hη x.ht' (both.1 hi)
  · intro stable hi w hw
    exact CommonLayerClose.cube hd hk hD hη x.ht' (both.2 stable hi w hw)

#print axioms QuantitativeInput.SmallValue.commonLayerActual23
end Q484.Quant
