import Q484.Unnumbered20.CommonLayerActual23

/- U12，L1535–1544。回接声明为 QuantitativeInput.SmallValue.commonLayerActualStageByIndex。
   在 U12 确定实际停止序列后、对 sample 与 corrected 分别检验指数之前调用。
   上游需用实际小值证据 hs 与同一 stage、q、m 的 stop 消去这两项条件输入，
   并传入原维数、重标 e、尺度与非退化证据。下游仍须对原 S 给出 W 的指数界，
   校正支还须给出 F 的剪切稳定性、V 的指数界和 w 的范数界。 -/
namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.QuantTheta Q484.Scales Q484.MovingCompare Filter
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 4000000 in
theorem QuantitativeInput.SmallValue.commonLayerActualStageByIndex {x : QuantitativeInput r u E z}
    (hs : x.SmallValue) (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : (Fin (Fintype.card ι * r) → Fin d) ≃ (Fin (Fintype.card ι * r) → Letter ι))
    {A C : ℝ} {b : ℕ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40))
    (hb : 1 ≤ b) (hC : ScaleBound b u C)
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0)
    {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (stop : Stopped x A C τ U v p stage q m) :
    let k := Fintype.card ι * r
    let a := exponent d k
    ∃ β L η : Fin u → ℝ,
      (∀ j, 0 < β j ∧ β j < 1 ∧ 0 < L j ∧ L j * β j < a ∧ 0 < η j) ∧
      ∀ (B : ℕ) (t : ℝ), ∀ᶠ n in atTop, ∃ hj : stage n < u,
        let i : Fin u := ⟨stage n,hj⟩
        let j := stage n
        let y := x.powerStage A n
        let D := stageD (β i) (L i) (y j)
        let F := powerForms k τ U v C (y (u-1)) y j
        let P := (m n:ℝ)*(⌈D⌉₊:ℝ)^((1+x.θ)*a)
        let W := equationSpace ℚ F
        let V := W ⊓ LinearMap.ker (integralForm ℚ (x.c n))
        ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N)),
          let idx := fun T => ((S ⊔ (rationalLattice T).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
          let group := S.map (permute e N).toAddMonoidHom
          let near := CommonLayerCube23 x.θ group (⌈D⌉₊:ℝ) (η i) ((2:ℝ)^(-(P*smoothR (m n)^t)))
          (D^(L i) ≤ idx W → near (sample k τ U v ∘ e)) ∧
          ((∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ F, tensorShear k w l ∈ equationSpace ℂ F) →
            Real.exp ((Real.log 2/40)*y j) ≤ idx V →
            ∀ w : ι → ℂ, ‖w‖ ≤ (m n:ℝ)^B → near (x.corrected n τ U w ∘ e)) := by
  intro k a
  choose β L η hβ hβ' hL hgap hη tail using fun j : Fin u =>
    hs.commonLayerActual23 hr hd e hA hsize hb hC hτ hu stop j.val j.isLt
  refine ⟨β,L,η,fun j => ⟨hβ j,hβ' j,hL j,hgap j,hη j⟩,?_⟩
  intro B t
  have hall := eventually_all.mpr (fun j : Fin u => tail j B t)
  filter_upwards [stop.range,hall] with n hn h
  exact ⟨hn.1,h ⟨stage n,hn.1⟩ rfl⟩

#print axioms QuantitativeInput.SmallValue.commonLayerActualStageByIndex
end Q484.Quant
