import Q484.QuantFull.OrbitModels
import Q484.QuantFull.StoppedShear
import Q484.Quant.MixedFixedNode
import Q484.QuantFull.Stopped
namespace Q484.QuantTheta
open Q484.Main Q484.Stopping Q484.Mixed Q484.Readout Q484.Quant
open Q484.Upper Q484.Scales Filter
open scoped Classical

variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t d : ℕ} {E : ℝ} {x₀ : ι → L₀}

set_option maxHeartbeats 3000000
theorem stoppedOrbit {seq : QuantitativeInput r t E x₀} {A C : ℝ}
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ} {stage q M : ℕ → ℕ}
    (hA : 1 ≤ A) (hr : 0 < r) (stop : Stopped seq A C τ U v p stage q M)
    {β lam a : ℝ} (hb : 0 < β) (hb' : β < 1) (hl : 0 < lam) (hg : lam * β < a)
    (K : Type) [Field K] [NumberField K] :
    ∀ᶠ i in atTop,
      let k := Fintype.card ι * r
      let y := seq.powerStage A i (stage i)
      let rows := powerForms k τ U v C (seq.powerStage A i (t-1)) (seq.powerStage A i) (stage i)
      let P := primeWindowSet ⌊y⌋₊
      let N := M i ^ k
      ∀ [NeZero N] (F : Type) [Field F] [NumberField F]
        [Algebra K F] [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
        [Fintype (F ≃ₐ[K] F)] (act : (F ≃ₐ[K] F) →* CoordinateAut (TensorWord ι k) N),
      (∀ l : ↥P, ∀ hd : l.val ∣ N, ∀ w : ι → ℤ, ∃ g : F ≃ₐ[K] F,
        ∀ z : TensorWord ι k → ZMod l.val, reduceRepresentation hd act g z =
          ((intTensorShear k w).map (Int.castRingHom (ZMod l.val))).mulVec z) →
      OrbitModels K F rows y β lam a (q i) act →
      ∀ x : ι → ℂ, ∀ t ∈ equationSpace ℂ rows, tensorShear k x t ∈ equationSpace ℂ rows := by
  have hk := Nat.mul_pos (Fintype.card_pos (α := ι)) hr
  obtain ⟨hy,_⟩ := seq.moving_stage (by exact_mod_cast hk) hA
    (show (0:ℝ) ≤ 4 by norm_num) stage (stop.range.mono fun _ h => h.1)
  filter_upwards [stoppedShear hA hr stop hb hb' hl hg (Module.finrank ℚ K),
    stoppedDivisors stop,hy.eventually real_prime_window,hy.eventually (eventually_gt_atTop 0),
    hy.eventually (stage_fraction hb hl (show (0:ℝ) < 1 by norm_num) hg 1)] with i hs hd hp hy0 hc
  intro k y rows P N nz F _ _ _ _ _ _ _ act orbit model
  obtain ⟨B,hB,models⟩ := model hd.2.1 hd.2.2
  letI : ∀ l : ↥P, Fintype (B l →ₗ[ZMod l.val] reducedEquationLattice l.val rows) :=
    fun l => by
      letI : NeZero l.val := ⟨(primeWindow_mem l.property).2.2.ne_zero⟩
      letI : Fintype (B l) := Fintype.ofFinite _
      letI : Fintype (reducedEquationLattice l.val rows) := Fintype.ofFinite _
      exact Fintype.ofInjective (fun f : B l →ₗ[ZMod l.val] reducedEquationLattice l.val rows =>
        (f : B l → reducedEquationLattice l.val rows)) (fun _ _ h => LinearMap.ext (congrFun h))
  refine hs B hB (fun l => reduceRepresentation (hd.2.2 l) act) ?_ ?_
  · intro w l
    obtain ⟨g,hg'⟩ := orbit l (hd.2.2 l) w
    exact ⟨g,1,fun z => by rw [one_smul, hg']⟩
  exact node_orbit_event_upper (F:=K) (K:=F) (β:=β) (L:=lam) (a:=a)
    (fun _ : Fin k => (Sum.inl () : Letter ι)) P hd.2.1 hd.2.2 rows B hB act
    ((mul_pos hl hb).trans hg) hy0 hc.1 (fun p h => (hp.2.2 p h).1.le) models

#print axioms stoppedOrbit
end Q484.QuantTheta

