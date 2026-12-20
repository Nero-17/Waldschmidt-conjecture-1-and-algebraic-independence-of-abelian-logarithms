import Q484.OneEquation.GraphSamples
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

open Finset
theorem indexedSamples {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ}
    [∀ l : ↥P, Fact l.val.Prime] {p k n q m : ℕ}
    (cond : ConditionedAt e h F P p k n q) (hm : m = sampledIndex F P q) :
    let N := m^k
    let W := fun l : ↥P => reducedEquationLattice l.val F
    ∀ (hq : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
      (B : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
      (compl : ∀ l, IsCompl (W l) (B l))
      (z : ∀ l, B l →ₗ[ZMod l.val] W l),
      let S := samplingSubgroup e P hq hd (fun l => pulledGraph (compl l) (z l))
      S.index = m ∧ ¬ p ∣ m ∧
        ∀ [NeZero N] [Fintype S], sampledBounds h m k N S := by
  subst m
  exact Q484.OneEquation.graph_samples cond

set_option maxHeartbeats 3000000
theorem stoppedCount {seq : QuantitativeInput r t E x₀} {A C : ℝ}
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
      (∀ S : AddSubgroup (TensorWord ι k → ZMod N), S.index = M i →
        sampledBounds (sample k τ U v) (M i) k N S →
        ∀ T : Finset (F ≃ₐ[K] F), (∀ γ ∈ T, γ ≠ 1 ∧ FrequencyBudget
          (S.map (act γ).toAddEquiv.toAddMonoidHom)
          ((integralSolutions rows).toAddSubgroup.map (reduceIntegral N)) (⌈y⌉₊ ^ groupCount β y)) →
          (T.card : ℝ) < ((⌈stageD β lam y⌉₊ : ℝ) ^ (-a)) * (Module.finrank ℚ F : ℝ)) →
      ∀ x : ι → ℂ, ∀ t ∈ equationSpace ℂ rows, tensorShear k x t ∈ equationSpace ℂ rows := by
  have hk := Nat.mul_pos (Fintype.card_pos (α := ι)) hr
  obtain ⟨hy,_⟩ := seq.moving_stage (by exact_mod_cast hk) hA
    (show (0:ℝ) ≤ 4 by norm_num) stage (stop.range.mono fun _ h => h.1)
  have samples := stop
  unfold Stopped at samples
  filter_upwards [samples,stoppedShear hA hr stop hb hb' hl hg (Module.finrank ℚ K),
    stoppedDivisors stop,hy.eventually real_prime_window,hy.eventually (eventually_gt_atTop 0),
    hy.eventually (stage_fraction hb hl (show (0:ℝ) < 1 by norm_num) hg 1)] with i sm hs hd hp hy0 hc
  intro k y rows P N nz F _ _ _ _ _ _ _ act orbit model
  choose B hB using fun l : ↥P => Submodule.exists_isCompl (reducedEquationLattice l.val rows)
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
  intro z
  obtain ⟨hi,_,hbound⟩ := indexedSamples sm.2.2.2.2.2.2.1 sm.2.1 hd.2.1 hd.2.2 B hB z
  have deg : (Module.finrank ℚ F : ℝ) =
      (Module.finrank ℚ K : ℝ) * (Fintype.card (F ≃ₐ[K] F) : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank ℚ K F, Nat.cast_mul]
  have bound := actual_event_upper (fun _ : Fin k => (Sum.inl () : Letter ι)) P hd.2.1 hd.2.2
    rows B hB act (groupCount β y) z ⌈y⌉₊ hc.1 (Nat.ceil_pos.mpr hy0)
    (fun p h => Nat.ceil_le.mpr (hp.2.2 p h).1.le)
    ((⌈stageD β lam y⌉₊ : ℝ) ^ (-a)) _ _ deg (model _ hi hbound)
  refine bound.le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hD : 0 < stageD β lam y := Real.rpow_pos_of_pos hy0 _
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hD.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hD a)
    (Real.rpow_le_rpow hD.le (Nat.le_ceil _) ((mul_pos hl hb).trans hg).le)

#print axioms stoppedCount
end Q484.QuantTheta
