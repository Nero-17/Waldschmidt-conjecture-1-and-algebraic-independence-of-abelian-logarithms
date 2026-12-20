import Q484.QuantFull.StoppedCount
import Q484.QuantFull.OrbitClose
import Q484.QuantFull.OrbitShiftCount
namespace Q484.QuantTheta
open Q484.CompareFull Q484.OnePlaceFull
open Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000

open Q484.Main

open Q484.Mixed Finset
variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t d : ℕ} {E : ℝ} {x₀ : ι → L₀}


theorem stoppedShift {seq : QuantitativeInput r t E x₀} {A C : ℝ}
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ} {stage q M : ℕ → ℕ}
    (hs : seq.SmallValue) (hr : 0 < r) (hd : 0 < d) (e : Fin d ≃ Letter ι)
    {b : ℕ} (hA : 1 ≤ A) (hsize : 4*(t:ℝ) ≤ A*(Real.log 2/40))
    (hb : 1 ≤ b) (hC : ScaleBound b t C) (hτ : τ ≠ 0) (hu : U.det ≠ 0)
    (stop : Stopped seq A C τ U v p stage q M) (j : ℕ) (hj : j < t)
    {β L : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hL : 0 < L)
    (hg : L*β < exponent d (Fintype.card ι * r))
    (gap : ∀ w : ℕ, w ≤ t-j → exponent d (Fintype.card ι * r)*((1+seq.θ)*((Fintype.card ι * r : ℕ):ℝ))*w < L)
    (row : Tendsto (fun n => (seq.rowBits A 4 n j : ℝ) / Real.log (stageD β L (seq.powerStage A n j))) atTop (nhds 0))
    (K : Type) [Field K] [NumberField K] :
    let k := Fintype.card ι * r
    let D := fun n => ⌈stageD β L (seq.powerStage A n (stage n))⌉₊
    ∀ (hk : 2 ≤ k) (e₁ : ℕ) (z : ℝ)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E₀ c K₀ C₀ : ℝ)
    (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E₀)
    (hc : ((2*(k+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z) (hC₀ : 0 ≤ C₀)
    (u T A₀ C₁ : ℝ) (hT : 49 ≤ T) (hu₀ : 1 ≤ u) (huz : u+2 ≤ z),
    ∀ᶠ i in atTop, stage i = j →
      let y := seq.powerStage A i (stage i)
      let rows := powerForms k τ U v C (seq.powerStage A i (t-1)) (seq.powerStage A i) (stage i)
      let P := primeWindowSet ⌊y⌋₊
      let N := M i ^ k
      ∀ [NeZero N] (F : Type) [Field F] [NumberField F]
        [Algebra K F] [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
        [Fintype (F ≃ₐ[K] F)] (act : (F ≃ₐ[K] F) →* CoordinateAut (TensorWord ι k) N)
        (g : (F ≃ₐ[K] F) → (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
        (mat : (F ≃ₐ[K] F) → CoordinateAut (Letter ι) N),
      (∀ γ, g γ = reindexUnit e (mat γ)) →
      (∀ γ, act γ = orderedTensor (ZMod N) (Letter ι) k (mat γ)) →
      (∀ l : ↥P, ∀ hd : l.val ∣ N, ∀ w : ι → ℤ, ∃ g : F ≃ₐ[K] F,
        ∀ z : TensorWord ι k → ZMod l.val, reduceRepresentation hd act g z =
          ((intTensorShear k w).map (Int.castRingHom (ZMod l.val))).mulVec z) →
      (∀ S : AddSubgroup (TensorWord ι k → ZMod N), S.index = M i →
        sampledBounds (sample k τ U v) (M i) k N S →
        ShiftAt seq.θ K F k d (M i) (D i) e₁ power E₀ K₀ C₀ u T A₀ C₁
          (S.map (permute (wordEquiv k e) N).toAddMonoidHom) g (periodVector τ U v ∘ e)) →
      ∀ x : ι → ℂ, ∀ l ∈ equationSpace ℂ rows, tensorShear k x l ∈ equationSpace ℂ rows := by
  intro k D hk e₁ z targets data ext flux seed power E₀ c K₀ C₀ hz hE hc hzc hC₀ u T A₀ C₁ hT hu₀ huz
  obtain ⟨η,hη,close⟩ := hs.orbitClose hr hd e hA hsize hb hC hτ hu stop j hj hβ hβ' hL hg gap row
  obtain ⟨scale,_⟩ := hs.receiver hr hA hb hC hβ hβ' hL stop.range
  have count := orbitShiftCount seq.ht seq.ht' scale hk e τ U v e₁ z targets data ext flux seed
    power E₀ c K₀ C₀ η hη hz hE hc hzc hC₀ u T A₀ C₁ hT hu₀ huz
  filter_upwards [close,count,stoppedCount hA hr stop hβ hβ' hL hg K] with i near est stable
  intro hjn y rows P N nz F _ _ _ _ _ _ _ act g mat hg' ha orbit shift
  refine stable F act orbit ?_
  intro S hi hs' set hset
  refine lt_of_le_of_lt ?_ (est S g hi hs' (shift S hi hs'))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro γ hγ
  obtain ⟨hne,hfreq⟩ := hset γ hγ
  refine mem_filter.mpr ⟨mem_univ _,hne,?_⟩
  rw [ha] at hfreq
  unfold rows y at hfreq
  rw [hjn] at hfreq ⊢
  exact near hjn S g γ (mat γ) (hg' γ) hfreq

#print axioms stoppedShift
end Q484.QuantTheta
