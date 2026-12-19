import Q484.MixedFull.RawArbitraryGrid
import Q484.CompareFull.TensorInputs
import Q484.MixedFull.RealReceiveDegree
import Q484.MixedFull.RealReceiveSample
namespace Q484.Mixed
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
open Q484.PositiveSection

theorem fixedGridBridge {L : Type} [Field L] [NumberField L] (imag : L)
    {M : ℕ → ℕ} {D : ℕ → ℝ} (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    {k d : ℕ} (p e₁ : ℕ) {z b₀ : ℝ} (hb₀ : 43 ≤ b₀) (hz : b₀+5 ≤ z)
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (origin : (Fin k → Fin d) → L) (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    {E : Type} [Field E] (ι : L →+* E) (Γ : Vars → E)
    (hΓ : ∀ j, MvPolynomial.eval₂Hom ι Γ (tensor j) = ι (origin j))
    (gridPower a : ℕ) (u T A C : ℝ) :
    ∃ (c₀ : ℕ) (A' : ℝ), 0 < c₀ ∧ ∀ᶠ i₀ in atTop,
    ∀ (power : ℕ) (E₀ K₀ C₀ ηWeight accuracy cGrid : ℝ)
    (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)) → ((Fin k → Fin d) → ℂ) → Prop),
    ArbitraryGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy
      (Fintype.card Vars) b₀ cGrid a c₀ u T A' C i₀ test →
    RawArbitraryGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy
      Vars origin tensor ι Γ gridPower b₀ cGrid a u T A C i₀ test := by
  obtain ⟨c₀,hc₀,inputs⟩ := tensorInputs origin tensor
  obtain ⟨n,harch₀⟩ := inputs gridPower
  let deg := Finset.univ.sup (fun j => (tensor j).totalDegree)
  refine ⟨c₀,max A (n:ℝ),hc₀,?_⟩
  filter_upwards [hm.eventually harch₀, hm.eventually (eventually_ge_atTop 1),
    hd.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 1),
    realReceiveDegree hm hd k d deg hb₀ (le_refl b₀),
    realReceiveScale hm gridPower (Fintype.card Vars) hz] with i₀ arch hm₁ hd₁ hr hdeg size
  intro power E₀ K₀ C₀ ηWeight accuracy cGrid test est
  unfold RawArbitraryGrid
  intro m N β R J₀ J slots P₁ full W₀ G nz nb K _ _ _ _
    σ₀ S hindex char hinjChar hmul q hq χ idx U V hDM h₀ hsampled ζ hζ hroot hval
    B hB hB' hU hV left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale radius sz hfield fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    reps hsep hweight poly hpoly harch grid hinj hgrid degree ρ hcompat hZ he node
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm₁)
  have hscale : 0 ≤ scale := by
    unfold scale
    have hd' : 0 ≤ D i₀ := zero_le_one.trans hd₁
    positivity
  let d₁ := ⌊scale*radius^b₀⌋₊
  have hdeg' : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ d₁ :=
    fun v hv r w i j => hdeg.2.2 _ (degree v hv r w i j)
  have samples := realReceiveSample (m := m) (gridPower := gridPower) places poly d₁ scale b₀ z
    hm₁ hr hscale hz (size scale hscale d₁ hdeg.2.1) hpoly hdeg' harch grid hgrid
  obtain ⟨hb,hd₀,ha₀,hd₁',ha₁⟩ := arch K
  have htensor : ∀ j, (MvPolynomial.map (algebraMap L K) (tensor j)).totalDegree ≤ deg := by
    intro j
    simp only [MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (algebraMap L K).injective]
    exact Finset.le_sup (f := fun t => (tensor t).totalDegree) (Finset.mem_univ j)
  have hB'' := hB'.trans (Real.rpow_le_rpow_of_exponent_le hm' (le_max_left A (n:ℝ)))
  have hb' : (m:ℝ)^n ≤ (m:ℝ)^max A (n:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm' (le_max_right _ _)
  refine est σ₀ S hindex char hinjChar hmul idx U V hDM h₀ hsampled ζ hζ hroot hval
    hB hB'' hb hb' hU hV hd₀ ha₀ left hbad hleft den hne hlog hden hsize
    Vars d₁ hfield rfl fw places hnePlaces hs₁ Kv embed hdense prime hprime compat hn0 hover
    hnorm hint hunit w hw₀ hweight₀ reps hsep hweight poly tensor deg htensor hdeg.1 grid hinj
    hdeg.2.1 hdeg' (fun v x => ρ v (Γ x)) hZ he
    (receivePointEval₂ ι Γ origin tensor hΓ embed ρ hcompat)
    (fun v _ i => hd₁' (fun a => grid v a (i a)))
    (fun v hv i => ha₁ (fun a => grid v a (i a)) (fun a => hgrid v hv a (i a))) samples node

#print axioms fixedGridBridge
end Q484.Mixed
