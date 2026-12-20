import Q484.QuantFull.OrbitShiftShiftAt
import Q484.QuantFull.ModelScale
import Q484.CompareFull.ModelAt
namespace Q484.QuantTheta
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
open Q484.OneEquation
theorem orbitSourceShift (θ : ℝ) {M Z : ℕ → ℕ} (scale : PaperScale M Z)
    {k d c₀ : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (hc₀ : 0 < c₀)
    (A u : ℝ) (hu : 45 ≤ u) :
    ∀ᶠ i in atTop, ∀ {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [IsScalarTower ℚ L K] [NeZero ((M i)^k)]
    {D : ℝ} {e₁ power : ℕ} {E K₀ C₀ T C : ℝ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod ((M i)^k))}
    {g : (K ≃ₐ[L] K) → (Matrix (Fin d) (Fin d) (ZMod ((M i)^k)))ˣ}
    {direction : Fin d → ℂ}, 0 ≤ D → S.index = M i →
    ModelAt L K k d (M i) (D^((1+θ)/2)) e₁ power c₀ E K₀ C₀ u T A C ⊥ g direction →
    Q484.QuantTheta.ShiftAt θ L K k d (M i) D e₁ power E K₀ C₀ (u+1) T A C S g direction := by
  filter_upwards [singleBudget scale hk hdim hc₀ A u hu] with i budget
  intro L K _ _ _ _ _ _ _ D e₁ power E K₀ C₀ T C S g direction hD hindex source
  apply source
  intro N β R J₀ slots nb G grp fg dg σ₀ imag himag q hq χ hχ hqmul hχmul idx U V hDM h₀ hdir ζ hζ hroot
      B b hB hB' hb hb' hU hV hdv hall left bad hbad hleft den hne hlog hden hsize hfield fw model
  let m := M i
  let S' := S.map (targetEquiv N (Equiv.refl (Fin k → Fin d))).toAddMonoidHom
  have hindex' : S'.index = m := (congrArg AddSubgroup.index (principalRowMap S)).trans hindex
  obtain ⟨hv,hd,ha⟩ := movingHeight β σ₀.toRingHom h₀ (fun i => σ₀ (h₀ i)) (fun _ => rfl) hb hdv hall
  obtain ⟨den',hne',hlog',hden',hsize'⟩ := budget S' q hq χ hχ ζ hroot (movingDirection β h₀)
    (zero_le_one.trans hb) hb' hd ha left den hne hlog hden hsize
  intro target build
  refine build G σ₀ imag himag q hq χ hχ hqmul hχmul idx U V hDM (fun i => σ₀ (h₀ i))
    hdir ζ hζ hroot (movingDirection β h₀) hv B b hB hB' (zero_le_one.trans hb) hb' hU hV c₀ hd ha
    left bad hbad hleft den' hne' hlog' hden' hsize' hfield fw ?_
  intro γ hγ
  exact (model γ hγ).localizedTheta (θ := θ) (D := D) hD (by omega) S' hindex' idx hq hχ _ (fun _ => rfl)

#print axioms orbitSourceShift
end Q484.QuantTheta


