import Q484.QuantFull.PhysicalAt
import Q484.QuantFull.AnyReceive
import Q484.QuantFull.ThetaLiftScale
import Q484.QuantFull.DivisionNodeAny
import Q484.QuantFull.GridNodePower
import Q484.OneEquation.NodeGrid
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Division
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Matrix Classical NumberField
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
variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : ι → L₀}

open Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch
set_option linter.unusedVariables false

theorem physicalAt_of_any (seq : QuantitativeInput r t E x₀) {M D : ℕ → ℕ}
    (scale : PaperScale M D) {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d)
    (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (ιe : Fin d ≃ Letter ι)
    {τ : ℂ} {U₀ : Matrix ι ι ℂ} (hτ : τ ≠ 0) (hU₀ : U₀.det ≠ 0)
    (e₁ : ℕ) {p : ℕ} [Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ power : ℕ, ∀ b₀ cGrid : ℝ, 43 ≤ b₀ → ∀ᶠ j in atTop,
    coeffHeight (seq.f j) ≤ (M j:ℝ) →
    ∀ {E₀ z K₀ C₀ accuracy u T C : ℝ} {v₁ : ι → ℂ}
      (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
      (point : ∀ v, ι → receiveField K p v₀ v),
      AnyReceive seq L M D d p power ιe E₀ z K₀ C₀ accuracy 3 b₀ cGrid u T C j K v₀ point τ U₀ v₁ →
      PhysicalDivisionAt seq L M D d p ιe E₀ z K₀ C₀ accuracy e₁ b₀ cGrid u T C j K v₀ point τ U₀ v₁ := by
  obtain ⟨power,hpow⟩ := gridNodePower seq ιe hτ hU₀ 3
  refine ⟨power,?_⟩
  intro b₀ cGrid hb₀
  filter_upwards [Q484.QuantTheta.receiveLiftScale seq.ht scale hk hdim e₁ p hb₀,
    scale.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp scale.m_top).eventually (eventually_gt_atTop 0),
    scale.m_top.eventually hpow,
    thetaSites scale ((1+seq.θ)*exponent d (Fintype.card ι * r)) cGrid]
    with j bounds hm hr hp hsites
  intro hheight E₀ z K₀ C₀ accuracy u T C v₁ K _ _ _ _ point recv
  unfold PhysicalDivisionAt
  intro k m N β R J₀ slots U G nz nb σ₀ ζ hζ hroot left bad hbad hleft hjoint hsize
    P sz places Kv embed hfield fw hZ I Ω limit perm raw Z proj trim hproj original deleted H cost
    hH hlim hcost hd hu hnorm arch sample corrected ht hc hcorrect
    base extra hsplit ℓ a₀ a₁ hl hs hn ha ha₁ hb hside node
  obtain ⟨χ,hχ,hmul,hval⟩ := divisionCharacter d σ₀.toRingHom ζ hζ hroot
  let idx : Fin slots ≃ Fin k × β × Fin d := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod, β, slots])
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hr' : 0 < smoothR m := hr
  have hJ : 0 < J₀ := Nat.ceil_pos.mpr (by positivity : 0 < (m:ℝ)*smoothR m^40)
  let _ : Nonempty (JetIndex d J₀) := ⟨⟨fun _ => 0, by simpa [jetDegree] using hJ⟩⟩
  have hP0 : 0 ≤ P := by unfold P; positivity
  obtain ⟨hL, hthr, hi, hP, hbl⟩ := bounds divisionQ divisionQ_bijective K hfield
  obtain ⟨lift,hll,hj,deg,he,rank⟩ := liftFamily p places Kv embed point
    (vPrime (F := K) (NeZero.ne v₀)) (receive_compatible K p v₀) (receive_dense K p v₀)
    fw perm raw Z proj trim original deleted ⌊P*R^b₀⌋₊ H P cost hH hP0 hd hu hnorm ht hc hcorrect
  obtain ⟨hpoly,harch⟩ := receiveLift (Fact.out : p.Prime).one_lt hL hlim hthr hi hP hcost hbl
    places perm raw trim lift arch hll hj
  let poly := fun v r w => rightGrid (perm v) (raw (r,w)) trim (lift v (r,w))
  refine recv (G := G) σ₀ divisionQ divisionQ_bijective (fun _ => χ) (fun _ => hχ)
    divisionQ_mul (fun _ => hmul) idx ζ hζ hroot left hbad (hleft χ hval) hjoint hsize
    poly hpoly harch (fun _ _ i => (i.val : ℤ))
    (fun _ _ _ _ _ h => Fin.ext (Int.ofNat_inj.mp h))
    (fun _ _ _ => hsites) (fun v hv r w => deg v hv (r,w)) hZ ?_ ?_
  · intro v r w i l
    rw [hproj]
    exact (he v (r,w) i l).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  intro v hv i φ
  obtain ⟨g,boxes⟩ := node v hv i φ
  let x := fun a => ((i a).val : ℤ)
  obtain ⟨W,hWM,hh,hM,hW⟩ := hp j hheight L x (fun a => hsites (i a))
  rw [hsplit]
  exact divisionNodeAny (m := m) (k := k) (d := d) (D j) seq.θ E₀ accuracy power base C₀ extra g φ
    σ₀.toRingHom χ (gridJets L seq j ιe) x ζ (perm v) (fun r w => raw (r,w)) proj trim
    (fun r w => lift v (r,w))
    (fun _ : Fin k => ((periodDiagonal τ U₀ * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ)
    W hχ hζ hroot hval hWM hh hM hW ℓ a₀ a₁ deleted hl hs hn ha ha₁ hb
    (fun r w => rank v hv (r,w) (fun a => (x a : K)) φ.toRingHom) hside boxes

#print axioms physicalAt_of_any
end Q484.QuantTheta

