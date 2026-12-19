import Q484.CompareFull.AutoGrid
namespace Q484.CompareFull
open Q484.Mixed Q484.Division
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
theorem autoGridComparison (B : Type) [Field B] [NumberField B]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (ηWeight : ℝ) (hηWeight : 0 ≤ ηWeight)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    (origin : (Fin k → Fin d) → B) (tensor : (Fin k → Fin d) → MvPolynomial Vars B)
    {E : Type} [Field E] (ι : B →+* E) (Γ : Vars → E)
    (hΓ : ∀ j, MvPolynomial.eval₂Hom ι Γ (tensor j) = ι (origin j))
    (v₀ : Ideal (𝓞 B)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (b₀ : ℝ) (hb₀ : 43 ≤ b₀)
    (gridPower a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) :
    let z := max (max (u+3) (b₀+5)) (10*(((2*(k+65):ℕ):ℝ)))
    let E₀ := 2*(2*(z+1)+1)
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (η₀ K₀ C₀ : ℝ),
    0 < η₀ → 0 ≤ C₀ → ∃ t : ℝ, 0 < t ∧ ∀ {b : ℕ → ℝ}, (∀ᶠ i in atTop, 1 ≤ b i) →
    (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)) →
    ∀ᶠ j in atTop,
    AutoGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy Vars origin tensor ι Γ v₀ gridPower b₀ (b₀+2) a u T A C j
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ∧
    AutoGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy Vars origin tensor ι Γ v₀ gridPower b₀ (b₀+2) a u T A C j
      (fun S y => Four S (D j) (b j) (M j) y) := by
  intro z E₀
  obtain ⟨_,_,inputs⟩ := tensorInputs origin tensor
  obtain ⟨n,arch⟩ := inputs gridPower
  obtain ⟨accuracy,hpos,run⟩ := fixedGridAuto B imag himag hm hd hr hl hk hdim p e
    ηWeight hηWeight targets data ext flux seed origin tensor ι Γ hΓ b₀ hb₀ gridPower a u T A C hT hu
  refine ⟨accuracy,hpos,?_⟩
  intro power η₀ K₀ C₀ hη₀ hC₀
  obtain ⟨t,ht,step⟩ := run (max power n) η₀ K₀ C₀ hη₀ hC₀
  refine ⟨t,ht,?_⟩
  intro b hb hlog
  have ha : 0 < exponent d k := by
    have hk' : 0 < k := by omega
    unfold exponent
    positivity
  have hB₀ : 0 < (Module.finrank ℚ B : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  filter_upwards [step hb hlog, hm.eventually arch, hm.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_neg_atTop ha).comp hd).eventually (gt_mem_nhds (one_div_pos.mpr hB₀))]
    with j ex bounds hm₁ hw
  have convertGrid (test : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k)) → ((Fin k → Fin d) → ℂ) → Prop)
      (est : RawArbitraryGrid B imag M D k d p e (max power n) E₀ z K₀ C₀ ηWeight accuracy
        Vars origin tensor ι Γ gridPower b₀ (b₀+2) a u T A C j test) :
      AutoGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy Vars origin tensor ι Γ v₀
        gridPower b₀ (b₀+2) a u T A C j test := by
    unfold AutoGrid
    intro m N β R J₀ G nz nb K _ _ _ _ σ₀ S hindex U V hDM h₀ hsampled ζ hζ hroot
      B' hB hB' hU hV left bad hbad hleft den hne hlog' hden hsize P radius sz hfield fw
      places Kv embed reps hsep hweight poly hpoly harch grid hinj hgrid degree ρ hcompat hZ he node
    obtain ⟨char,hinjChar,hmul,hval,⟨idx⟩⟩ := autoCharacter k ⌈X m^3⌉₊ d σ₀ ζ hζ hroot
    obtain ⟨hnePlaces,hs,hn0,hover,hweight₀⟩ := receivePlaces K p v₀
    have hint (v : ↥places) (x : 𝓞 K) : ‖embed v (algebraMap (𝓞 K) K x)‖ ≤ 1 :=
      (receive_localRing K p v₀ v _).mpr (nodeRing_mem K v.val x)
    refine est σ₀ S hindex char hinjChar hmul idx U V hDM hsampled ζ hζ hroot hval
      hB hB' hU hV left hbad ?_ den hne hlog' hden hsize hfield fw places hnePlaces hs
      Kv embed (receive_dense K p v₀) (vPrime (F := K) (NeZero.ne v₀)) (fun _ => rfl)
      (receive_compatible K p v₀) hn0 hover (receive_norm K p v₀) hint (receive_unit K p v₀)
      (1 / (Module.finrank ℚ B : ℝ)) hw.le hweight₀ reps hsep hweight poly hpoly harch
      grid hinj hgrid degree ρ hcompat hZ he ?_
    · intro r w
      rw [frequencyIdeal_eq_auto σ₀ ζ hζ char hval U J₀ r w]
      exact hleft r w
    · intro v hv i φ hφ
      obtain ⟨g,M',data',ok⟩ := node v hv i φ hφ
      exact ⟨g,M',autoData_model (m := m) (n := n) data'
        ((bounds K).2.2.2.2 (fun a => grid v a (i a)) (fun a => hgrid v hv a (i a)) φ.toRingHom)
        hm₁,ok⟩
  constructor
  · exact convertGrid
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y)
      ex.1
  · exact convertGrid (fun S y => Four S (D j) (b j) (M j) y) ex.2
#print axioms autoGridComparison
end Q484.CompareFull
