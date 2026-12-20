import Q484.JointCrystal.ManyPairChainEvent
import Q484.JointCrystal.PureBoxOnHolomorphic
open Q484.FourierCut Q484.Arch Q484.Criterion
namespace Q484.JointCrystal
open Q484.PositiveSection
open Q484.Quant Q484.Spectral Q484.MovingCompare Q484.Corners
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true



open Q484.CompareFull Q484.Mixed
theorem manyPairChainHolomorphic {I : Type} [Fintype I]
    [DecidableEq I] {d n : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (u : Q484.CrystalFull.Frame ℂ) (v₀ : I → Q484.CrystalFull.Frame ℂ)
    
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (a C : ℝ) (d₀ exponent cc : ℕ) (hk : 2 ≤ (2*n)) (hd : 0 < d)
    (hd₀ : (2*n)+75 ≤ windowPhysicalDegree d₀) (he : 29 ≤ exponent)
    (B : ℝ) (hB : 1 ≤ B)
    (ha : 0 < a) (hdBox : 2*n+75 ≤ d₀)
    {T₀ : ℝ} (hT : 0 ≤ T₀) (b₀ : ℕ)
    (hC : ((d₀+6:ℕ):ℝ)+1+T₀+((2*n:ℕ):ℝ)+70+((b₀:ℝ)+1)+1+20 ≤ C)
    (n₀ D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (ξ : Type) [Fintype ξ]
    (A : Fin (2*n) → Matrix (Fin d) (Fin d) ℂ) (hAM : ∀ i, A i * manyBoxBasis h u v₀ = 1)
    (hM : ∀ i j, ‖manyBoxBasis h u v₀ i j‖ ≤ B) (hA : ∀ a i j, ‖A a i j‖ ≤ B) :
    ∀ᶠ i in atTop,
      let m := seq i
      let D := deg i
      ∀ [NeZero (m^(2*n))] [Nonempty (Fin ⌈X m^3⌉₊)]
    {K K₀ : Type} [Field K₀] [NumberField K₀] [Field K] [NumberField K] [Algebra K₀ K]
    [IsScalarTower ℚ K₀ K] [FiniteDimensional K₀ K] [IsGalois K₀ K] [Fintype (K ≃ₐ[K₀] K)]
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod (m^(2*n))))
    (ρ : (K ≃ₐ[K₀] K) →* CoordinateAut (Q484.CrystalFull.Letter I) (m^(2*n)))
    (event : (K ≃ₐ[K₀] K) → Prop) (hindex : S₀.index = m),

      let N := m^(2*n)
      let σ := (orderedTensor (ZMod N) (Q484.CrystalFull.Letter I) (2*n)).comp ρ
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J₀ := m*⌈R⌉₊^((2*n)+65)
      let M := fun _ : Fin (2*n) => manyBoxBasis h u v₀
      let m₁ := d^(2*n)*⌈X m^3⌉₊^(2*n)
      let s := gridS (2*n) m
      let T := Fin (m₁*s) × Bool
      let k₃ := (2*n)*(⌈X m^3⌉₊*d)
      let G := Multiplicative (Fin d → ZMod N)

      let cutoff := ⌈precision 0 m D * R ^ ((windowPhysicalDegree d₀+1:ℕ):ℝ)⌉₊
      let ε := (1/2:ℝ)^(cutoff/4)
      let radius := (R^((b₀:ℝ)+1))⁻¹
      let cut := ⌈precision 0 m D * R ^ ((d₀+1:ℕ):ℝ)⌉₊
      let degree := ((n₀+1) * (D₀+d₁+2) + 2) * (cut+1)
      let bound := Real.exp (((↑(n₀+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * cut)
      ∃ (order : Fin k₃ ≃ Fin (2*n) × β × Fin d) (slot : T → Fin (2*n) ↪ Fin k₃),
      ∀ (τ : K →ₐ[ℚ] ℂ) (ii : K₀)
        (hii : τ (algebraMap K₀ K ii) = Complex.I)
        (base : (Fin (2*n) × β) × BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (input : CurveShiftInput m exponent cc R base)
        (bad : ℕ) (B₀ : ℝ) (hb : bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)
        (hB₀ : 1 ≤ B₀) (hbound : B₀+1 ≤ (2:ℝ)^((m:ℝ)*R^(windowPhysicalDegree d₀-4)))
        (ζ : K) (hz : ζ ^ N = 1) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (badGeom chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
    (hbadGeom : badGeom.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hc : chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hkeep : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ badGeom, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    (z : (Fin d → ℂ) → ξ → ℂ)
    (hη : 0 < η) (hr : radius ≤ η)
    (hbox : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1 - δ)
    (hballs : generatorBalls z Ω η radius ((2:ℝ)^⌈R^2⌉₊))
    (hjet : ∀ g₀ : K ≃ₐ[K₀] K, event g₀ → let perm := (curveBoxTransport (manyNodeBoxMatrix N h (ρ g₀)).val (manyNodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l : (Fin (2*n) × β) × BoundedFrequency d m,
      ∃ (p : MvPolynomial ξ K) (coeff : (Fin d → ZMod N) → (Fin d → ℕ) → K),
        base l = shiftedJet (jetIndices d J₀) (globalJetOrder ((Fin d → ZMod N)) d J₀) 1 coeff ∧
        p.totalDegree ≤ degree ∧
        (∀ (τ : K →+* ℂ) j, ‖τ (p.coeff j)‖ ≤ bound * Real.exp (F₀ * precision 0 m D) + 2) ∧
        ∀ y : (Fin d → ZMod N), keep y →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          (orbitEmbedding τ g₀).toRingHom (coeff y i) =
            holoMultiDeriv (symbolDirections (manyBoxBasis h u v₀)) i (conjugatePolynomial ((orbitEmbedding τ g₀).toRingHom) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)),
      (∀ χ₀ : G → G →* Kˣ, (∀ y z : G, (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) →
      let χ := fun _ : Fin (2*n) × β => χ₀
      (∀ (p : Fin (2*n) → β × Fin d) (z : Fin (2*n) → ℤ), (∀ a, (z a).natAbs ≤ m) →
        let Z₀ := globalShiftIdeal τ.toRingHom J₀ χ divisionQ divisionQ_bijective (fun a => M a.1) order
          (activeShift (activeEmbedding order p) z)
        (∀ a i j, ‖Z₀ a i j‖ ≤ B₀) ∧
        ∀ a, ∃ L E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
          (base (a,activeFrequency order p z a)).map τ.toRingHom = Z₀ a + L + E' ∧ L.rank ≤ bad * (jetIndices d J₀).card ∧
            ∀ i j, ‖E' i j‖ ≤ ε)) →
      ManyPairWindowLetters h u v₀ a C d₀ exponent cc m D S₀ σ event := by
  filter_upwards [manyPairChainEvent h u v₀ scale a C d₀ exponent cc hk hd hd₀ he B hB A hAM hM hA,
    pureBoxOnHolomorphic h (manyBoxBasis h u v₀) scale hk ha d₀ hdBox hT b₀ C hC n₀ D₀ d₁ Q₀ F₀ ξ,
    scale.m_top.eventually (eventually_ge_atTop 2)] with i win run hm
  intro m D nz ne K K₀ _ _ _ _ _ _ _ _ _ S₀ ρ event hindex
  intro N σ R β J₀ M m₁ s T k₃ G cutoff ε radius cut degree bound
  obtain ⟨order,slot,go⟩ := win (K:=K) (K₀:=K₀) S₀ σ event hindex
  refine ⟨order,slot,?_⟩
  intro τ ii hii base input bad B₀ hb hB₀ hbound ζ hz hζ badGeom chart keep hbadGeom hc hkeep Ω η hpoint z hη hr hbox hballs hjet phys
  refine go τ ii hii base input bad B₀ hb hB₀ hbound ζ hz hζ ?_
  intro pick
  have hN : 1 < N := one_lt_pow₀ (show 1 < m from hm) (by omega : 2*n ≠ 0)
  haveI : Fact (1 < N) := ⟨hN⟩
  have hphase : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) := by
    rw [hζ,ZMod.stdAddChar_apply,ZMod.toCircle_apply,ZMod.val_one]
    simp
  obtain ⟨χ₀,hi,hmul,hchar,w,hw,hint,hall,box⟩ :=
    run (K:=K) ρ (jetOrder m) S₀ τ.toRingHom ζ hz hphase order slot (fun g => (orbitEmbedding τ g).toRingHom)
      (fun l => base (pick l)) badGeom chart keep hbadGeom hc hkeep hpoint z hη hr hbox hballs event
      (fun g hg l => hjet g hg (pick l))
  exact ⟨χ₀,hi,hmul,w,hw τ.toRingHom,hint,hall,phys χ₀ hchar,box⟩
#print axioms manyPairChainHolomorphic
end Q484.JointCrystal
