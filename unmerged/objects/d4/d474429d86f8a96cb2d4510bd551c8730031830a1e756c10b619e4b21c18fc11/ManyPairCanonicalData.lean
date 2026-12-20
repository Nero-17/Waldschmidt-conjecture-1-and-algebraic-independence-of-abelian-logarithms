import Q484.JointCrystal.ManyPairConjugateData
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
def ManyPairCanonicalData {I : Type} [Fintype I]
    [DecidableEq I] {d n : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (u : Q484.CrystalFull.Frame ℂ) (v₀ : I → Q484.CrystalFull.Frame ℂ)
    
    (d₀ exponent cc b₀ n₀ D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (ξ : Type) [Fintype ξ] (m D : ℕ)
    [NeZero (m^(2*n))] 
    {K K₀ : Type} [Field K₀] [NumberField K₀] [Field K] [NumberField K] [Algebra K₀ K]
    [IsScalarTower ℚ K₀ K] [FiniteDimensional K₀ K] [IsGalois K₀ K] [Fintype (K ≃ₐ[K₀] K)]
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod (m^(2*n))))
    (ρ : (K ≃ₐ[K₀] K) →* CoordinateAut (Q484.CrystalFull.Letter I) (m^(2*n)))
    (event : (K ≃ₐ[K₀] K) → Prop) (τ : K →ₐ[ℚ] ℂ) (ζ : K) : Prop :=
      let N := m^(2*n)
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
      ∀ (order : Fin k₃ ≃ Fin (2*n) × β × Fin d) (slot : T → Fin (2*n) ↪ Fin k₃),
      ∃ (base : (Fin (2*n) × β) × BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
        (input : CurveShiftInput m exponent cc R base)
        (bad : ℕ) (B₀ : ℝ) (hb : bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)
        (hB₀ : 1 ≤ B₀) (hbound : B₀+1 ≤ (2:ℝ)^((m:ℝ)*R^(windowPhysicalDegree d₀-4)))

    (badGeom chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
    (hbadGeom : badGeom.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hc : chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hkeep : ∀ y ∉ chart, keep y)
    (Ω : Set (Fin d → ℝ)) (η : ℝ)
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
            ∀ i j, ‖E' i j‖ ≤ ε))

theorem ManyPairCanonicalData.conjugate {I : Type} [Fintype I]
    [DecidableEq I] {d n : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter I)
    (u : Q484.CrystalFull.Frame ℂ) (v₀ : I → Q484.CrystalFull.Frame ℂ)
    
    (d₀ exponent cc b₀ n₀ D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (ξ : Type) [Fintype ξ] (m D : ℕ)
    [NeZero (m^(2*n))] 
    {K K₀ : Type} [Field K₀] [NumberField K₀] [Field K] [NumberField K] [Algebra K₀ K]
    [IsScalarTower ℚ K₀ K] [FiniteDimensional K₀ K] [IsGalois K₀ K] [Fintype (K ≃ₐ[K₀] K)]
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter I) → ZMod (m^(2*n))))
    (ρ : (K ≃ₐ[K₀] K) →* CoordinateAut (Q484.CrystalFull.Letter I) (m^(2*n)))
    (event : (K ≃ₐ[K₀] K) → Prop) (τ : K →ₐ[ℚ] ℂ) (ζ : K)
    (ii : K₀) (hii : τ (algebraMap K₀ K ii) = Complex.I)
    (hz : ζ^(m^(2*n)) = 1) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*n))))
    (data : ManyPairCanonicalData h u v₀ d₀ exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ ξ m D S₀ ρ event τ ζ) :
    ManyPairConjugateData h u v₀ d₀ exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ ξ m D S₀ ρ event := by
  intro N R β J₀ M m₁ s T k₃ G cutoff ε radius cut degree bound order slot
  obtain ⟨base,input,bad,B₀,hb,hB₀,hbound,rest⟩ := data order slot
  exact ⟨τ,ii,hii,base,input,bad,B₀,hb,hB₀,hbound,ζ,hz,hζ,rest⟩

#print axioms ManyPairCanonicalData.conjugate
end Q484.JointCrystal
