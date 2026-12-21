import Q484.SingleCrystal.ChainManyDyadicFamily
namespace Q484.Height
open ComplexFactor MarkedProjection Q484.Scales Q484.CompareFull Filter MvPolynomial
open Q484.QuantTheta Q484.Mixed Q484.Main Q484.Arch Q484.Readout Q484.FourierCut Q484.ChartPhysical Q484.Smooth
set_option maxHeartbeats 5100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {n : ℕ}

def purePadFrequency {m : ℕ} (u : BoundedFrequency n m) : BoundedFrequency (n+1) m :=
  ⟨Fin.cons (0 : ℤ) u.val, by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using u.property j⟩

theorem purePadSource {m : ℕ} (u : BoundedFrequency n m) (x : Fin n → ℂ) :
    sourceModeLinear (purePadFrequency u) (Fin.cons 0 x) = sourceModeLinear u x := by
  rw [sourceModeLinear_apply,sourceModeLinear_apply,Fin.sum_univ_succ]
  simp [purePadFrequency]

theorem hpPureManyDyadicFamily (E : I → EllipticChart K) (e : AnalyticIndex K ≃ Fin (n+1))
    (P₀ : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (s : Fin (n+1) → Bool)
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (Z₀ : FrameForms K n)
    (hcompat : ∀ x : Fin n → ℂ,
      (periodForms e P₀ s).x (Fin.cons 0 x) = Z₀.x x ∧
      (∀ i, (periodForms e P₀ s).z i (Fin.cons 0 x) = Z₀.z i x) ∧
      (∀ i, (periodForms e P₀ s).t i (Fin.cons 0 x) = Z₀.t i x) ∧
      (∀ i j, (periodForms e P₀ s).γ i j (Fin.cons 0 x) = Z₀.γ i j x))
    (periods : I → FW.Periods) (S : I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable (periods i) (S i)) (hadd : ∀ i, FW.Addition (periods i) (E i) i (S i))
    (p v b : ℕ) (hv : 1 ≤ v) (hb : v+3 ≤ b)
    (cost : I → ℝ) (hcost : ∀ i, 0 ≤ cost i) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let r := (R^v)⁻¹
    let A := Z₀
    ∀ (ι F : Type) [Field F] [NumberField F] (ρ : F →+* ℂ) (ii : F), ρ ii = Complex.I →
    ∀ (w : ι → BoundedFrequency n m) (X : Set (Fin n → ℂ)) (W : ℝ),
    1 ≤ W → W ≤ (m:ℝ)^p →
    (∀ i (u : BoundedFrequency (n+1) m), FW.Hyp (periods i) (S i)
      (FW.factor (E i) i (modeA P₀ u e i) (modeB P₀ u e i) (modeH u e i)) r
      (Real.exp (cost i * m/r))) →
    (∀ x ∈ X, A.manySafe E x) →
    (∀ i, ∀ x ∈ X, FW.away (periods i) (S i) (4*r) (A.z i x)) →
    (∀ x : X, ∀ j, ‖A.manyChart E x j‖ ≤ W) →
    (∀ x ∈ X, ‖A.x x‖ ≤ R^v ∧ ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ R^v) →
    ∃ (Q : ι → MvPolynomial (Unit × P K) F) (D bits : ℕ) (G : ℝ),
    0 ≤ G ∧ (∀ u, (Q u).totalDegree ≤ D) ∧
    (∀ u j, ∃ a c : ℤ, (2:F)^bits * (Q u).coeff j = (a:F) + (c:F)*ii) ∧
    (∀ (ψ : F →+* ℂ) u j, ‖ψ ((Q u).coeff j)‖ ≤ Real.exp G) ∧
    (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ G + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    ∀ u x, x ∈ X → ‖eval (A.manyChart E x) (MvPolynomial.map ρ (Q u)) -
      Complex.exp (sourceModeLinear (w u) x)‖ ≤ (1/2 : ℝ)^⌈(m:ℝ)*R^b⌉₊ := by
  filter_upwards [hpManyDyadicFamily E e P₀ s hP htor periods S fw hadd p v b hv hb cost hcost] with m run
  intro R r A ι F inst nf ρ ii hi w X W hW hWp hmode hs haw hval hsize
  let pad : (Fin n → ℂ) → Fin (n+1) → ℂ := fun x => Fin.cons 0 x
  have hchart (x : Fin n → ℂ) : (periodForms e P₀ s).manyChart E (pad x) = A.manyChart E x := by
    obtain ⟨hx,hz,ht,hg⟩ := hcompat x
    simp only [FrameForms.manyChart, FrameForms.manyValues, pad, hx, hz, ht, hg, A]
  have hsafe : ∀ y ∈ pad '' X, (periodForms e P₀ s).manySafe E y := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [FrameForms.manySafe, pad, (hcompat x).2.1, A] using hs x hx
  obtain ⟨Q,D,bits,G,hG,hD,hden,hall,hdeg,hbits,herr⟩ :=
    run ι F ρ ii hi (fun u => purePadFrequency (w u)) (pad '' X) W hW hWp hmode hsafe
      (by
        rintro i _ ⟨x,hx,rfl⟩
        rw [show (periodForms e P₀ s).z i (pad x) = A.z i x from (hcompat x).2.1 i]
        exact haw i x hx)
      (by
        rintro ⟨_,x,hx,rfl⟩ j
        simp only [hchart]
        exact hval ⟨x,hx⟩ j)
      (by
        rintro _ ⟨x,hx,rfl⟩
        simpa only [pad, (hcompat x).1, (hcompat x).2.1, (hcompat x).2.2.1, A] using hsize x hx)
  refine ⟨Q,D,bits,G,hG,hD,hden,hall,hdeg,hbits,?_⟩
  intro u x hx
  have H := herr u (pad x) ⟨x,hx,rfl⟩
  rw [hchart, show sourceModeLinear (purePadFrequency (w u)) (pad x) = sourceModeLinear (w u) x from purePadSource _ _] at H
  exact H

#print axioms hpPureManyDyadicFamily
end Q484.Height

