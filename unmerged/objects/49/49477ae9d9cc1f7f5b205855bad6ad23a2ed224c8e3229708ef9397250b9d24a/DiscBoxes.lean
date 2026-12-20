import Q484.ChartPhysical.DiscView
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

open Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000
open Q484.Stopping
open NumberField
set_option synthInstance.maxSize 8192
variable {n : ℕ} {σ : Type} [Fintype σ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    {F : Type} [Field F] [NumberField F] [Algebra K F] {Letters Places₀ : Type}
    (m D power : ℕ) (α : ℝ) (d₀ k : ℕ) (paper : Bool) [NeZero (m^power)]
    (label : (Fin n → ZMod (m^power)) →+ fieldRows E.total F)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (c c₀ : ℕ) (S : ℝ)
local notation "dim₀" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "reg" => JetIndex dim₀ (sectionOrder paper m k) × Multiplicative (FullGrid (Fin n) (m^power))

theorem appliedDiscBoxes (π : Places₀ → Equiv.Perm reg)
    (shift : Places₀ → Letters → Matrix reg reg (MvPolynomial (Fin n) F))
    (q : Letters → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F) (cut : ℕ)
    (hS : 0 ≤ S)
    (hcut : (cut:ℝ) ≤ precision α m D * (smoothR m)^d₀)
    (hq : ∀ r, ((q r).totalDegree:ℝ) ≤ precision α m D * (smoothR m)^d₀)
    (hm : ∀ (ψ : F →ₐ[K] ℂ) r, simplexMass (MvPolynomial.map ψ.toRingHom (q r)) ≤
       (2:ℝ)^(precision α m D * (smoothR m)^d₀))
    (corr : Matrix reg reg F) (lift : Places₀ → Letters → Matrix reg reg F) (bad : ℕ)
    (ranks : ∀ w r, (lift w r).rank ≤ bad + (1-corr).rank ∧
      (1-corr).rank * ⌊(smoothR m)^31⌋₊ ≤ 2*c*Fintype.card reg ∧
      bad * ⌊(smoothR m)^31⌋₊ ≤ Fintype.card reg*(1+c₀))
    (hint : ∀ w r i j, ((shift w r i j).totalDegree:ℝ) ≤ S)
    (harch : ∀ (τ : InfinitePlace F) w r i j a, ‖τ.embedding ((shift w r i j).coeff a)‖ ≤ Real.exp S)
    (he : ∀ w r,
      let a := discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
        (Readout.shiftBlock (flattenShift n)) Δ (q r) cut (sectionOrder paper m k)
      let raw : Matrix reg reg (MvPolynomial (Fin n) F) :=
        shiftedJet (jetIndices dim₀ (sectionOrder paper m k))
          (globalJetOrder (FullGrid (Fin n) (m^power)) dim₀ (sectionOrder paper m k)) 1
          (fun x j => zeroSpecialize (a x j))
      shift w r = waveShear (π w) raw * (waveShear (π w) corr).map
        (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) +
        (lift w r).map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)) :
    DiscBoxes C m D power α d₀ k paper label Δ c c₀ S π shift := by
  unfold DiscBoxes
  intro ψ hinj exp e t a₀ d B e₁ e₂ b T grid hΔ P hP hp₁ hp₂ l R N prec s bits L
  obtain ⟨_,_,_,run⟩ := grid
  obtain ⟨_,_,_,_,hL,hR,hN,hL₂,letters⟩ := run
  obtain ⟨p,hp,hz⟩ := letters label ψ hinj
  refine ⟨hL,hR,hN,hL₂,p,hp,?_⟩
  intro z hsize u y mat v
  obtain ⟨hu,hinv,hM,hI,hv,U,hUV,hVU,hU,hV,go⟩ := hz z hsize
  have hdec : (fun a b : reg => instDecidableEqProd a b) =
      (fun a b : reg => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [← hdec] at hVU
  refine ⟨hu,hinv,hM,hI,hv,U,hUV,hVU,hU,hV,?_⟩
  intro X I w r
  obtain ⟨hl,hc,hb⟩ := ranks w r
  rw [hdec] at hl hc
  have raw := go Δ hΔ P hP (q r) cut hp₁ hp₂ (le_refl _) (le_refl _) hcut (hq r) (hm ψ r)
  have result := raw (π w) corr (lift w r) c c₀ bad hl hc hb S hS
  have eq := he w r
  dsimp only at eq result
  rw [← eq] at result
  exact result (hint w r) (fun τ => harch τ w r)

#print axioms appliedDiscBoxes
end Q484.ChartPhysical
