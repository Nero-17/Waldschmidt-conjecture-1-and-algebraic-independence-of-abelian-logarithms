import Q484.JointCrystal.PairDiscJetsInputN7
import Q484.JointCrystal.PairWindowJetsN7
import Q484.FourierCut.Polynomial
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.MovingCompare
open Q484.Readout Q484.ReceivingFull
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (hexp : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

open Q484.Local
set_option maxHeartbeats 2400000

open MvPolynomial
variable {dim l : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (s : ℂ) (z : Fin n ⊕ T → ℂ)
local notation "i₀" => (h.symm (Sum.inl ()))

open Q484.FourierCut
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)


open Q484.Mixed Q484.Division Q484.Spread Q484.Main Q484.Smooth
open scoped Matrix
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
open Q484.ChartPhysical
include hexp hD in
theorem pairDiscReadoutN7 [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (Q : vectorPoints E T L) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T L)
    {G : Type} [Group G] [Fintype G] [DecidableEq G] (y : G → FullGrid (Fin n ⊕ T) N)
    (grid : G → Fin l → Fin N) (badSet : Finset G)
    (hy : ∀ x ∉ badSet, mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q label (y x) (j.map e)).1))
    (ψ : L →ₐ[K] ℂ) (q : MvPolynomial Σ₀ L)
    (z₀ : Fin n ⊕ T → ℂ) (hz : ∀ i, z₀ (.inl i) = t U i)
    {S : Set (Fin l → ℝ)} {eta r W : ℝ} (heta : 0 < eta) (hr : 0 ≤ r) (hW : 1 ≤ W)
    (hg : generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U C) S eta r W)
    (cut H b J : ℕ) :
    let c := fun x => Q484.FourierCut.gridPoint (grid x)
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z₀).submatrix ιe ιe)ᵀ
    let v := symbolDirections M
    let gen := mixedSourceGenerators (E := E) e ιe exp basis U C
    let a := fun x => letterCoeff q (mixedCoordinates e (mixedDirectionIndex e ιe)
      C D (((y x).1.val : L) / N) (fun j => (gridBlock Q label (y x) (j.map e)).1))
    (∀ x ∉ badSet, (c x ((mixedDirectionIndex e ιe).symm (.inl ())) : ℂ) = ((y x).1.val : ℂ) / N) →
    (∀ x ∉ badSet, ∀ j : Option (Fin dim),
      exp (basis ((fun r => (c x r : ℂ)) ∘ mixedBlock e (mixedDirectionIndex e ιe) j) +
        if j = none then (c x ((mixedDirectionIndex e ιe).symm (.inl ())) : ℂ) • U else 0) =
      restrictPoints E.total (embeddingArrow ψ) (gridBlock Q label (y x) (j.map e)).1) →
    (∀ x ∉ badSet, 3 * eta ≤ Metric.infDist (c x) Sᶜ) →
    retainedJets S eta cut H b J v (conjugatePolynomial ψ.toRingHom q gen) →
    ∀ (χ : G → G →* Lˣ) (labels : G → Fin l → ZMod N) (bij : Function.Bijective labels)
      (m bad : ℕ) (cost mass bound ε : ℝ),
    (∀ x (u : Fin l → ℤ), realPhase (c x) u =
      ψ.toRingHom (globalShiftChar χ labels bij (fun i => (u i : ZMod N)) x : L)) →
    0 ≤ cost → (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ cost) →
    cut ≤ m^2 → badSet.card ≤ bad →
    (2 * (m : ℝ)^2 + 1)^l * 2^H ≤ mass →
    ((2 * (m : ℝ)^2 + 1)^l * 2^H) * (1 + cost * cut)^J ≤ bound →
    (1 / 2 : ℝ)^b ≤ ε →
    ∃ weights : (Fin l → ℤ) → ℂ, (∑ u ∈ retainedModes l cut, ‖weights u‖) ≤ mass ∧
      let T₀ := fourierRegister ψ.toRingHom J χ labels bij M cut weights
      (∀ i j, ‖T₀ i j‖ ≤ bound) ∧
      ∃ A₀ E₀, (productJet J a).map ψ.toRingHom = T₀ + A₀ + E₀ ∧
        A₀.rank ≤ bad * (jetIndices l J).card ∧ ∀ i j, ‖E₀ i j‖ ≤ ε := by
  intro c Ψ M v gen a hs hp hc hret χ labels bij m bad cost mass bound ε phase hcost hv hm hb hm' hb' he
  have jets := pairDiscJetsInputN7 C hexp t D hD e ιe basis U Q label y grid badSet hy
    ψ q z₀ hz heta hr hW hg cut H b J hs hp hc hret
  exact Q484.JointCrystal.pairWindowJetsN7 ψ.toRingHom χ labels bij M grid v phase
    (symbolDirections_mulVec M) hcost hv hm badSet hb hc (productJet J a) jets hm' hb' he

end
end Q484.MovingCompare
#print axioms Q484.MovingCompare.pairDiscReadoutN7
