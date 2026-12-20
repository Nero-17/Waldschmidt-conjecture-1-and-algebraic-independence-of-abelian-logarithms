import Q484.JointCrystal.PairDiscRetainedJetN7
import Q484.MixedFull.ProductJet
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
theorem pairDiscJetsInputN7 [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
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
    ∃ (coeff : G → (Fin l → ℕ) → L) (f : (Fin l → ℂ) → ℂ),
      productJet J a = shiftedJet (jetIndices l J) (globalJetOrder G l J) 1 coeff ∧
      retainedJets S eta cut H b J v f ∧
      ∀ x ∉ badSet, ∀ j : Fin l → ℕ, (∑ i, j i) ≤ J →
        ψ.toRingHom (coeff x j) = holoMultiDeriv v j f (fun i => (c x i : ℂ)) /
          ∏ i, ((j i).factorial : ℂ) := by
  intro c Ψ M v gen a hs hp hc hret
  refine ⟨a, conjugatePolynomial ψ.toRingHom q gen, rfl, hret, ?_⟩
  intro x hx j _
  exact pairDiscRetainedJetN7 C hexp t D hD e ιe basis U Q label (y x) (hy x hx) ψ q
    z₀ hz (c x) (hs x hx) (hp x hx) heta hr hW hg (hc x hx) j

end
end Q484.MovingCompare
#print axioms Q484.MovingCompare.pairDiscJetsInputN7
