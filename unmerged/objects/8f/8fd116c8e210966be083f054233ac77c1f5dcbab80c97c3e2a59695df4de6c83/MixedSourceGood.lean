import Q484.ChartPhysical.MixedSourceGenerators
import Q484.ChartPhysical.MixedLetterGerm
import Q484.FourierCut.Polynomial
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.ChartPhysical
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
include hexp hD in
theorem mixedSourceGood [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (Q : vectorPoints E T L) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T L)
    (y : FullGrid (Fin n ⊕ T) N)
    (hy : mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q label y (j.map e)).1))
    (ψ : L →ₐ[K] ℂ) (q : MvPolynomial Σ₀ L)


    (z₀ : Fin n ⊕ T → ℂ) (hz : ∀ i, z₀ (.inl i) = t U i) (c : Fin l → ℝ)
    (hs : (c ((mixedDirectionIndex e ιe).symm (.inl ())) : ℂ) = (y.1.val : ℂ) / N)
    (hp : ∀ j : Option (Fin dim),
      exp (basis ((fun r => (c r : ℂ)) ∘ mixedBlock e (mixedDirectionIndex e ιe) j) +
        if j = none then (c ((mixedDirectionIndex e ιe).symm (.inl ())) : ℂ) • U else 0) =
      restrictPoints E.total (embeddingArrow ψ) (gridBlock Q label y (j.map e)).1)
    {S : Set (Fin l → ℝ)} {eta r W : ℝ} (heta : 0 < eta) (hr : 0 ≤ r) (hW : 1 ≤ W)
    (hg : generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U C) S eta r W)
    (hc : 3 * eta ≤ Metric.infDist c Sᶜ) :
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z₀).submatrix ιe ιe)ᵀ
    let g := mixedSourceGenerators (E := E) e ιe exp basis U C
    let f := conjugatePolynomial ψ.toRingHom q g
    AnalyticAt ℂ f (fun i => (c i : ℂ)) ∧
    ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ),
      HasSum (fun j => ψ (letterCoeff q (mixedCoordinates e (mixedDirectionIndex e ιe)
        C D ((y.1.val : L) / N) (fun a => (gridBlock Q label y (a.map e)).1)) j) *
          ∏ i, ξ i ^ j i)
        (f ((fun i => (c i : ℂ)) + ∑ i, ξ i • symbolDirections M i)) := by
  intro Ψ M g f
  constructor
  · have hl := hg c (lt_of_lt_of_le (by linarith : eta < 3 * eta) hc)
    exact (polyBall ψ.toRingHom q g le_rfl hW hl.1 hl.2).1 _ (Metric.mem_closedBall_self hr)
  · let Y := fun a : Option (Fin dim) => (gridBlock Q label y (a.map e)).1
    let points := fun a => restrictPoints E.total (embeddingArrow ψ) (Y a)
    have hs' : (c ((mixedDirectionIndex e ιe).symm (.inl ())) : ℂ) =
        ψ ((y.1.val : L) / N) := by simpa only [map_div₀, map_natCast] using hs
    filter_upwards [mixedLetterGerm C hexp t D hD e (mixedDirectionIndex e ιe)
      ((y.1.val : L) / N) Y hy ψ q] with ξ hξ
    have he := mixedSourceGenerators_shift (E := E) e ιe exp basis U C t z₀ hz ξ
      (fun i => (c i : ℂ)) _ points hs' hp
    dsimp only at he
    unfold f g conjugatePolynomial
    rw [he]
    exact hξ

#print axioms mixedSourceGood
end
end Q484.ChartPhysical
