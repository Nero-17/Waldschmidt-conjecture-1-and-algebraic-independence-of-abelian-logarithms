import Q484.ChartPhysical.MixedDirectionsGenerators
import Q484.ChartPhysical.MixedGeometrySeries
import Q484.MixedFull.MixedGridPolynomial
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
theorem mixedGridSeries [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T L)
    (y : FullGrid (Fin n ⊕ T) N)
    (hy : mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1))
    (ψ : L →ₐ[K] ℂ) (q : MvPolynomial Σ₀ L)
    (P : (Fin dim → ℕ) → MvPolynomial Σ₀ L)
    (hP : mixedFullTaylor (E := E) exp t C e ψ.toRingHom q P)
    (u : Fin n ⊕ T → L) (cut J : ℕ) (c : Fin l → ℂ)
    (hs : c ((mixedDirectionIndex e ιe).symm (.inl ())) = (y.1.val : ℂ) / N)
    (hp : ∀ j : Option (Fin dim), exp (basis (c ∘ mixedBlock e (mixedDirectionIndex e ιe) j)) =
      restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label y (j.map e)).1) :
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (ψ ∘ u)).submatrix ιe ιe)ᵀ
    let g := mixedGridGenerators (E := E) e ιe exp basis C
    ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ),
      HasSum (fun j => ψ (eval u (mixedGridPolynomial e (mixedDirectionIndex e ιe)
        C D label y cut (max J (∑ i, j i)) q j)) * ∏ i, ξ i ^ j i)
        (conjugatePolynomial ψ.toRingHom (nodeDiscPoly cut (discParameter (u ∘ e)) P) g
          (c + ∑ i, ξ i • symbolDirections M i)) := by
  intro Ψ M g
  let Y := fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1
  have hs' : c ((mixedDirectionIndex e ιe).symm (.inl ())) = ψ ((y.1.val : L) / N) := by
    simpa only [map_div₀, map_natCast] using hs
  refine mixedGeometrySeries C hexp t D hD e (mixedDirectionIndex e ιe)
    ((y.1.val : L) / N) Y hy ψ q P hP u cut J g (symbolDirections M) c ?_
  intro ξ
  exact mixedGridGenerators_shift (E := E) e ιe exp basis C t (ψ ∘ u) ξ c _
    (fun j => restrictPoints E.total (embeddingArrow ψ) (Y j)) hs' hp

#print axioms mixedGridSeries
end
end Q484.ChartPhysical
