import Q484.ChartPhysical.MixedShear
import Q484.ChartPhysical.MixedFullTaylor
import Q484.ChartPhysical.MixedDiscSeries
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

include hexp hD in
theorem mixedGeometrySeries
    (x : L) (Y : Option (Fin dim) → E.ambientPoints L) (hy : mixedKeep C Y)
    (ψ : L →ₐ[K] ℂ) (q : MvPolynomial Σ₀ L)
    (P : (Fin dim → ℕ) → MvPolynomial Σ₀ L)
    (hP : mixedFullTaylor (E := E) exp t C e ψ.toRingHom q P)
    (u : Fin n ⊕ T → L) (cut J : ℕ)
    (g : (Fin l → ℂ) → Σ₀ → ℂ) (v : Fin l → Fin l → ℂ) (c : Fin l → ℂ)
    (hg : ∀ ξ : Fin l → ℂ, g (c + ∑ i, ξ i • v i) =
      Sum.elim (fun _ => ψ x + ξ i₀)
        (fun ji : Option (Fin dim) × ρ => sectionAt C (C.coord ji.2)
          (restrictPoints E.total (embeddingArrow ψ) (Y ji.1) +
            exp (t.symm (mixedShear e h (ψ ∘ u) ξ ji.1))))) :
    ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ),
      HasSum (fun j => ψ (eval u (mixedDiscJet e h x cut (max J (∑ i, j i))
        (letterCoeff q (mixedCoordinates e h C D x Y)) j)) * ∏ i, ξ i ^ j i)
        (conjugatePolynomial ψ.toRingHom (nodeDiscPoly cut (discParameter (u ∘ e)) P) g
          (c + ∑ i, ξ i • v i)) := by
  let points := fun a => restrictPoints E.total (embeddingArrow ψ) (Y a)
  refine mixedDiscSeries e h x cut _ u ψ.toRingHom P g v c _
    (mixedLetterGerm C hexp t D hD e h x Y hy ψ q) ?_ (fun j => max J (∑ i, j i))
      (fun _ => le_max_right _ _)
  have hm : ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), ∀ a,
      (points a + exp (t.symm (mixedShear e h (ψ ∘ u) ξ a))).toMul.left
        (⊥ : PrimeSpectrum ℂ) ∈ C.U := by
    apply eventually_all.mpr
    intro a
    obtain ⟨_,_,ht,_⟩ := translatedSection C (points a) (chartOrbit_mem C ψ _ (hy a)) 0 hexp t
    exact ((mixedShear_tendsto e h (ψ ∘ u) a).eventually ht).mono fun _ hh => hh.choose
  filter_upwards [hm] with ξ hξ
  let B := fun a => points a + exp (t.symm (mixedShear e h (ψ ∘ u) ξ a))
  have hc := hP (ψ x + ξ i₀) B hξ
  have hw : Tendsto (fun w : Fin dim → ℂ => (ψ x + ξ i₀) • w) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun w : Fin dim → ℂ => (ψ x + ξ i₀) • w) := by fun_prop
    simpa using hcont.tendsto 0
  filter_upwards [hw.eventually hc] with w hw'
  dsimp only [AlgHom.coe_toRingHom]
  rw [hg ξ]
  have hmark : eval (Sum.elim ξ w) (discAtIdentity h (ψ.toRingHom x) ((ψ.toRingHom ∘ u) ∘ e) i₀) = ξ i₀ := by
    simp [discAtIdentity]
  simp only [hmark, mixedShear_eval, map_add,
    ← add_assoc, B, points, ite_self, map_zero, add_zero, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hw' ⊢
  refine hw'.congr_fun ?_
  intro a
  have hz : (fun r : Fin n => (0 : Fin dim → ℂ) (e.symm (.inl r))) = (0 : Fin n → ℂ) := rfl
  simp only [Sum.elim_inl,hz,ite_self,map_zero,add_zero]
  ring

#print axioms mixedGeometrySeries
end
end Q484.ChartPhysical
