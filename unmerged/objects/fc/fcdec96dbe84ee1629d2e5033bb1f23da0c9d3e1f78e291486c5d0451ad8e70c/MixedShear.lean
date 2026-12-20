import Q484.ChartPhysical.MixedLetterGerm
import Q484.Local.DiscSubstitution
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
def mixedShear (ξ : Fin l → ℂ) (j : Option (Fin dim)) : Fin n → ℂ :=
  (ξ ∘ mixedBlock e h j) - if j = none then ξ i₀ • (fun u => z (.inl u)) else 0

theorem mixedShear_tendsto (j : Option (Fin dim)) :
    Tendsto (fun ξ => mixedShear e h z ξ j) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun ξ => mixedShear e h z ξ j) := by
    cases j <;> simp only [mixedShear, if_true, Option.some_ne_none, if_false] <;>
      apply continuous_pi <;> intro r <;> simp only [Pi.sub_apply, Function.comp_apply,
        Pi.smul_apply] <;> fun_prop
  have hz : mixedShear e h z 0 j = 0 := by
    cases j <;> funext r <;> simp [mixedShear]
  simpa only [hz] using hc.tendsto 0

theorem mixedShear_eval (ξ : Fin l → ℂ) (w : Fin dim → ℂ) (j : Option (Fin dim)) :
    (fun r => eval (Sum.elim ξ w) (discAtIdentity h s (z ∘ e) (mixedBlock e h j r))) =
      mixedShear e h z ξ j + (if j = none then
        (fun r => ((s + ξ i₀) • w) (e.symm (.inl r))) else 0) := by
  funext r
  have hb (a : Option (Fin dim)) : mixedBlock e h a r = h.symm (.inr (a,e.symm (.inl r))) := rfl
  cases j <;> simp [mixedShear, hb, discAtIdentity,
    smul_eq_mul] <;> ring

#print axioms mixedShear_eval
end
end Q484.ChartPhysical
