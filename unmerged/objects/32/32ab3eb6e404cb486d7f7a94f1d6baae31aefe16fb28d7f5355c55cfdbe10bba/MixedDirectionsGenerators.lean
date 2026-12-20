import Q484.ChartPhysical.MixedDirectionsBlock
import Q484.Readout.SectionFlow

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Matrix
namespace Q484.ChartPhysical
open Q484.Readout Q484.Geometry Q484.Arch Q484.TangentBase Q484.Main Q484.FourierCut
open Q484.ReceivingFull Q484.Mixed
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {n dim l : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {ρ : Type} [Fintype ρ]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

def mixedGridGenerators (y : Fin l → ℂ) : Unit ⊕ (Option (Fin dim) × ρ) → ℂ :=
  let h := mixedDirectionIndex e ιe
  Sum.elim (fun _ => y (h.symm (.inl ()))) (fun ji =>
    sectionAt C (C.coord ji.2) (exp (basis (y ∘ mixedBlock e h ji.1))))

variable [Fintype T] [DecidableEq T]

theorem mixedGridGenerators_shift
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (z : Fin n ⊕ T → ℂ) (ξ c : Fin l → ℂ) (s : ℂ)
    (points : Option (Fin dim) → fieldRows E.total ℂ)
    (hs : c ((mixedDirectionIndex e ιe).symm (.inl ())) = s)
    (hp : ∀ j, exp (basis (c ∘ mixedBlock e (mixedDirectionIndex e ιe) j)) = points j) :
    let h := mixedDirectionIndex e ιe
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z).submatrix ιe ιe)ᵀ
    mixedGridGenerators (E := E) e ιe exp basis C (c + ∑ i, ξ i • symbolDirections M i) =
      Sum.elim (fun _ : Unit => s + ξ (h.symm (.inl ())))
        (fun ji : Option (Fin dim) × ρ => sectionAt C (C.coord ji.2)
          (points ji.1 + exp (t.symm ((ξ ∘ mixedBlock e h ji.1) -
            if ji.1 = none then ξ (h.symm (.inl ())) • (fun u => z (.inl u)) else 0)))) := by
  intro h Ψ M
  let v := ∑ i, ξ i • symbolDirections M i
  funext u
  rcases u with _ | ⟨j,r⟩
  · change c (h.symm (.inl ())) + v (h.symm (.inl ())) = _
    exact congrArg₂ (· + ·) hs (mixedDirectionBlock e ιe Ψ z ξ).1
  · have hv : basis (v ∘ mixedBlock e h j) =
        t.symm ((ξ ∘ mixedBlock e h j) -
          if j = none then ξ (h.symm (.inl ())) • (fun u => z (.inl u)) else 0) := by
      apply t.injective
      rw [LinearEquiv.apply_symm_apply]
      exact mixedDirectionLift e ιe basis t z ξ j
    have hc : exp (basis (c ∘ mixedBlock e h j)) = points j := hp j
    change sectionAt C (C.coord r)
      (exp (basis ((c ∘ mixedBlock e h j) + (v ∘ mixedBlock e h j)))) =
      sectionAt C (C.coord r) (points j + exp (t.symm ((ξ ∘ mixedBlock e h j) -
        if j = none then ξ (h.symm (.inl ())) • (fun u => z (.inl u)) else 0)))
    rw [map_add, map_add, hc, hv]

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.mixedGridGenerators_shift

