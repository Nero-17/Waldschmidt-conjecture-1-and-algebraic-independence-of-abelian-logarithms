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
    (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

def mixedSourceGenerators (y : Fin l → ℂ) : Unit ⊕ (Option (Fin dim) × ρ) → ℂ :=
  let h := mixedDirectionIndex e ιe
  Sum.elim (fun _ => y (h.symm (.inl ()))) (fun ji =>
    sectionAt C (C.coord ji.2) (exp (basis (y ∘ mixedBlock e h ji.1) +
      if ji.1 = none then y (h.symm (.inl ())) • U else 0)))

variable [Fintype T] [DecidableEq T]

theorem mixedSourceGenerators_shift
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (z : Fin n ⊕ T → ℂ) (hz : ∀ i, z (.inl i) = t U i) (ξ c : Fin l → ℂ) (s : ℂ)
    (points : Option (Fin dim) → fieldRows E.total ℂ)
    (hs : c ((mixedDirectionIndex e ιe).symm (.inl ())) = s)
    (hp : ∀ j, exp (basis (c ∘ mixedBlock e (mixedDirectionIndex e ιe) j) +
      if j = none then c ((mixedDirectionIndex e ιe).symm (.inl ())) • U else 0) = points j) :
    let h := mixedDirectionIndex e ιe
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z).submatrix ιe ιe)ᵀ
    mixedSourceGenerators (E := E) e ιe exp basis U C (c + ∑ i, ξ i • symbolDirections M i) =
      Sum.elim (fun _ : Unit => s + ξ (h.symm (.inl ())))
        (fun ji : Option (Fin dim) × ρ => sectionAt C (C.coord ji.2)
          (points ji.1 + exp (t.symm (ξ ∘ mixedBlock e h ji.1)))) := by
  intro h Ψ M
  let v := ∑ i, ξ i • symbolDirections M i
  have hm : v (h.symm (.inl ())) = ξ (h.symm (.inl ())) :=
    (mixedDirectionBlock e ιe Ψ z ξ).1
  funext u
  rcases u with _ | ⟨j,r⟩
  · exact congrArg₂ (· + ·) hs hm
  · have hv : basis (v ∘ mixedBlock e h j) +
        (if j = none then v (h.symm (.inl ())) • U else 0) =
        t.symm (ξ ∘ mixedBlock e h j) := by
      have hl : t (basis (v ∘ mixedBlock e h j)) = (ξ ∘ mixedBlock e h j) -
          (if j = none then ξ (h.symm (.inl ())) • (fun u => z (.inl u)) else 0) :=
        mixedDirectionLift e ιe basis t z ξ j
      apply t.injective
      rw [map_add, hl, LinearEquiv.apply_symm_apply, hm, funext hz]
      split <;> simp
    have hc : exp (basis (c ∘ mixedBlock e h j) +
        if j = none then c (h.symm (.inl ())) • U else 0) = points j := hp j
    change sectionAt C (C.coord r)
      (exp (basis ((c ∘ mixedBlock e h j) + (v ∘ mixedBlock e h j)) +
        if j = none then (c (h.symm (.inl ())) + v (h.symm (.inl ()))) • U else 0)) =
      sectionAt C (C.coord r) (points j + exp (t.symm (ξ ∘ mixedBlock e h j)))
    rw [← hc, ← hv, ← map_add exp, map_add basis]
    by_cases hj : j = none
    · simp only [if_pos hj, add_smul, add_add_add_comm (basis (c ∘ mixedBlock e h j)) (basis (v ∘ mixedBlock e h j))]
    · simp only [if_neg hj, add_zero]

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.mixedSourceGenerators_shift


