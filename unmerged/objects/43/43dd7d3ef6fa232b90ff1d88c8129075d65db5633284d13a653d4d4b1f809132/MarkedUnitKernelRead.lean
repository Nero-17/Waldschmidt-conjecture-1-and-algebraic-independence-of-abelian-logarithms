import Mathlib
namespace Q484.HeightFull
variable {G E : Type*} [AddCommGroup G] [AddCommGroup E]
variable (p : G →+ E) (κ : p.ker ≃+ Additive ℂˣ)
noncomputable def chartInclusion : Additive ℂˣ →+ G :=
  p.ker.subtype.comp κ.symm.toAddMonoidHom

noncomputable def chartRead (x : G) : ℂ := by
  classical
  exact if h : x ∈ p.ker then ((κ ⟨x,h⟩).toMul : ℂ) else 0

theorem chartInclusion_injective : Function.Injective (chartInclusion p κ) := by
  intro a b e
  exact κ.symm.injective (Subtype.ext e)

theorem chartInclusion_ker (x : G) (hx : p x = 0) : ∃ c, chartInclusion p κ c = x := by
  refine ⟨κ ⟨x,hx⟩,?_⟩
  change (κ.symm (κ ⟨x,hx⟩)).val = x
  rw [κ.symm_apply_apply]

theorem chartRead_inclusion (m : ℂˣ) :
    chartRead p κ (chartInclusion p κ (Additive.ofMul m)) = m := by
  change chartRead p κ (κ.symm (Additive.ofMul m)).val = m
  rw [chartRead,dif_pos (κ.symm (Additive.ofMul m)).property]
  simp only [Subtype.coe_eta,κ.apply_symm_apply,Additive.toMul_ofMul]

#print axioms chartRead_inclusion
end Q484.HeightFull
