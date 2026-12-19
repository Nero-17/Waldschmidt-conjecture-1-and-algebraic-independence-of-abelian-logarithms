import Q484.HeightFull.MarkedPhysicalUnits
import Q484.HeightFull.MarkedUnitWeight
namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height.MarkedProjection Q484.Height.SigmaPeriods Real
open scoped Classical
set_option maxHeartbeats 1600000
variable {I L : Type} {K : I → Type} [Field L] [NumberField L]
    [Fintype I] [∀ i, Fintype (K i)]

theorem markedParameterUniform (u t : ∀ i, K i → L) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (W : WeierstrassCurve.Affine L) (i : I) (j : K i)
      (P : (W.baseChange F).Point), markedX P = algebraMap L F (u i j) →
      markedY P = algebraMap L F (t i j) →
      jointEnvelope (fun z => gridParameter W P = z ∨ (gridParameter W P)⁻¹ = z) H := by
  let fixed : (Σ i, K i) × Bool → L := fun p =>
    let x := -2 * u p.1.1 p.1.2 / t p.1.1 p.1.2
    if p.2 then x⁻¹ else x
  obtain ⟨H,hH,ext⟩ := Q484.Height.MarkedUnit.finite_weight fixed (fun _ : Empty => (1:Lˣ))
  refine ⟨H,hH,?_⟩
  intro F _ _ _ W i j P hx hy
  obtain ⟨c,b,hc,hb,cost,_,_,fin,arch⟩ := ext F
  have eq : gridParameter W P = algebraMap L F (-2 * u i j / t i j) := by
    rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat,← hx,← hy]
    cases P <;> rfl
  have inc (z : F) (hz : gridParameter W P = z ∨ (gridParameter W P)⁻¹ = z) :
      ∃ k, algebraMap L F (fixed k) = z := by
    rcases hz with rfl|rfl
    · exact ⟨(⟨i,j⟩,false),eq.symm⟩
    · refine ⟨(⟨i,j⟩,true),?_⟩
      change algebraMap L F ((-2 * u i j / t i j)⁻¹) = _
      rw [map_inv₀,eq]
  refine ⟨c,b,hc,hb,?_,?_,cost⟩
  · intro v z hz
    obtain ⟨k,rfl⟩ := inc z hz
    exact fin v k
  · intro v z hz
    obtain ⟨k,rfl⟩ := inc z hz
    exact arch v k

#print axioms markedParameterUniform
end Q484.HeightFull
