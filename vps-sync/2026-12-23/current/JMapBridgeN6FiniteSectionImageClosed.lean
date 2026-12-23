import JMapBridgeN6LpEnergyRepresentative
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Q484.PackSeven
open MeasureTheory Filter

/- N6Kodaira, weak remainder in the core block of N6BlockChartJet.
Use this closed set with the same μ, Jlp and value as the correction and
sampling maps in N6DirectCorrectionJet. The parent supplies the actual
finite-dimensional section space and proves representation of the
approximating closed sections coming from N6WeakLaplacianCorrection.
No integrability hypothesis on all sections is required. -/
theorem n6FiniteSectionImageClosed {X U Sec : Type*} [MeasurableSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup Sec] [Module ℝ Sec] [FiniteDimensional ℝ Sec]
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ) (value : Sec →ₗ[ℝ] (X → ℂ)) :
    IsClosed {u : U | ∃ s : Sec, n6LpRep Jlp u (value s)} := by
  let G : Submodule ℝ (Sec × U) :=
    { carrier := {z | value z.1 =ᵐ[μ] (Jlp z.2 : X → ℂ)}
      zero_mem' := by
        change value 0 =ᵐ[μ] (Jlp 0 : X → ℂ)
        rw [map_zero,map_zero]
        exact (Lp.coeFn_zero ℂ 2 μ).symm
      add_mem' := by
        intro x y hx hy
        change value x.1 =ᵐ[μ] (Jlp x.2 : X → ℂ) at hx
        change value y.1 =ᵐ[μ] (Jlp y.2 : X → ℂ) at hy
        change value (x.1 + y.1) =ᵐ[μ] (Jlp (x.2 + y.2) : X → ℂ)
        rw [map_add,map_add]
        filter_upwards [hx,hy,Lp.coeFn_add (Jlp x.2) (Jlp y.2)] with t h₁ h₂ ht
        exact (congrArg₂ (fun a b : ℂ => a+b) h₁ h₂).trans ht.symm
      smul_mem' := by
        intro c x hx
        change value x.1 =ᵐ[μ] (Jlp x.2 : X → ℂ) at hx
        change value (c • x.1) =ᵐ[μ] (Jlp (c • x.2) : X → ℂ)
        rw [map_smul,map_smul]
        filter_upwards [hx,Lp.coeFn_smul c (Jlp x.2)] with t h ht
        exact (congrArg (fun a : ℂ => c • a) h).trans ht.symm }
  let fst : G →ₗ[ℝ] Sec := (LinearMap.fst ℝ Sec U).comp G.subtype
  let snd : G →ₗ[ℝ] U := (LinearMap.snd ℝ Sec U).comp G.subtype
  have rep (z : G) : value (fst z) =ᵐ[μ] (Jlp (snd z) : X → ℂ) := z.property
  have inj : Function.Injective fst := by
    intro x y h
    have ex := rep x
    rw [h] at ex
    have e : snd x = snd y := Jlp.injective (Lp.ext (ex.symm.trans (rep y)))
    exact Subtype.ext (Prod.ext h e)
  letI : FiniteDimensional ℝ G := FiniteDimensional.of_injective fst inj
  have image : {u : U | ∃ s : Sec, n6LpRep Jlp u (value s)} =
      (LinearMap.range snd : Set U) := by
    ext u
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨⟨(s,u),hs.2⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨fst z, (memLp_congr_ae (rep z)).mpr (Lp.memLp _), rep z⟩
  rw [image]
  exact (LinearMap.range snd).isClosed_of_finiteDimensional

#print axioms n6FiniteSectionImageClosed
end Q484.PackSeven
