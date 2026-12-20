import Q484.HeightFull.VectorChordReadScalar
import Q484.AddSection.Vector

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (σ : K →+* ℂ) (c : Fin E.degree → K)

noncomputable def vectorPairMap : ℂ →+ E.ambientPoints ℂ :=
  (E.ambientKernel ℂ).comp
    { toFun := fun b k => σ (c k) * b
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _ }

theorem vectorPairScale (deg : E.degree = 1) (hc : c ≠ 0) :
    let i := vectorPairMap E σ c
    Function.Injective i ∧
    (∀ b, E.project _ (i b) = 0) ∧
    (∀ x : E.ambientPoints ℂ, E.project _ x = 0 → ∃ b, i b = x) ∧
    ∃ d : Fin E.degree, σ (c d) ≠ 0 ∧
      (∀ b, i b = E.ambientKernel ℂ (fun _ => σ (c d)*b)) ∧
      ∀ T : E.ambientPoints ℂ → ℂ, (∀ x, E.project _ x = 0 → i (T x) = x) →
        ∀ x, T (E.ambientKernel ℂ x) = (σ (c d))⁻¹ * x d := by
  intro i
  obtain ⟨d,hd⟩ := Function.ne_iff.mp hc
  have hn : σ (c d) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hd
  have uniq (k : Fin E.degree) : k = d := by
    apply Fin.ext
    omega
  have scale (b : ℂ) : i b = E.ambientKernel ℂ (fun _ => σ (c d)*b) := by
    change E.ambientKernel ℂ (fun k => σ (c k)*b) = _
    exact congrArg (E.ambientKernel ℂ) (funext fun k => by rw [uniq k])
  refine ⟨?_,?_,?_,d,hn,scale,fun T read => vectorChordReadScaled E deg i T _ hn scale read d⟩
  · intro a b h
    rw [scale,scale] at h
    exact mul_left_cancel₀ hn (congrFun (ambientKernel_injective E h) d)
  · intro b
    rw [scale]
    apply (E.exactness _ _).mpr
    exact ⟨fun _ => (Scheme.ΓSpecIso (.of ℂ)).inv (σ (c d)*b),rfl⟩
  · intro x hx
    obtain ⟨v,rfl⟩ := E.project_ker_le_ambientKernel ℂ (show x ∈ (E.project _).ker from hx)
    refine ⟨(σ (c d))⁻¹ * v d,?_⟩
    rw [scale,mul_inv_cancel_left₀ hn]
    exact congrArg (E.ambientKernel ℂ) (funext fun k => congrArg v (uniq k).symm)

#print axioms vectorPairScale
end Q484.HeightFull
