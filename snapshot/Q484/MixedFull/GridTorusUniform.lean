import Q484.MixedFull.GridTorusEnvelope
import Q484.PositiveSection.ZeroJetBaseChange

open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry Q484.General Q484.Readout Q484.QuantTheta Q484.Local Q484.PositiveSection
open MvPolynomial
set_option maxHeartbeats 2000000

theorem gridTorusUniform {K T : Type} [Field K] [NumberField K] [Fintype T]
    {A : AbelianVariety K} {E : VectorExtension A} (R : E.points × Additive (T → Kˣ)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      {n N : ℕ} [NeZero N] (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (Q : vectorPoints E T F), N • Q = vectorMarked E T R →
      jointEnvelope (K := F) (fun z => ∃ x i,
        (gridTorus label Q x i : F) = z ∨ (gridTorus label Q x i : F)⁻¹ = z) H := by
  let W : Fin 2 → T → MvPolynomial T K := fun j i =>
    C (if j = 0 then (R.2.toMul i : K) else (R.2.toMul i : K)⁻¹)
  obtain ⟨H,hH,env⟩ := zeroJetBaseChange W
  refine ⟨H,hH,?_⟩
  intro F _ _ _ n N _ label Q hQ
  apply gridTorusEnvelope label Q R hQ
  refine (env F).mono ?_ le_rfl
  rintro _ ⟨i,hi|hi⟩ <;> subst_vars
  · refine ⟨0,i,0,?_⟩
    change _ = algebraMap K F (R.2.toMul i : K)
    simp [W]
  · refine ⟨1,i,0,?_⟩
    change _ = (algebraMap K F (R.2.toMul i : K))⁻¹
    simp [W]

#print axioms gridTorusUniform
end Q484.Mixed
