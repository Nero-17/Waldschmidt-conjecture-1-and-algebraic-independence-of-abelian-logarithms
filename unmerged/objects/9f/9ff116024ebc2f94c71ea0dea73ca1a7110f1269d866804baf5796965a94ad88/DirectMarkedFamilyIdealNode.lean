import Q484.SignedFull.MarkedFamilyIdealNode

namespace Q484.HeightGrid.Direct
open NumberField Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Q484.Smooth
open scoped NumberField
theorem cm_direct_ideal_node {F I J : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (D : MvPolynomial (MarkParam I J) F)
    (G : Ideal (𝓞 F)) (h : ∀ d, IdealClears G (D.coeff d))
    {L : ℕ} (x : MarkParam I J → Fin L) :
    IdealClears G (eval (fun k => gridNode F (x k)) (rename id D)) := by
  rw [rename_id,AlgHom.id_apply,MvPolynomial.eval_eq']
  refine IdealClears.sum fun d _ => ?_
  intro a ha
  obtain ⟨b,hb⟩ := h d a ha
  refine ⟨b * ∏ i, ((x i).val : 𝓞 F) ^ d i, ?_⟩
  rw [← mul_assoc,hb,map_mul,map_prod]
  simp [gridNode]
end Q484.HeightGrid.Direct
