import Q484.CrystalFull.LiftShortActionsIntegral
namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve
variable {K : Type*} [Field K] [CharZero K]
    (O : ValuationSubring K) {F M : IntermediateField ℚ K}
set_option maxHeartbeats 1200000
theorem transport_line_diagonal (le : F ≤ M) (v : VariableChange (integralPart O.toSubring F)) :
    let j := (integralPart O.toSubring F).subtype
    let w := (v.map j).map (algebraMap O K)
    ∃ d : (Matrix (Fin 2) (Fin 2) M)ˣ,
      d.val.map M.val = !![(w.u:K),0;0,(↑w.u⁻¹:K)] ∧
      d.inv.map M.val = !![(↑w.u⁻¹:K),0;0,(w.u:K)] := by
  intro j w
  let i : (integralPart O.toSubring F) →+* M :=
    (O.toSubring.subtype.comp j).codRestrict M.toSubring (fun x => le x.property)
  let a : Mˣ := Units.map i.toMonoidHom v.u
  let d : (Matrix (Fin 2) (Fin 2) M)ˣ :=
    ⟨!![(a:M),0;0,(↑a⁻¹:M)],!![(↑a⁻¹:M),0;0,(a:M)],by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply,Fin.sum_univ_two],by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply,Fin.sum_univ_two]⟩
  refine ⟨d,?_,?_⟩ <;> ext k l <;> fin_cases k <;> fin_cases l <;> rfl

theorem transport_line_diagonal_conj (le : F ≤ M) (v : VariableChange (integralPart O.toSubring F))
    (Q : (Matrix (Fin 2) (Fin 2) M)ˣ) :
    let j := (integralPart O.toSubring F).subtype
    let w := (v.map j).map (algebraMap O K)
    ∃ d : (Matrix (Fin 2) (Fin 2) M)ˣ,
      (d * Q * d⁻¹).val.map M.val =
        !![(w.u:K),0;0,(↑w.u⁻¹:K)] * Q.val.map M.val * !![(↑w.u⁻¹:K),0;0,(w.u:K)] := by
  obtain ⟨d,h,h'⟩ := transport_line_diagonal O le v
  refine ⟨d,?_⟩
  rw [Units.val_mul,Units.val_mul,Matrix.map_mul,Matrix.map_mul,h]
  change _ * d.inv.map M.val = _
  rw [h']
#print axioms transport_line_diagonal_conj
end Q484.Crystal

