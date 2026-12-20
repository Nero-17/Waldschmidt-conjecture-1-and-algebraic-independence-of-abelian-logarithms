import Q484.HeightFull.MarkedOrbitOutcome
namespace Q484.Height
open Filter Q484.Scales Q484.Upper
open scoped Classical

theorem rankStopActualAux {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (r : ℕ) :
    ∀ᶠ t in atTop, NeZero (seq t ^ (2*r)) ∧ Nonempty (Fin ⌈X (seq t)^3⌉₊) := by
  filter_upwards [scale.m_top.eventually (eventually_gt_atTop 1)] with t ht
  have hx : 0 < X (seq t) := by
    unfold X Real.logb
    exact div_pos (Real.log_pos (by exact_mod_cast ht)) (Real.log_pos (by norm_num))
  exact ⟨⟨pow_ne_zero _ (by omega)⟩, ⟨⟨0,Nat.ceil_pos.mpr (pow_pos hx 3)⟩⟩⟩

theorem rankStopActualAux_apply {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (F : IntermediateField L K) [FiniteDimensional L F] [Normal L F]
    {m r : ℕ} (aux : NeZero (m^(2*r)) ∧ Nonempty (Fin ⌈X m^3⌉₊))
    {goal : Prop}
    (use : ∀ [NumberField F] [IsScalarTower ℚ L F] [IsGalois L F]
      [Fintype (F ≃ₐ[L] F)] [NeZero (m^(2*r))] [Nonempty (Fin ⌈X m^3⌉₊)], goal) : goal := by
  letI : NumberField F := towerNumberField L F
  letI : IsGalois L F := towerGalois L F
  exact @use _ (by infer_instance) (towerGalois L F) (Fintype.ofFinite _) aux.1 aux.2

#print axioms rankStopActualAux
#print axioms rankStopActualAux_apply
end Q484.Height
