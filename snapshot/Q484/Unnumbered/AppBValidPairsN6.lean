import Q484.Unnumbered.AppBMachineN6

namespace Q484.Unnumbered
open scoped Classical
noncomputable section

/-- The external selector and descriptor are retained, even when two pairs
give identical messages. The selector is local to the exterior sum. -/
structure ValidPairsN6 {n d : ℕ} (P : ControllerPlan n d) where
  Selector : Type
  Descriptor : Type
  finiteSelector : Fintype Selector
  finiteDescriptor : Fintype Descriptor
  accepted : Selector → Descriptor → Prop
  old : Selector → ℤ
  shift : Descriptor → ℤ
  requested : P.V → ℤ
  weight : P.V → ℤ
  weight_eq : ∀ v, weight v = P.exponent v
  pins : ∀ v : P.V, Selector → Descriptor → Fin (P.rows v).slots → Bool
  identify : ∀ v : P.V, {q : Selector × Descriptor //
    accepted q.1 q.2 ∧ old q.1 + shift q.2 = requested v} ≃ P.Pair v
  preserve : ∀ (v : P.V) (q : {q : Selector × Descriptor //
    accepted q.1 q.2 ∧ old q.1 + shift q.2 = requested v}),
    pins v q.val.1 q.val.2 = (P.rows v).tape (identify v q)
  main : ∀ v : P.V, (Fin (P.rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ
  network_eq : ∀ (v : P.V) (q : P.Pair v) (b : Fin (P.rows v).slots → Bool),
    main v b = P.network v q b b

attribute [instance] ValidPairsN6.finiteSelector ValidPairsN6.finiteDescriptor

namespace ValidPairsN6
variable {n d : ℕ} {P : ControllerPlan n d} (D : ValidPairsN6 P)

def exterior : Matrix (Fin d) (Fin d) ℝ :=
  ∑ v : P.V, (2 : ℝ) ^ D.weight v •
    ∑ q : {q : D.Selector × D.Descriptor //
      D.accepted q.1 q.2 ∧ D.old q.1 + D.shift q.2 = D.requested v},
      D.main v (D.pins v q.val.1 q.val.2)

theorem terms : D.exterior = ∑ v, ∑ q, P.term v q := by
  unfold exterior
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [D.weight_eq v, Finset.smul_sum, ← Equiv.sum_comp (D.identify v) (P.term v)]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [D.preserve v q, D.network_eq v (D.identify v q)]
  rfl

theorem self (code : List Bool) (Z F : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℝ)
    (execute : Z (controllerPadN6 code) =
      ∑ s, P.output (controllerCopyN6 (controllerPadN6 code) n) s)
    (compressed : F (controllerPadN6 code) = D.exterior) :
    ∃ w : Fin n → Bool, ∃ plan : ControllerPlan n d,
      Z w = ∑ s, plan.output w s ∧ F w = ∑ v, ∑ q, plan.term v q := by
  refine ⟨controllerPadN6 code,P,?_,compressed.trans D.terms⟩
  simpa only [controllerCopyN6_done] using execute

end ValidPairsN6
end

#print axioms ValidPairsN6.terms
#print axioms ValidPairsN6.self
end Q484.Unnumbered
