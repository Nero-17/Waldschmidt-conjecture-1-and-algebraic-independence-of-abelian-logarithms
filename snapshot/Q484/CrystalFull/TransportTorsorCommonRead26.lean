import Q484.CrystalFull.TransportTorsorCommonChoice26
import Q484.CrystalFull.TransportTorsorVerticalGood25

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine Q484.CrystalFull
set_option maxHeartbeats 3500000

theorem transport_torsor_common_read25
    {O₁ O₂ k K₁ K₂ : Type*}
    [CommRing O₁] [CommRing O₂] [Field k] [Field K₁] [Field K₂]
    [DecidableEq k] [DecidableEq K₁] [DecidableEq K₂]
    [Infinite k] [IsAlgClosed k]
    {D U₁ U₂ : WeierstrassCurve k}
    [D.IsElliptic] [U₁.IsElliptic] [U₂.IsElliptic]
    [DecidableEq D.toAffine.FunctionField]
    [DecidableEq U₁.toAffine.FunctionField]
    [DecidableEq U₂.toAffine.FunctionField]
    {E₁ : WeierstrassCurve K₁} {E₂ : WeierstrassCurve K₂}
    [E₁.IsElliptic] [E₂.IsElliptic]
    (ρ₁ : O₁ →+* k) (ρ₂ : O₂ →+* k)
    (A : TraceAtlas D.toAffine)
    (β₁ : D.toAffine.Point →+ U₁.toAffine.Point) [Finite β₁.ker]
    (β₂ : D.toAffine.Point →+ U₂.toAffine.Point) [Finite β₂.ker]
    (p₁ : U₁.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (p₂ : U₂.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (hp₁ : tracePullEval A β₁ p₁)
    (hp₂ : tracePullEval A β₂ p₂)
    (num₁ den₁ : Bool → MvPolynomial Bool O₁)
    (num₂ den₂ : Bool → MvPolynomial Bool O₂)
    (nz₁ : ∀ b, aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₁ (den₁ b)) ≠ 0)
    (nz₂ : ∀ b, aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₂ (den₂ b)) ≠ 0)
    (form₁ : ∀ b, p₁ (traceFormulaCoords U₁.toAffine b) =
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₁ (num₁ b)) /
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₁ (den₁ b)))
    (form₂ : ∀ b, p₂ (traceFormulaCoords U₂.toAffine b) =
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₂ (num₂ b)) /
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₂ (den₂ b)))
    (red₁ : E₁.toAffine.Point →+ D.toAffine.Point)
    (red₂ : E₂.toAffine.Point →+ D.toAffine.Point)
    (sur₁ : Function.Surjective red₁) (sur₂ : Function.Surjective red₂) :
    ∃ (q : D.toAffine.Point) (Q₁ : E₁.toAffine.Point) (Q₂ : E₂.toAffine.Point),
      red₁ Q₁ = q ∧ red₂ Q₂ = q ∧ q ≠ 0 ∧ Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ β₁ q ≠ 0 ∧ β₂ q ≠ 0 ∧
      affineCoords U₁.toAffine (β₁ q) true ≠ affineCoords U₁.toAffine (-β₁ q) true ∧
      affineCoords U₂.toAffine (β₂ q) true ≠ affineCoords U₂.toAffine (-β₂ q) true ∧
      (∀ b, eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (den₁ b)) ≠ 0) ∧
      (∀ b, eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (den₂ b)) ≠ 0) ∧
      (∀ b, affineCoords U₁.toAffine (β₁ q) b =
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (num₁ b)) /
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (den₁ b))) ∧
      (∀ b, affineCoords U₂.toAffine (β₂ q) b =
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (num₂ b)) /
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (den₂ b))) := by
  letI := infinite_affine_points D.toAffine
  have h₁ := transport_torsor_vertical_good25 ρ₁ A β₁ p₁ hp₁ num₁ den₁ nz₁ form₁
  have g₁ := h₁.and ((trace_kernel_cofinite β₁).eventually (transport_vertical_distinct U₁))
  have h₂ := transport_torsor_vertical_good25 ρ₂ A β₂ p₂ hp₂ num₂ den₂ nz₂ form₂
  have g₂ := h₂.and ((trace_kernel_cofinite β₂).eventually (transport_vertical_distinct U₂))
  obtain ⟨q,Q₁,Q₂,e₁,e₂,⟨f₁,hq,hb₁,n₁⟩,⟨f₂,_,hb₂,n₂⟩,d₁,d₂⟩ :=
    transport_torsor_common_lift25
      (fun q : D.toAffine.Point => (∀ b, affineCoords U₁.toAffine (β₁ q) b =
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (num₁ b)) /
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (den₁ b))) ∧
        q ≠ 0 ∧ β₁ q ≠ 0 ∧ affineCoords U₁.toAffine (β₁ q) true ≠ affineCoords U₁.toAffine (-β₁ q) true)
      (fun q : D.toAffine.Point => (∀ b, affineCoords U₂.toAffine (β₂ q) b =
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (num₂ b)) /
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (den₂ b))) ∧
        q ≠ 0 ∧ β₂ q ≠ 0 ∧ affineCoords U₂.toAffine (β₂ q) true ≠ affineCoords U₂.toAffine (-β₂ q) true)
      (fun q b => eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (den₁ b)))
      (fun q b => eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (den₂ b)))
      red₁ red₂
      (g₁.mono fun _ h => ⟨⟨h.1.1.2,h.1.2.1,h.1.2.2,h.2.2.1⟩,h.1.1.1⟩)
      (g₂.mono fun _ h => ⟨⟨h.1.1.2,h.1.2.1,h.1.2.2,h.2.2.1⟩,h.1.1.1⟩)
      (Eventually.of_forall fun q => sur₁ q) (Eventually.of_forall fun q => sur₂ q)
  refine ⟨q,Q₁,Q₂,e₁,e₂,hq,?_,?_,hb₁,hb₂,n₁,n₂,d₁,d₂,f₁,f₂⟩
  · intro h
    exact hq (by rw [← e₁,h,map_zero])
  · intro h
    exact hq (by rw [← e₂,h,map_zero])

#print axioms transport_torsor_common_read25
end Q484.Crystal
