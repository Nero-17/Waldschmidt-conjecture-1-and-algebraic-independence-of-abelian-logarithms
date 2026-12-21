import Q484.CrystalFull.TransportTorsorCommonRead26
import Q484.CrystalFull.TransportTorsorVerticalLift25
import Q484.CrystalFull.TransportTorsorVerticalPoint25
namespace Q484.Crystal
open MvPolynomial WeierstrassCurve.Affine Q484.CrystalFull
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency true

theorem transport_torsor_fixed_coordinates26 {O K k : Type*} [CommRing O] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] [Algebra O K]
    {E T : WeierstrassCurve K} [E.IsElliptic] [T.IsElliptic]
    {D U : WeierstrassCurve k} [D.IsElliptic] [U.IsElliptic]
    (ρ : O →+* k)
    (φ : E.toAffine.Point →+ T.toAffine.Point) (β : D.toAffine.Point →+ U.toAffine.Point)
    (red : E.toAffine.Point →+ D.toAffine.Point) (red' : T.toAffine.Point →+ U.toAffine.Point)
    (compat : ∀ z, red' (φ z) = β (red z))
    (ar : affineReduction (algebraMap O K) ρ E.toAffine D.toAffine red)
    (ar' : affineReduction (algebraMap O K) ρ T.toAffine U.toAffine red')
    (Q : E.toAffine.Point) (q : D.toAffine.Point) (eq : red Q = q)
    (hq : q ≠ 0) (hb : β q ≠ 0) :
    red' (-φ Q) = -β q ∧ -φ Q ≠ 0 ∧
    (∀ b, ∃ d : O, algebraMap O K d = affineCoords E.toAffine Q b ∧
      ρ d = affineCoords D.toAffine q b) ∧
    (∀ b : Bool, ∃ d : O, algebraMap O K d = affineCoords T.toAffine (-φ Q) b ∧
      ρ d = if b then affineCoords U.toAffine (-β q) true else affineCoords U.toAffine (β q) false) := by
  have hu : red' (-φ Q) = -β q := by rw [map_neg,compat,eq]
  have hn : red' (-φ Q) ≠ 0 := by rw [hu]; exact neg_ne_zero.mpr hb
  obtain ⟨x,hx,rx⟩ := ar.1 Q (show red Q ≠ 0 by rw [eq]; exact hq)
  obtain ⟨y,hy,ry⟩ := ar'.1 (-φ Q) hn
  rw [eq] at rx
  rw [hu] at ry
  refine ⟨hu,fun h => hn (by rw [h,map_zero]),?_,?_⟩
  · intro b
    exact ⟨x b,(congrFun hx b).symm,(congrFun rx b).symm⟩
  · intro b
    refine ⟨y b,(congrFun hy b).symm,(congrFun ry b).symm.trans ?_⟩
    cases b with
    | false => cases β q <;> rfl
    | true => rfl

theorem transport_torsor_common_coordinates26
    {O₁ O₂ k K₁ K₂ : Type*} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
    {D : WeierstrassCurve k} [D.IsElliptic] [DecidableEq D.toAffine.FunctionField]
    (A : TraceAtlas D.toAffine)
    [CommRing O₁] [Field K₁] [DecidableEq K₁] [Infinite K₁] [IsAlgClosed K₁] [Algebra O₁ K₁]
    {E₁ T₁ : WeierstrassCurve K₁} [E₁.IsElliptic] [T₁.IsElliptic]
    {U₁ : WeierstrassCurve k} [U₁.IsElliptic] [DecidableEq U₁.toAffine.FunctionField]
    [DecidableEq E₁.toAffine.FunctionField] [DecidableEq T₁.toAffine.FunctionField]
    [Algebra O₁ E₁.toAffine.FunctionField]
    (ρ₁ : O₁ →+* k)
    (β₁ : D.toAffine.Point →+ U₁.toAffine.Point) [Finite β₁.ker]
    (p₁ : U₁.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (hp₁ : tracePullEval A β₁ p₁) (num₁ den₁ : Bool → MvPolynomial Bool O₁)
    (nz₁ : ∀ b, aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₁ (den₁ b)) ≠ 0)
    (form₁ : ∀ b, p₁ (traceFormulaCoords U₁.toAffine b) =
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₁ (num₁ b)) /
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₁ (den₁ b)))
    (φ₁ : E₁.toAffine.Point →+ T₁.toAffine.Point) [Finite φ₁.ker]
    (red₁ : E₁.toAffine.Point →+ D.toAffine.Point) (sur₁ : Function.Surjective red₁)
    (r₁ : T₁.toAffine.Point →+ U₁.toAffine.Point)
    (compat₁ : ∀ z, r₁ (φ₁ z) = β₁ (red₁ z))
    (ar₁ : affineReduction (algebraMap O₁ K₁) ρ₁ E₁.toAffine D.toAffine red₁)
    (atg₁ : affineReduction (algebraMap O₁ K₁) ρ₁ T₁.toAffine U₁.toAffine r₁)
    (tower₁ : ∀ d, algebraMap O₁ E₁.toAffine.FunctionField d =
      algebraMap K₁ E₁.toAffine.FunctionField (algebraMap O₁ K₁ d))
    (A₁ : TraceAtlas E₁.toAffine) (B₁ : TraceAtlas T₁.toAffine)
    (pull₁ : T₁.toAffine.FunctionField →ₐ[K₁] E₁.toAffine.FunctionField)
    (ev₁ : tracePullEval A₁ φ₁ pull₁) (c₁ : K₁)
    (formula₁ : ∀ b, pull₁ (traceFormulaCoords T₁.toAffine b) =
      aeval (traceFormulaCoords E₁.toAffine) (MvPolynomial.map (algebraMap O₁ K₁) (num₁ b)) /
      aeval (traceFormulaCoords E₁.toAffine) (MvPolynomial.map (algebraMap O₁ K₁) (den₁ b)))
    [CommRing O₂] [Field K₂] [DecidableEq K₂] [Infinite K₂] [IsAlgClosed K₂] [Algebra O₂ K₂]
    {E₂ T₂ : WeierstrassCurve K₂} [E₂.IsElliptic] [T₂.IsElliptic]
    {U₂ : WeierstrassCurve k} [U₂.IsElliptic] [DecidableEq U₂.toAffine.FunctionField]
    [DecidableEq E₂.toAffine.FunctionField] [DecidableEq T₂.toAffine.FunctionField]
    [Algebra O₂ E₂.toAffine.FunctionField]
    (ρ₂ : O₂ →+* k)
    (β₂ : D.toAffine.Point →+ U₂.toAffine.Point) [Finite β₂.ker]
    (p₂ : U₂.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (hp₂ : tracePullEval A β₂ p₂) (num₂ den₂ : Bool → MvPolynomial Bool O₂)
    (nz₂ : ∀ b, aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₂ (den₂ b)) ≠ 0)
    (form₂ : ∀ b, p₂ (traceFormulaCoords U₂.toAffine b) =
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₂ (num₂ b)) /
      aeval (traceFormulaCoords D.toAffine) (MvPolynomial.map ρ₂ (den₂ b)))
    (φ₂ : E₂.toAffine.Point →+ T₂.toAffine.Point) [Finite φ₂.ker]
    (red₂ : E₂.toAffine.Point →+ D.toAffine.Point) (sur₂ : Function.Surjective red₂)
    (r₂ : T₂.toAffine.Point →+ U₂.toAffine.Point)
    (compat₂ : ∀ z, r₂ (φ₂ z) = β₂ (red₂ z))
    (ar₂ : affineReduction (algebraMap O₂ K₂) ρ₂ E₂.toAffine D.toAffine red₂)
    (atg₂ : affineReduction (algebraMap O₂ K₂) ρ₂ T₂.toAffine U₂.toAffine r₂)
    (tower₂ : ∀ d, algebraMap O₂ E₂.toAffine.FunctionField d =
      algebraMap K₂ E₂.toAffine.FunctionField (algebraMap O₂ K₂ d))
    (A₂ : TraceAtlas E₂.toAffine) (B₂ : TraceAtlas T₂.toAffine)
    (pull₂ : T₂.toAffine.FunctionField →ₐ[K₂] E₂.toAffine.FunctionField)
    (ev₂ : tracePullEval A₂ φ₂ pull₂) (c₂ : K₂)
    (formula₂ : ∀ b, pull₂ (traceFormulaCoords T₂.toAffine b) =
      aeval (traceFormulaCoords E₂.toAffine) (MvPolynomial.map (algebraMap O₂ K₂) (num₂ b)) /
      aeval (traceFormulaCoords E₂.toAffine) (MvPolynomial.map (algebraMap O₂ K₂) (den₂ b))) :
    ∃ (q : D.toAffine.Point) (Q₁ : E₁.toAffine.Point) (Q₂ : E₂.toAffine.Point),
      red₁ Q₁ = q ∧ red₂ Q₂ = q ∧ q ≠ 0 ∧ Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧
      β₁ q ≠ 0 ∧ r₁ (-φ₁ Q₁) = -β₁ q ∧ -φ₁ Q₁ ≠ 0 ∧
      affineCoords U₁.toAffine (β₁ q) true ≠ affineCoords U₁.toAffine (-β₁ q) true ∧
      (∀ b, ∃ d : O₁, algebraMap O₁ K₁ d = affineCoords E₁.toAffine Q₁ b ∧
        ρ₁ d = affineCoords D.toAffine q b) ∧
      (∀ b : Bool, ∃ d : O₁, algebraMap O₁ K₁ d = affineCoords T₁.toAffine (-φ₁ Q₁) b ∧
        ρ₁ d = if b then affineCoords U₁.toAffine (-β₁ q) true else affineCoords U₁.toAffine (β₁ q) false) ∧
      (∀ b, eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (den₁ b)) ≠ 0) ∧
      (∀ b, affineCoords U₁.toAffine (β₁ q) b =
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (num₁ b)) /
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₁ (den₁ b))) ∧
      (∀ b, A₁.τ Q₁ (pull₁ (traceFormulaCoords T₁.toAffine b)) =
        aeval (fun j => A₁.τ Q₁ (traceFormulaCoords E₁.toAffine j)) (num₁ b) /
        aeval (fun j => A₁.τ Q₁ (traceFormulaCoords E₁.toAffine j)) (den₁ b)) ∧
      β₂ q ≠ 0 ∧ r₂ (-φ₂ Q₂) = -β₂ q ∧ -φ₂ Q₂ ≠ 0 ∧
      affineCoords U₂.toAffine (β₂ q) true ≠ affineCoords U₂.toAffine (-β₂ q) true ∧
      (∀ b, ∃ d : O₂, algebraMap O₂ K₂ d = affineCoords E₂.toAffine Q₂ b ∧
        ρ₂ d = affineCoords D.toAffine q b) ∧
      (∀ b : Bool, ∃ d : O₂, algebraMap O₂ K₂ d = affineCoords T₂.toAffine (-φ₂ Q₂) b ∧
        ρ₂ d = if b then affineCoords U₂.toAffine (-β₂ q) true else affineCoords U₂.toAffine (β₂ q) false) ∧
      (∀ b, eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (den₂ b)) ≠ 0) ∧
      (∀ b, affineCoords U₂.toAffine (β₂ q) b =
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (num₂ b)) /
        eval (affineCoords D.toAffine q) (MvPolynomial.map ρ₂ (den₂ b))) ∧
      (∀ b, A₂.τ Q₂ (pull₂ (traceFormulaCoords T₂.toAffine b)) =
        aeval (fun j => A₂.τ Q₂ (traceFormulaCoords E₂.toAffine j)) (num₂ b) /
        aeval (fun j => A₂.τ Q₂ (traceFormulaCoords E₂.toAffine j)) (den₂ b)) := by
  obtain ⟨q,Q₁,Q₂,e₁,e₂,hq,hQ₁,hQ₂,hb₁,hb₂,n₁,n₂,d₁,d₂,f₁,f₂⟩ :=
    transport_torsor_common_read25 ρ₁ ρ₂ A β₁ β₂ p₁ p₂ hp₁ hp₂ num₁ den₁ num₂ den₂
      nz₁ nz₂ form₁ form₂ red₁ red₂ sur₁ sur₂
  obtain ⟨u₁,hn₁,src₁,tgt₁⟩ := transport_torsor_fixed_coordinates26
    ρ₁ φ₁ β₁ red₁ r₁ compat₁ ar₁ atg₁ Q₁ q e₁ hq hb₁
  obtain ⟨_,_,_,_,tx₁,ty₁⟩ := transport_torsor_vertical_chords25
    (algebraMap O₁ K₁) tower₁ A₁ B₁ φ₁ pull₁ ev₁ Q₁ hn₁ c₁ num₁ den₁ formula₁
  obtain ⟨u₂,hn₂,src₂,tgt₂⟩ := transport_torsor_fixed_coordinates26
    ρ₂ φ₂ β₂ red₂ r₂ compat₂ ar₂ atg₂ Q₂ q e₂ hq hb₂
  obtain ⟨_,_,_,_,tx₂,ty₂⟩ := transport_torsor_vertical_chords25
    (algebraMap O₂ K₂) tower₂ A₂ B₂ φ₂ pull₂ ev₂ Q₂ hn₂ c₂ num₂ den₂ formula₂
  refine ⟨q,Q₁,Q₂,e₁,e₂,hq,hQ₁,hQ₂,hb₁,u₁,hn₁,n₁,src₁,tgt₁,d₁,f₁,?_,
    hb₂,u₂,hn₂,n₂,src₂,tgt₂,d₂,f₂,?_⟩
  · rintro (_|_)
    · exact tx₁
    · exact ty₁
  · rintro (_|_)
    · exact tx₂
    · exact ty₂

#print axioms transport_torsor_common_coordinates26
end Q484.Crystal
