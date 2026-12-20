import Q484.CrystalFull.TransportTorsorVerticalPoint25
import Q484.CrystalFull.TransportTorsorVerticalLift25

namespace Q484.Crystal
open Filter Q484.CrystalFull WeierstrassCurve.Affine MvPolynomial
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

theorem transport_torsor_vertical_selected25 {O K k : Type*} [CommRing O] [IsDomain O]
    [Field K] [DecidableEq K] [Infinite K] [IsAlgClosed K] [Field k] [IsAlgClosed k]
    [Algebra O K] [IsFractionRing O K]
    {E T : WeierstrassCurve K} [E.IsElliptic] [T.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq T.toAffine.FunctionField]
    [Algebra O E.toAffine.FunctionField]
    (tower : ∀ d : O, algebraMap O E.toAffine.FunctionField d =
      algebraMap K E.toAffine.FunctionField (algebraMap O K d))
    (A : TraceAtlas E.toAffine) (B : TraceAtlas T.toAffine)
    (φ : E.toAffine.Point →+ T.toAffine.Point) [Finite φ.ker]
    (pull : T.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A φ pull)
    (num den : Bool → MvPolynomial Bool O)
    (formula : ∀ b, pull (traceFormulaCoords T.toAffine b) =
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map (algebraMap O K) (num b)) /
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map (algebraMap O K) (den b)))
    (ρ : O →+* k) (sur : Function.Surjective ρ)
    (rank : ∀ d : O, d ≠ 0 → ∀ e : O, ρ e = 0 → ∃ h : ℕ, d ∣ e^h)
    (W V : WeierstrassCurve O) (he : W.map (algebraMap O K) = E)
    (ht : V.map (algebraMap O K) = T)
    (c l : O) [DecidableEq k] [Infinite k]
    {D U : WeierstrassCurve k} [D.IsElliptic] [U.IsElliptic]
    (β : D.toAffine.Point →+ U.toAffine.Point)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (red' : T.toAffine.Point →+ U.toAffine.Point)
    (surj : Function.Surjective red) (compat : ∀ z, red' (φ z) = β (red z))
    (ar : affineReduction (algebraMap O K) ρ E.toAffine D.toAffine red)
    (ar' : affineReduction (algebraMap O K) ρ T.toAffine U.toAffine red')
    (hg : ∀ᶠ q in cofinite,
      ((∀ b, eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)) ≠ 0) ∧
       (∀ b, affineCoords U.toAffine (β q) b =
         eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (num b)) /
         eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)))) ∧
      q ≠ 0 ∧ β q ≠ 0) :
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap O E.toAffine.FunctionField c
    let p := pull (traceGenericX T.toAffine)
    let q := pull (traceGenericY T.toAffine) - algebraMap O E.toAffine.FunctionField l
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set E.toAffine.FunctionField)
    let L := Algebra.adjoin K ({x/y,y⁻¹} : Set E.toAffine.FunctionField)
    (∃ v : L, (1+v.val*y⁻¹)*(p/q) ∈ L ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ L) →
    ∃ v : S, (1+v.val*y⁻¹)*(p/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S := by
  let good : D.toAffine.Point → Prop := fun q =>
    (∀ b, eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)) ≠ 0) ∧
    (∀ b, affineCoords U.toAffine (β q) b =
      eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (num b)) /
      eval (affineCoords D.toAffine q) (MvPolynomial.map ρ (den b)))
  obtain ⟨Q,q,_,_,_,hq,_,_,distinct,ok,src,tgt⟩ :=
    transport_torsor_vertical_point25 ρ β good hg φ red red' surj compat ar ar'
  exact transport_torsor_vertical_lift25 tower A B φ pull hp Q hq num den formula
    ρ sur rank W V he ht c l (affineCoords D.toAffine q)
    (affineCoords U.toAffine (β q) false) (affineCoords U.toAffine (β q) true)
    (affineCoords U.toAffine (-β q) true) distinct ok.1 (ok.2 false) (ok.2 true) src tgt

#print axioms transport_torsor_vertical_selected25
end Q484.Crystal
