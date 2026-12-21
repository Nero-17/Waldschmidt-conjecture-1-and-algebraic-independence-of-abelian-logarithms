import JActualHeightLiftHomology
import Q484.CrystalFull.TransportIntegralLines
import Q484.CrystalFull.TransportLiftLineMarked
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing WeierstrassCurve
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]

theorem actualIntegralLiftRows (L M : IntermediateField ℚ F)
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic] (ψ : AddMonoid.End Y.toAffine.Point)
    (V : WeierstrassCurve (integralPart O.toSubring L))
    (v : VariableChange (integralPart O.toSubring L))
    (Q d : (Matrix (Fin 2) (Fin 2) M)ˣ) (line : TransportIntegralLine O L M Y ψ V v Q d) :
  let j := (integralPart O.toSubring L).subtype
  let H := V.map j
  let E := H.map (algebraMap O F)
  ∃ (good : V.IsElliptic) (D : WeierstrassCurve (ResidueField O)) (hd : D.IsElliptic),
    ∃ (a : AddMonoid.End E.toAffine.Point)
      (U : Bool × Bool → MvPolynomial Bool (integralPart O.toSubring L))
      (red : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ Y.toAffine.Point),
      H.map (residue O) = D ∧ (v.map j).map (residue O) • D = Y ∧
      represents E (MvPolynomial.map (O.toSubring.subtype.comp j) ∘ U) a ∧
      Function.Surjective red ∧ TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red ∧
      (∀ x, f (red (a x)) = ψ (f (red x))) ∧
      ∃ (_ : DecidableEq E.toAffine.FunctionField) (A : TraceAtlas E.toAffine)
        (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
        (G : Module.End F (transportH1 E)),
        tracePullEval A a u ∧ transportCohomRealizes E E u G ∧
        let T := traceGauge (E.b₂/12) * Q.val.map M.val * traceGauge (-(E.b₂/12))
        ∀ i : Fin 2, G ((traceTransportBasis E.toAffine).equiv
          (if i = 0 then (1,0) else (0,1))) =
          (traceTransportBasis E.toAffine).equiv (T i 0, T i 1) := by
  intro j H E
  obtain ⟨good,D,hd,a,U,red,f,hD,hY,coord,rep,ns,short,surj,res,iter,diag,diagInv⟩ := line
  refine ⟨good,D,hd,a,U,red,f,hD,hY,rep,surj,res,?_,?_⟩
  · intro x
    simpa only [pow_one] using iter 1 x
  · exact actualLiftHomologyRows E a (Q.val.map M.val) short
end Q484.Crystal
