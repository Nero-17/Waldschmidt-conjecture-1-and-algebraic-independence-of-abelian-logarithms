import Q484.CrystalFull.TransportTorsorVerticalChoice25
import Q484.CrystalFull.LiftIntegral

namespace Q484.Crystal
open Q484.CrystalFull Filter WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

theorem transport_torsor_vertical_point25 {O k K : Type*} [CommRing O] [Field k] [Field K]
    [Algebra O K] [DecidableEq k] [DecidableEq K] [Infinite k] [IsAlgClosed k]
    {D U : WeierstrassCurve k} [D.IsElliptic] [U.IsElliptic]
    {E T : WeierstrassCurve K} [E.IsElliptic] [T.IsElliptic]
    (ρ : O →+* k) (β : D.toAffine.Point →+ U.toAffine.Point)
    (good : D.toAffine.Point → Prop)
    (hg : ∀ᶠ q in cofinite, good q ∧ q ≠ 0 ∧ β q ≠ 0)
    (φ : E.toAffine.Point →+ T.toAffine.Point)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (red' : T.toAffine.Point →+ U.toAffine.Point)
    (surj : Function.Surjective red) (compat : ∀ z, red' (φ z) = β (red z))
    (ar : affineReduction (algebraMap O K) ρ E.toAffine D.toAffine red)
    (ar' : affineReduction (algebraMap O K) ρ T.toAffine U.toAffine red') :
    ∃ Q q, red Q = q ∧ red' (-φ Q) = -β q ∧ Q ≠ 0 ∧ -φ Q ≠ 0 ∧
      q ≠ 0 ∧ β q ≠ 0 ∧
      affineCoords U.toAffine (β q) true ≠ affineCoords U.toAffine (-β q) true ∧ good q ∧
      (∀ b, ∃ d : O, algebraMap O K d = affineCoords E.toAffine Q b ∧
        ρ d = affineCoords D.toAffine q b) ∧
      (∀ b : Bool, ∃ d : O, algebraMap O K d = affineCoords T.toAffine (-φ Q) b ∧
        ρ d = if b then affineCoords U.toAffine (-β q) true
          else affineCoords U.toAffine (β q) false) := by
  obtain ⟨Q,q,hQ,hu,hz,ht,hq,hβ,hn,hgq⟩ :=
    transport_torsor_vertical_choice25 β good hg φ red red' surj compat
  obtain ⟨x,hx,rx⟩ := ar.1 Q (show red Q ≠ 0 by rw [hQ]; exact hq)
  obtain ⟨y,hy,ry⟩ := ar'.1 (-φ Q) (show red' (-φ Q) ≠ 0 by
    rw [hu]
    exact neg_ne_zero.mpr hβ)
  rw [hQ] at rx
  rw [hu] at ry
  refine ⟨Q,q,hQ,hu,hz,ht,hq,hβ,hn,hgq,?_,?_⟩
  · intro b
    exact ⟨x b,(congrFun hx b).symm,(congrFun rx b).symm⟩
  · intro b
    refine ⟨y b,(congrFun hy b).symm,(congrFun ry b).symm.trans ?_⟩
    cases b with
    | false => cases β q <;> rfl
    | true => rfl

#print axioms transport_torsor_vertical_point25
end Q484.Crystal
