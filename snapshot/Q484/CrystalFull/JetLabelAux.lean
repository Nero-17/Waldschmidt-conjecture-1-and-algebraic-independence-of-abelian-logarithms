import Q484.CrystalFull.JetLabelLocal
import Q484.Crystal.InfPoints

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height

variable {R K k : Type} [CommRing R] [Field K] [DecidableEq K] [Field k] [DecidableEq k]
    (E : WeierstrassCurve K) (D : WeierstrassCurve k)
    (r : E.toAffine.Point →+ D.toAffine.Point)

def JetLabelAux : Prop :=
  ∃ Q, r Q ≠ 0 ∧ 2 * affineCoords D.toAffine (r Q) true +
      D.a₁ * affineCoords D.toAffine (r Q) false + D.a₃ ≠ 0

theorem jetLabelAuxOfSurj [IsAlgClosed k] [Infinite k] [D.IsElliptic]
    (onto : Function.Surjective r) : JetLabelAux E D r := by
  let : Infinite D.toAffine.Point := infinite_affine_points D.toAffine
  obtain ⟨q,hq,_,good⟩ := (trace_no_two_torsion D.toAffine 0).exists
  obtain ⟨Q,rfl⟩ := onto q
  exact ⟨Q,hq,good⟩

theorem jetLabelInjOfAux (W : WeierstrassCurve R) (i : R →+* K) (π : R →+* k)
    (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (he : E = W.map i) (hd : D = W.map π)
    (hr : TracePointResidue i π E D r)
    {N : ℕ} (unit : IsUnit (N : R)) (aux : JetLabelAux E D r) :
    Function.Injective (torsionProjection N r) := by
  subst E D
  obtain ⟨Q,hq,good⟩ := aux
  exact jetReductionInj i π r hr (jetLabelLocal W i π localUnit r hr unit Q hq good)

theorem jetLabelEquivOfAux (W : WeierstrassCurve R) (i : R →+* K) (π : R →+* k)
    (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (he : E = W.map i) (hd : D = W.map π)
    (hr : TracePointResidue i π E D r)
    {N : ℕ} (unit : IsUnit (N : R)) (aux : JetLabelAux E D r)
    (cardE : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2) :
    ∃ e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point,
      ∀ P, (e P).val = r P.val := by
  have hn : N ≠ 0 := fun h => (unit.map π).ne_zero (by rw [h,Nat.cast_zero,map_zero])
  let : Finite (killedBy N D.toAffine.Point) :=
    Nat.finite_of_card_ne_zero (cardD.trans_ne (pow_ne_zero 2 hn))
  have hinj := jetLabelInjOfAux E D r W i π localUnit he hd hr unit aux
  exact ⟨AddEquiv.ofBijective (torsionProjection N r)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj,cardE.trans cardD.symm⟩),fun _ => rfl⟩

end Q484.CrystalFull
