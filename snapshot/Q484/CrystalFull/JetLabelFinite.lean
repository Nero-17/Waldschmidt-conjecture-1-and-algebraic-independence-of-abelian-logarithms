import Q484.CrystalFull.JetLabelRestrict
import Q484.CrystalFull.JetLabelLocalAt

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height

variable {R K k : Type} [CommRing R] [Field K] [DecidableEq K] [Field k] [DecidableEq k]
    (E : WeierstrassCurve K) (D : WeierstrassCurve k)
    (r : E.toAffine.Point → D.toAffine.Point) (N : ℕ)

def JetLabelFiniteAux : Prop :=
  ∃ Q, N • Q = 0 ∧ r Q ≠ 0 ∧ 2 * affineCoords D.toAffine (r Q) true +
      D.a₁ * affineCoords D.toAffine (r Q) false + D.a₃ ≠ 0

theorem jetLabelFiniteInj (W : WeierstrassCurve R) (i : R →+* K) (π : R →+* k)
    (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (he : E = W.map i) (hd : D = W.map π)
    (hr : TracePointResidue i π E D r)
    (unit : IsUnit (N : R)) (aux : JetLabelFiniteAux E D r N) (add : JetLabelAdd N r) :
    Function.Injective (add.torsion (dvd_refl N)) := by
  subst E D
  obtain ⟨Q,hQ,hq,good⟩ := aux
  intro a b h
  have hh : add.torsion (dvd_refl N) (a-b) = 0 := by rw [map_sub,h,sub_self]
  have hz : r (a-b).val = 0 := congrArg Subtype.val hh
  apply sub_eq_zero.mp
  apply Subtype.ext
  by_contra ht
  have coords := jetLabelLocalAt W i π localUnit r hr unit Q hq good (a-b).val
    (a-b).property ht (add.orbit hQ (a-b).property)
  exact ((hr.zero_iff i π _).mp hz).elim ht (fun no => no coords)

theorem jetLabelFiniteEquiv (W : WeierstrassCurve R) (i : R →+* K) (π : R →+* k)
    (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (he : E = W.map i) (hd : D = W.map π)
    (hr : TracePointResidue i π E D r)
    (unit : IsUnit (N : R)) (aux : JetLabelFiniteAux E D r N) (add : JetLabelAdd N r)
    (cardE : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2) :
    ∃ e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point,
      ∀ P, (e P).val = r P.val := by
  have hn : N ≠ 0 := fun h => (unit.map π).ne_zero (by rw [h,Nat.cast_zero,map_zero])
  let : Finite (killedBy N D.toAffine.Point) :=
    Nat.finite_of_card_ne_zero (cardD.trans_ne (pow_ne_zero 2 hn))
  have hinj := jetLabelFiniteInj E D r N W i π localUnit he hd hr unit aux add
  exact ⟨AddEquiv.ofBijective (add.torsion (dvd_refl N))
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj,cardE.trans cardD.symm⟩),fun _ => rfl⟩

end Q484.CrystalFull
