import Q484.HeightFull.LongDivision
import Q484.CrystalFull.JetModelSlopePeriod
namespace Q484.HeightDisk
open Q484.Crystal Q484.CrystalFull Q484.Height PowerSeries
open scoped Classical
set_option maxHeartbeats 1800000
variable {k F K : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F]
    [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

noncomputable def jetPointMap (E : WeierstrassCurve F) (g : F →+* K) :
    E.toAffine.Point →+ (E.map g).toAffine.Point := by
  letI : Algebra F K := g.toAlgebra
  exact WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId F K)

theorem jetPointMap_inj (E : WeierstrassCurve F) (g : F →+* K) :
    Function.Injective (jetPointMap E g) := by
  letI : Algebra F K := g.toAlgebra
  exact WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F K)

theorem jetPointMap_coords (E : WeierstrassCurve F) (g : F →+* K) (P : E.toAffine.Point)
    (a : Bool) : affineCoords (E.map g).toAffine (jetPointMap E g P) a =
      g (affineCoords E.toAffine P a) := by
  cases P with
  | zero => exact (map_zero g).symm
  | some x y h => cases a <;> rfl

theorem longDivisionLabel (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point) (g : F →+* K)
    [(E.map g).IsElliptic] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (cop : ¬ p ∣ N)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (cardK : Nat.card {P : (E.map g).toAffine.Point // N • P = 0} = N^2)
    (W T : PowerSeries K) (H : AddSubgroup (E.map g).toAffine.Point)
    (φ : parameterDisk p K ≃+ H)
    (agree : ∀ q : parameterDisk p K, (φ q).val = longGroupPoint (E.map g) W T q.val)
    (Y : (E.map g).toAffine.Point) (small : N • Y ∈ H) (outside : Y ∉ H) :
    ∃! a : D.toAffine.Point × parameterDisk p K, N • a.1 = 0 ∧ a.1 ≠ 0 ∧
      Y = jetPointMap E g (jetLabelPoint e a.1) + longGroupPoint (E.map g) W T a.2.val := by
  have pos : 0 < N := Nat.pos_of_ne_zero (fun h => cop (h.symm ▸ dvd_zero p))
  have size : Nat.card (killedBy N (E.map g).toAffine.Point) = N^2 := cardK
  haveI : Finite (killedBy N (E.map g).toAffine.Point) :=
    (Nat.card_pos_iff.mp (size.symm ▸ pow_pos pos 2)).2
  have bij : Function.Bijective (torsionProjection N (jetPointMap E g)) := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ h => Subtype.ext (jetPointMap_inj E g (congrArg Subtype.val h)),?_⟩
    exact (Nat.card_congr e.toEquiv).trans (cardD.trans size.symm)
  obtain ⟨q,⟨ht,nt⟩,uniq⟩ := longDivision p H φ N cop Y small outside
  obtain ⟨U,hU⟩ := bij.2 ⟨Y-(φ q).val,ht⟩
  have hu : jetPointMap E g U.val = Y-(φ q).val := congrArg Subtype.val hU
  have nz : (e U).val ≠ 0 := by
    intro h
    have eq : U = 0 := e.injective ((show e U = 0 from Subtype.ext h).trans (map_zero e).symm)
    apply nt
    rw [← hu,eq]
    exact map_zero _
  refine ⟨((e U).val,q),⟨(e U).property,nz,?_⟩,?_⟩
  · change Y = jetPointMap E g (jetLabelPoint e (e U).val) + longGroupPoint (E.map g) W T q.val
    rw [jetLabelPoint_val e _ (e U).property,← agree]
    change Y = jetPointMap E g (e.symm (e U)).val + (φ q).val
    rw [e.symm_apply_apply,hu,sub_add_cancel]
  · rintro ⟨P,z⟩ ⟨hP,nP,hy⟩
    change N • P = 0 at hP
    change Y = jetPointMap E g (jetLabelPoint e P) + longGroupPoint (E.map g) W T z.val at hy
    rw [jetLabelPoint_val e P hP,← agree] at hy
    have eq : Y-(φ z).val = jetPointMap E g (e.symm ⟨P,hP⟩).val := sub_eq_iff_eq_add.mpr hy
    have ez : z = q := by
      apply uniq
      rw [eq]
      refine ⟨by rw [← map_nsmul,(e.symm ⟨P,hP⟩).property,map_zero],?_⟩
      intro h
      have h0 : e.symm ⟨P,hP⟩ = 0 := Subtype.ext (jetPointMap_inj E g (h.trans (map_zero _).symm))
      exact nP (congrArg Subtype.val (e.symm.injective (h0.trans (map_zero _).symm)))
    subst z
    have ep : e.symm ⟨P,hP⟩ = U := bij.1 (Subtype.ext (eq.symm.trans hu.symm))
    exact Prod.ext (congrArg Subtype.val (e.symm_apply_eq.mp ep)) rfl
#print axioms longDivisionLabel
end Q484.HeightDisk
