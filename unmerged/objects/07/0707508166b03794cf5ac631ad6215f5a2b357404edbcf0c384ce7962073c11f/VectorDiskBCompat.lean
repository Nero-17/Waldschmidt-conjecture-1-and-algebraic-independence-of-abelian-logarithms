import Q484.HeightFull.TorsionBUnique
import Q484.HeightFull.VectorDiskLabel
import Q484.HeightFull.LongDivisionLabel
import Q484.HeightFull.LongSlopeShort
namespace Q484.HeightDisk
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped Classical
set_option maxHeartbeats 600000
variable {k F K : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point) (g : F →+* K)
    [(E.map g).IsElliptic]

theorem jetSlopeMapped (β : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e β)
    (P T : D.toAffine.Point) (hp : N • P = 0) (ht : N • T = 0)
    (np : P ≠ 0) (nt : T ≠ 0) (ne : P ≠ T) (nn : P ≠ -T) :
    longDiskSlope (E.map g) (jetPointMap E g (jetLabelPoint e P)) (jetPointMap E g (jetLabelPoint e T)) =
      g (β P) + g (β T) - g (β (P+T)) := by
  have sep := (trace_slope_coordinate D.toAffine T P nt np ne nn).symm
  have dif := jetModelSlope_sep D E e P T hp ht np nt sep
  have nz (U : D.toAffine.Point) (h : N • U = 0) (n : U ≠ 0) :
      jetPointMap E g (jetLabelPoint e U) ≠ 0 := by
    rw [jetLabelPoint_val e U h]
    intro he
    have eq : e.symm ⟨U,h⟩ = 0 := Subtype.ext (jetPointMap_inj E g (he.trans (map_zero _).symm))
    exact n (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have diff : affineCoords (E.map g).toAffine (jetPointMap E g (jetLabelPoint e P)) false ≠
      affineCoords (E.map g).toAffine (jetPointMap E g (jetLabelPoint e T)) false := by
    rw [jetPointMap_coords,jetPointMap_coords]
    exact g.injective.ne dif
  have npt := (trace_slope_coordinate_iff (E.map g).toAffine _ _ (nz T ht nt) (nz P hp np)).not.mp diff.symm
  obtain ⟨u,v,r,s,t,h₁,h₂,h₃,h₄⟩ := law P T hp ht np nt sep
  have eq : β P + β T - β (P+T) = t-r-s := by linear_combination h₁ + h₂ - h₃
  rw [← map_add,← map_sub,eq,h₄,longDiskSlopeShort _ _ _ (nz P hp np) (nz T ht nt)
    (fun h => npt (.inl h)) (fun h => npt (.inr h))]
  simp only [jetPointMap_coords,WeierstrassCurve.map_b₂,map_div₀,map_mul,map_add,map_sub,map_ofNat]
  rfl

theorem vectorDiskBCompat (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℚ V]
    (π : U →+ (E.map g).toAffine.Point) (surj : Function.Surjective π) (ker : π.ker ≃+ V)
    (b : U → K) (β : D.toAffine.Point → F) (s : JetModelSlopeLaw D E e β)
    (law : ∀ P Q, b (P+Q) = b P + b Q - longDiskSlope (E.map g) (π P) (π Q))
    (R : U) (A : D.toAffine.Point) (hr : N • R = 0) (ha : N • A = 0) (na : A ≠ 0)
    (pr : π R = jetPointMap E g (jetLabelPoint e A)) : b R = g (β A) := by
  let lift := (AddEquiv.ofBijective (torsionProjection N π)
    (vectorDiskProjection π surj ker N pos)).symm
  let j := (lift.toAddMonoidHom.comp (torsionProjection N (jetPointMap E g))).comp e.symm.toAddMonoidHom
  let a := fun P : D.toAffine.Point => if h : N • P = 0 then (j ⟨P,h⟩).val else 0
  have val (P : D.toAffine.Point) (h : N • P = 0) : a P = (j ⟨P,h⟩).val := dif_pos h
  have proj (P : D.toAffine.Point) (h : N • P = 0) :
      π (a P) = jetPointMap E g (jetLabelPoint e P) := by
    rw [val P h,jetLabelPoint_val e P h]
    exact congrArg Subtype.val (lift.symm_apply_apply (torsionProjection N (jetPointMap E g) (e.symm ⟨P,h⟩)))
  have ra : R = a A := by
    rw [val A ha]
    apply congrArg Subtype.val (α := killedBy N U) (a₁ := ⟨R,hr⟩)
    apply (vectorDiskProjection π surj ker N pos).1
    exact Subtype.ext (pr.trans ((proj A ha).symm.trans (congrArg π (val A ha))))
  rw [ra]
  refine torsion_b_unique (b ∘ a) (g ∘ β) N pos card ?_ A ha na
  intro P T hp ht np nt ne nn
  have add : a (P+T) = a P + a T := by
    rw [val _ (by rw [nsmul_add,hp,ht,add_zero]),val P hp,val T ht]
    exact congrArg Subtype.val (map_add j ⟨P,hp⟩ ⟨T,ht⟩)
  simp only [Function.comp_apply,add,law,proj P hp,proj T ht,sub_sub_cancel]
  exact jetSlopeMapped D E e g β s P T hp ht np nt ne nn
#print axioms vectorDiskBCompat
end Q484.HeightDisk

