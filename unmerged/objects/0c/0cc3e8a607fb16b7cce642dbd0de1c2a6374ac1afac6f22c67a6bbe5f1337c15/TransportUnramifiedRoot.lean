import Q484.CrystalFull.JetModelPreLift
import Q484.CrystalFull.TransportUnramifiedResidue
namespace Q484.Crystal
open IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime] {B k : Type} [CommRing B] [IsLocalRing B]
    [Algebra ℤ_[p] B] [Field k] [CharP k p] [Algebra (ZMod p) k]
    [Finite k] [HenselianRing B (maximalIdeal B)]
set_option maxHeartbeats 1300000

theorem transport_unramified_root (i : k →+* ResidueField B) (a : k) :
    ∃ (x : B) (F : ℤ_[p][X]), residue B x = i a ∧ F.Monic ∧
      F.map PadicInt.toZMod = minpoly (ZMod p) a ∧ aeval x F = 0 := by
  classical
  have lift : minpoly (ZMod p) a ∈ Polynomial.lifts PadicInt.toZMod := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨(((minpoly (ZMod p) a).coeff n).val:ℤ_[p]),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  obtain ⟨F,hF,_,hm⟩ := lifts_and_degree_eq_and_monic lift
    (minpoly.monic (Algebra.IsIntegral.isIntegral a))
  have he : (F.map (algebraMap ℤ_[p] B)).map (residue B) =
      ((minpoly (ZMod p) a).map (algebraMap (ZMod p) k)).map i := by
    rw [Polynomial.map_map,transport_unramified_coeff (p:=p) i,← hF,
      Polynomial.map_map,Polynomial.map_map]
  have hz : ((minpoly (ZMod p) a).map (algebraMap (ZMod p) k)).eval a = 0 := by
    rw [eval_map]
    exact minpoly.aeval (ZMod p) a
  obtain ⟨x,hx,hr⟩ := Q484.CrystalFull.jetModelHenselUnit _ 
    (show IsUnit (F.map (algebraMap ℤ_[p] B)).leadingCoeff by
      rw [(hm.map _).leadingCoeff]; exact isUnit_one) (i a)
    (by rw [he,eval_map_apply,hz,map_zero])
    (by
      rw [he]
      have hs : (minpoly (ZMod p) a).Separable := Algebra.IsSeparable.isSeparable (ZMod p) a
      exact (hs.map _).map _)
  refine ⟨x,F,hr,hm,hF,?_⟩
  rw [eval_map] at hx
  exact hx
#print axioms transport_unramified_root
end Q484.Crystal
