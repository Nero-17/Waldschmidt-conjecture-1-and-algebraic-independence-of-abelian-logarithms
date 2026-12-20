import Q484.CrystalFull.TransportAvoidKernelChartFields
import Q484.CrystalFull.TransportPlanePolynomial
namespace Q484.Crystal
universe u
open MvPolynomial
variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
set_option maxHeartbeats 1400000
theorem transport_vertical_chart_clear
    (clear : ∀ s : S, ∃ r t : R, r ≠ 0 ∧ algebraMap R S r * s = algebraMap R S t)
    (W : WeierstrassCurve.Affine R) :
    let V := W.map (algebraMap R S)
    let j := (traceCurveExtension W S).affine
    ∀ z : V.CoordinateRing, ∃ r : R, r ≠ 0 ∧ ∃ w, algebraMap R V.CoordinateRing r * z = j w := by
  intro V j z
  obtain ⟨P,rfl⟩ := transport_plane_affine V z
  change ∃ r : R, r ≠ 0 ∧ ∃ w, algebraMap R V.CoordinateRing r *
    aeval ![traceFrobX V,traceFrobY V] P = j w
  induction P using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨r,t,hr,ht⟩ := clear s
    refine ⟨r,hr,algebraMap R W.CoordinateRing t,?_⟩
    rw [aeval_C,j.commutes,IsScalarTower.algebraMap_apply R S V.CoordinateRing,
      IsScalarTower.algebraMap_apply R S V.CoordinateRing,← map_mul,ht]
  | add f g hf hg =>
    obtain ⟨r,hr,a,ha⟩ := hf
    obtain ⟨s,hs,b,hb⟩ := hg
    refine ⟨r*s,mul_ne_zero hr hs,algebraMap R W.CoordinateRing s*a+
      algebraMap R W.CoordinateRing r*b,?_⟩
    rw [map_add,map_mul,map_add,map_mul,map_mul,j.commutes,j.commutes,← ha,← hb]
    ring
  | mul_X f i hf =>
    obtain ⟨r,hr,a,ha⟩ := hf
    refine ⟨r,hr,a*(![traceFrobX W,traceFrobY W] i),?_⟩
    rw [map_mul,aeval_X,← mul_assoc,ha,map_mul]
    apply congrArg (j a * ·)
    fin_cases i
    · exact (traceCurveExtension W S).x.symm
    · exact (traceCurveExtension W S).y.symm
#print axioms transport_vertical_chart_clear
end Q484.Crystal
