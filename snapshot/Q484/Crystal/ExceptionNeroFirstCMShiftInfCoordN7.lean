import Q484.Crystal.ExceptionNeroFirstCMShiftCoordN7
import Q484.Crystal.ExceptionNeroFirstCMShiftCubeInfN7
import Q484.Crystal.ExceptionNeroFirstCMShiftDeltaN7
import Q484.Crystal.TraceTransportBasisVDifferential

namespace Q484.Crystal.NeroFirstCopy
open Polynomial KaehlerDifferential WeierstrassCurve
set_option maxHeartbeats 4800000

theorem firstCMBivariateGen {O : Type} [CommRing O] (H : O[X][X]) :
    ∀ a : AdjoinRoot H, ∃ b ∈ Algebra.adjoin O
      ({AdjoinRoot.of H X,AdjoinRoot.root H} : Set (AdjoinRoot H)),
      IsUnit b ∧ a*b ∈ Algebra.adjoin O
        ({AdjoinRoot.of H X,AdjoinRoot.root H} : Set (AdjoinRoot H)) := by
  let S := Algebra.adjoin O ({AdjoinRoot.of H X,AdjoinRoot.root H} : Set (AdjoinRoot H))
  have mem (p : O[X]) : AdjoinRoot.of H p ∈ S := by
    have e : AdjoinRoot.ofAlgHom O H = aeval (AdjoinRoot.of H X) :=
      Polynomial.algHom_ext (aeval_X _).symm
    change AdjoinRoot.ofAlgHom O H p ∈ S
    rw [e]
    exact Algebra.adjoin_mono (show ({AdjoinRoot.of H X} : Set (AdjoinRoot H)) ⊆
      {AdjoinRoot.of H X,AdjoinRoot.root H} by simp) (aeval_mem_adjoin_singleton O _)
  intro a
  refine ⟨1,S.one_mem,isUnit_one,?_⟩
  rw [mul_one]
  change a ∈ S
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact S.mul_mem (mem c) (S.pow_mem (show AdjoinRoot.root H ∈ S from
        Algebra.subset_adjoin (by simp)) n)

theorem firstCMShiftInfCoordN7 {O : Type} [CommRing O] (ζ : O)
    (hζ : ζ^2+ζ+1=0) (a : ℕ) (ha : (3:O)^a = 0) :
    Nonempty (PDCoordinate O (pdInfinityRing (firstCMCurve ζ))) := by
  let W := firstCMCurve ζ
  letI : W.IsElliptic := by
    constructor
    rw [firstCMCurveDeltaN7 ζ hζ]
    have hn : IsNilpotent ((3:O)*5) := ⟨a,by rw [mul_pow,ha,zero_mul]⟩
    rw [show (16:O) = 1+3*5 by ring]
    exact hn.isUnit_one_add
  have cop : IsCoprime (pdInfinityFx W (traceFrobT W) (traceFrobZ W))
      (pdInfinityFz W (traceFrobT W) (traceFrobZ W)) := by
    simpa only [pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using trace_transport_inf_smooth
        (W.map (algebraMap O (pdInfinityRing W))) _ _ (trace_transport_frob_basis_infinity W)
  rw [← trace_basis_v_dx,← trace_basis_v_dz] at cop
  obtain ⟨ω,d,ht,hz,hd,bij⟩ := trace_plane_basis_forms (pdInfinityPolynomial W) cop
  rw [trace_basis_v_dz] at ht
  rw [trace_basis_v_dx] at hz
  have et := congrArg d.liftKaehlerDifferential ht
  have ez := congrArg d.liftKaehlerDifferential hz
  rw [d.liftKaehlerDifferential_comp_D,map_smul,hd,smul_eq_mul,mul_one] at et ez
  have dt : (-d) (traceFrobT W) = -pdInfinityFz W (traceFrobT W) (traceFrobZ W) :=
    congrArg Neg.neg et
  have dz : (-d) (traceFrobZ W) = pdInfinityFx W (traceFrobT W) (traceFrobZ W) :=
    (congrArg Neg.neg ez).trans (neg_neg _)
  have gen := firstCMBivariateGen (pdInfinityPolynomial W)
  have hc := firstCMShiftCubeInfN7 (-d) ζ hζ (traceFrobT W) (traceFrobZ W) dt dz gen
  refine ⟨firstCMShiftCoordN7 ζ hζ a ha d bij ?_⟩
  intro y
  have e := hc y
  change Ideal.Quotient.mk _ (-(d (-(d (-(d y)))))) = 0 at e
  simpa only [map_neg,neg_neg,neg_eq_zero] using e

#print axioms firstCMShiftInfCoordN7
end Q484.Crystal.NeroFirstCopy
