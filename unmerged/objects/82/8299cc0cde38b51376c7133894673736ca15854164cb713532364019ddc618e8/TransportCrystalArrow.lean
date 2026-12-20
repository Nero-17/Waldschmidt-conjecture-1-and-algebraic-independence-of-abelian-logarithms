import Q484.CrystalFull.TransportArrowFunctor
import Q484.CrystalFull.TransportCrystalFinite
namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
noncomputable section
abbrev transportCechH1 {D : Type} [CommRing D] (E : WeierstrassCurve D) :=
  (curveCech D (WeierstrassCurve.Affine.CoordinateRing E) (pdInfinityRing E) (pdAffineIntersection E)).homology

variable {C : Type 1} [Category.{0} C] {X Y : C} {D : Type} [CommRing D]
    (F : Cᵒᵖ ⥤ ModuleCat.{0} D) (f : X ⟶ Y)
    {A W : WeierstrassCurve D} [A.IsElliptic] [W.IsElliptic]

def crystalArrowBasis (A : WeierstrassCurve D) [A.IsElliptic]
    (a : F.obj (.op X) ≃ₗ[D] transportCechH1 A) : (D × D) ≃ₗ[D] F.obj (.op X) :=
  (traceTransportBasis A).equiv.trans a.symm

theorem crystalArrowFinite
    (a : F.obj (.op X) ≃ₗ[D] transportCechH1 A)
    (w : F.obj (.op Y) ≃ₗ[D] transportCechH1 W)
    {I : Ideal D} {g : DividedPowers I} {N q : ℕ} (P : TraceFrobAction g N A W q)
    (i : TraceFrobU I A W q) (j : TraceFrobV I A W q)
    (natural : ∀ v, a ((F.map f.op).hom v) = P.cover.homologyMap i j (w v)) :
    arrowCrysMatrix F (crystalArrowBasis F A a) (crystalArrowBasis F W w) f = P.matrix := by
  unfold arrowCrysMatrix TraceFrobAction.matrix
  apply congrArg traceTransportRowMatrix
  apply LinearMap.ext
  intro v
  change (traceTransportBasis A).equiv.symm
    (a ((F.map f.op).hom (w.symm ((traceTransportBasis W).equiv v)))) =
    (traceTransportBasis A).equiv.symm
      (P.cover.homologyMap P.start P.stop ((traceTransportBasis W).equiv v))
  rw [natural,w.apply_symm_apply,P.cover.homology_independent P.start P.stop i j]

section
variable {R : Type} [CommRing R] {p e : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [IsAdicComplete (Ideal.span {(p:R)}) R]
local notation "J" => Ideal.span {(p:R)}
theorem crystalArrowReduction {B V : WeierstrassCurve R} [B.IsElliptic] [V.IsElliptic]
    (h : TraceFrobRelated p e B V) (hv : ¬ IsUnit (p:R)) (n : ℕ) :
    let π := Ideal.Quotient.mk (J^(n+1))
    ∀ (G : Cᵒᵖ ⥤ ModuleCat.{0} (R ⧸ J^(n+1))) (f : X ⟶ Y)
      (a : G.obj (.op X) ≃ₗ[R ⧸ J^(n+1)] transportCechH1 (B.map π))
      (w : G.obj (.op Y) ≃ₗ[R ⧸ J^(n+1)] transportCechH1 (V.map π))
      (N : ℕ) (P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J^(n+1))) N
          (B.map π) (V.map π) (p^e)),
      (∀ v, a ((G.map f.op).hom v) = P.cover.homologyMap P.start P.stop (w v)) →
      arrowCrysMatrix G (crystalArrowBasis G (B.map π) a) (crystalArrowBasis G (V.map π) w) f =
        (h.matrix hv).map π := by
  intro π G f a w N P natural
  exact (crystalArrowFinite G f a w P P.start P.stop natural).trans
    (trace_complete_frob_reduce B V hv e h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n N P).symm
end
#print axioms crystalArrowFinite
#print axioms crystalArrowReduction
end
end Q484.CrystalFull
