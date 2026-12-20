import Q484.CrystalFull.TransportAugmentedLevel
import Q484.CrystalFull.TransportFreeAugmented19
namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory IsLocalRing Filter
set_option maxHeartbeats 15000000
set_option maxRecDepth 21000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
noncomputable section


def chosenEdgeAction {R : Type} [CommRing R] {A W : WeierstrassCurve R}
    [A.IsElliptic] [W.IsElliptic] {I : Ideal R} (g : DividedPowers I) (N q : ℕ)
    {V : Type} (v : V → transportCechH1 W) (w : V → transportCechH1 A) : Prop :=
  ∃ P : TraceFrobAction g N A W q, ∀ x : V, standardFreeRead P
    ((traceTransportBasis W).equiv.symm (v x)) ((traceTransportBasis A).equiv.symm (w x))

namespace TransportStandardDiagram
variable {R : Type} [CommRing R] {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
    (G : TransportStandardDiagram A B D E W Z)
def ChosenPath {I : Ideal R} (g : DividedPowers I) (N q : ℕ) : Prop :=
  letI := G.cc
  letI := G.ss
  chosenEdgeAction g N q G.μ (fun v => G.α ((G.F.map (G.fr.app G.a ≫ G.base.map G.i.hom).op).hom v)) ∧
  chosenEdgeAction g N q G.μ (fun v => G.β ((G.F.map (G.fr.app G.b ≫ G.base.map G.j.hom).op).hom v)) ∧
  chosenEdgeAction g N q G.ν (fun v => G.δ ((G.F.map (G.fr.app G.d ≫ G.base.map G.k.hom).op).hom v)) ∧
  chosenEdgeAction g N q G.ν (fun v => G.ε ((G.F.map (G.fr.app G.e ≫ G.base.map G.l.hom).op).hom v))

end TransportStandardDiagram
theorem chosenEdgeAction.map {R : Type} [CommRing R] {A W : WeierstrassCurve R}
    [A.IsElliptic] [W.IsElliptic] {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    {V : Type} {v : V → transportCechH1 W} {w : V → transportCechH1 A}
    (h : chosenEdgeAction g N q v w) :
    ∃ P : TraceFrobAction g N A W q, ∀ x, w x = P.cover.homologyMap P.start P.stop (v x) := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P, fun x => ?_⟩
  have e := standardPDRead.eq P _ _ (standardAugmentedRead.read P _ _
    (standardFreeRead.read P _ _ (hp x)))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at e
  exact e.symm
variable {R : Type} [CommRing R] {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
theorem transportChosenLevel
    (ha : TraceFrobRelated p r A W) (hb : TraceFrobRelated p r B W)
    (hd : TraceFrobRelated p r D Z) (he : TraceFrobRelated p r E Z)
    (hv : ¬ IsUnit (p:R)) (n : ℕ)
    (x : transportCechH1 D →ₗ[R] transportCechH1 A)
    (y : transportCechH1 E →ₗ[R] transportCechH1 B) :
    let π := Ideal.Quotient.mk (J^(n+1))
    ∀ G : TransportStandardDiagram (A.map π) (B.map π) (D.map π) (E.map π) (W.map π) (Z.map π),
      G.Lifts (cechLiftReduce π A D x) (cechLiftReduce π B E y) →
      G.ChosenPath (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1)) (p^r) →
      TransportArrowCrys ((ha.matrix hv).map π) ((hb.matrix hv).map π)
        ((hd.matrix hv).map π) ((he.matrix hv).map π)
        ((cechLiftRows A D x).map π) ((cechLiftRows B E y).map π) := by
  intro π G lifts pd
  letI := G.cc
  letI := G.ss
  obtain ⟨nx,ny⟩ := lifts
  obtain ⟨na,nb,nd,ne⟩ := pd
  obtain ⟨Pa,ua⟩ := chosenEdgeAction.map na
  obtain ⟨Pb,ub⟩ := chosenEdgeAction.map nb
  obtain ⟨Pd,ud⟩ := chosenEdgeAction.map nd
  obtain ⟨Pe,ue⟩ := chosenEdgeAction.map ne

  exact transportCechSix ha hb hd he hv n _ _ G.red G.base G.fr G.i G.j G.k G.l G.f G.g G.h
    G.hf G.hg G.F G.α G.β G.δ G.ε G.μ G.ν Pa Pb Pd Pe _ _
    ua ub ud ue nx ny
    (cechLiftReduce_rows π A D x) (cechLiftReduce_rows π B E y)
#print axioms transportChosenLevel
end
end Q484.CrystalFull

