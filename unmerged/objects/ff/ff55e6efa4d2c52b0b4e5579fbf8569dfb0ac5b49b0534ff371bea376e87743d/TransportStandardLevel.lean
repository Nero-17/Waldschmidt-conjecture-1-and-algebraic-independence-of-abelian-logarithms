import Q484.CrystalFull.TransportStandardDiagram
import Q484.CrystalFull.TransportStandardPD
namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory IsLocalRing Filter
set_option maxHeartbeats 15000000
set_option maxRecDepth 21000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
noncomputable section


def standardPDAction {R : Type} [CommRing R] {A W : WeierstrassCurve R}
    [A.IsElliptic] [W.IsElliptic] {I : Ideal R} (g : DividedPowers I) (N q : ℕ)
    {V : Type} (v : V → transportCechH1 W) (w : V → transportCechH1 A) : Prop :=
  ∀ (P : TraceFrobAction g N A W q) (x : V), standardPDRead P
    ((traceTransportBasis W).equiv.symm (v x)) ((traceTransportBasis A).equiv.symm (w x))

theorem standardPDAction.map {R : Type} [CommRing R] {A W : WeierstrassCurve R}
    [A.IsElliptic] [W.IsElliptic] {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    {V : Type} {v : V → transportCechH1 W} {w : V → transportCechH1 A}
    (h : standardPDAction g N q v w) (P : TraceFrobAction g N A W q) (x : V) :
    w x = P.cover.homologyMap P.start P.stop (v x) := by
  have e := standardPDRead.eq P _ _ (h P x)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at e
  exact e.symm

namespace TransportStandardDiagram
variable {R : Type} [CommRing R] {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
    (G : TransportStandardDiagram A B D E W Z)
def LocalPD {I : Ideal R} (g : DividedPowers I) (N q : ℕ) : Prop :=
  letI := G.cc
  letI := G.ss
  standardPDAction g N q G.μ (fun v => G.α ((G.F.map (G.fr.app G.a ≫ G.base.map G.i.hom).op).hom v)) ∧
  standardPDAction g N q G.μ (fun v => G.β ((G.F.map (G.fr.app G.b ≫ G.base.map G.j.hom).op).hom v)) ∧
  standardPDAction g N q G.ν (fun v => G.δ ((G.F.map (G.fr.app G.d ≫ G.base.map G.k.hom).op).hom v)) ∧
  standardPDAction g N q G.ν (fun v => G.ε ((G.F.map (G.fr.app G.e ≫ G.base.map G.l.hom).op).hom v))
end TransportStandardDiagram

variable {R : Type} [CommRing R] {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
theorem transportStandardLevel
    (ha : TraceFrobRelated p r A W) (hb : TraceFrobRelated p r B W)
    (hd : TraceFrobRelated p r D Z) (he : TraceFrobRelated p r E Z)
    (hv : ¬ IsUnit (p:R)) (n : ℕ)
    (x : transportCechH1 D →ₗ[R] transportCechH1 A)
    (y : transportCechH1 E →ₗ[R] transportCechH1 B) :
    let π := Ideal.Quotient.mk (J^(n+1))
    ∀ G : TransportStandardDiagram (A.map π) (B.map π) (D.map π) (E.map π) (W.map π) (Z.map π),
      G.Lifts (cechLiftReduce π A D x) (cechLiftReduce π B E y) →
      G.LocalPD (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1)) (p^r) →
      TransportArrowCrys ((ha.matrix hv).map π) ((hb.matrix hv).map π)
        ((hd.matrix hv).map π) ((he.matrix hv).map π)
        ((cechLiftRows A D x).map π) ((cechLiftRows B E y).map π) := by
  intro π G lifts pd
  letI := G.cc
  letI := G.ss
  obtain ⟨nx,ny⟩ := lifts
  obtain ⟨na,nb,nd,ne⟩ := pd
  obtain ⟨Pa⟩ := trace_transport_matrix_reduction A W hv r ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 n
  obtain ⟨Pb⟩ := trace_transport_matrix_reduction B W hv r hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 n
  obtain ⟨Pd⟩ := trace_transport_matrix_reduction D Z hv r hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2 n
  obtain ⟨Pe⟩ := trace_transport_matrix_reduction E Z hv r he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2 n

  exact transportCechSix ha hb hd he hv n _ _ G.red G.base G.fr G.i G.j G.k G.l G.f G.g G.h
    G.hf G.hg G.F G.α G.β G.δ G.ε G.μ G.ν Pa Pb Pd Pe _ _
    (na.map Pa) (nb.map Pb) (nd.map Pd) (ne.map Pe) nx ny
    (cechLiftReduce_rows π A D x) (cechLiftReduce_rows π B E y)
#print axioms transportStandardLevel
end
end Q484.CrystalFull
