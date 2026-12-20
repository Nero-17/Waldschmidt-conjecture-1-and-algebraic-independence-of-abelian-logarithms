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


def freeEdgeAction {R : Type} [CommRing R] {A W : WeierstrassCurve R}
    [A.IsElliptic] [W.IsElliptic] {I : Ideal R} (g : DividedPowers I) (N q : ℕ)
    {V : Type} (v : V → transportCechH1 W) (w : V → transportCechH1 A) : Prop :=
  ∀ (P : TraceFrobAction g N A W q) (x : V), standardFreeRead P
    ((traceTransportBasis W).equiv.symm (v x)) ((traceTransportBasis A).equiv.symm (w x))

namespace TransportStandardDiagram
variable {R : Type} [CommRing R] {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
    (G : TransportStandardDiagram A B D E W Z)
def FreePath {I : Ideal R} (g : DividedPowers I) (N q : ℕ) : Prop :=
  letI := G.cc
  letI := G.ss
  freeEdgeAction g N q G.μ (fun v => G.α ((G.F.map (G.fr.app G.a ≫ G.base.map G.i.hom).op).hom v)) ∧
  freeEdgeAction g N q G.μ (fun v => G.β ((G.F.map (G.fr.app G.b ≫ G.base.map G.j.hom).op).hom v)) ∧
  freeEdgeAction g N q G.ν (fun v => G.δ ((G.F.map (G.fr.app G.d ≫ G.base.map G.k.hom).op).hom v)) ∧
  freeEdgeAction g N q G.ν (fun v => G.ε ((G.F.map (G.fr.app G.e ≫ G.base.map G.l.hom).op).hom v))

theorem FreePath.toAugmented {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    (h : G.FreePath g N q) : G.Augmented g N q := by
  letI := G.cc
  letI := G.ss
  obtain ⟨a,b,d,e⟩ := h
  exact ⟨fun P x => standardFreeRead.read P _ _ (a P x),
    fun P x => standardFreeRead.read P _ _ (b P x),
    fun P x => standardFreeRead.read P _ _ (d P x),
    fun P x => standardFreeRead.read P _ _ (e P x)⟩

theorem freePath_lifts {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    {x : transportCechH1 D →ₗ[R] transportCechH1 A}
    {y : transportCechH1 E →ₗ[R] transportCechH1 B}
    (h : ∃ G : TransportStandardDiagram A B D E W Z, G.Lifts x y ∧ G.FreePath g N q) :
    ∃ G : TransportStandardDiagram A B D E W Z, G.Lifts x y ∧ G.Augmented g N q := by
  obtain ⟨T,h₁,h₂⟩ := h
  exact ⟨T,h₁,FreePath.toAugmented T h₂⟩
end TransportStandardDiagram
#print axioms TransportStandardDiagram.freePath_lifts
#print axioms TransportStandardDiagram.FreePath.toAugmented
end
end Q484.CrystalFull

