import Q484.CrystalFull.TransportFreeBasis19
namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory
set_option maxHeartbeats 15000000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency true
noncomputable section
variable {R : Type} [CommRing R] {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic]

theorem liftsOfPair19 {V M : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup M] [Module R M] (e : (R × R) ≃ₗ[R] V) (f g : V →ₗ[R] M)
    (h : ∀ z : R × R, z = (1,0) ∨ z = (0,1) → f (e z) = g (e z)) :
    ∀ v, f v = g v := by
  intro v
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective v
  have t : (a,b) = a • ((1,0) : R × R) + b • ((0,1) : R × R) := by
    ext <;> simp
  rw [t]
  simp only [map_add,map_smul,h (1,0) (.inl rfl),h (0,1) (.inr rfl)]

namespace TransportStandardDiagram
variable {G : TransportStandardDiagram A B D E W Z}
    {x : transportCechH1 D →ₗ[R] transportCechH1 A}
    {y : transportCechH1 E →ₗ[R] transportCechH1 B}
def BasisLifts19 (G : TransportStandardDiagram A B D E W Z)
    (x : transportCechH1 D →ₗ[R] transportCechH1 A)
    (y : transportCechH1 E →ₗ[R] transportCechH1 B) : Prop :=
  letI := G.cc
  letI := G.ss
  ∀ z : R × R, z = (1,0) ∨ z = (0,1) →
    G.α ((G.F.map G.f.op).hom (G.δ.symm ((traceTransportBasis D).equiv z))) =
      x ((traceTransportBasis D).equiv z) ∧
    G.β ((G.F.map G.g.op).hom (G.ε.symm ((traceTransportBasis E).equiv z))) =
      y ((traceTransportBasis E).equiv z)

theorem BasisLifts19.lifts (h : G.BasisLifts19 x y) : G.Lifts x y := by
  letI := G.cc
  letI := G.ss
  constructor
  · refine liftsOfPair19 ((traceTransportBasis D).equiv.trans G.δ.symm)
      (G.α.toLinearMap.comp (G.F.map G.f.op).hom) (x.comp G.δ.toLinearMap) ?_
    intro z hz
    change G.α ((G.F.map G.f.op).hom (G.δ.symm ((traceTransportBasis D).equiv z))) =
      x (G.δ (G.δ.symm ((traceTransportBasis D).equiv z)))
    rw [LinearEquiv.apply_symm_apply]
    exact (h z hz).1
  · refine liftsOfPair19 ((traceTransportBasis E).equiv.trans G.ε.symm)
      (G.β.toLinearMap.comp (G.F.map G.g.op).hom) (y.comp G.ε.toLinearMap) ?_
    intro z hz
    change G.β ((G.F.map G.g.op).hom (G.ε.symm ((traceTransportBasis E).equiv z))) =
      y (G.ε (G.ε.symm ((traceTransportBasis E).equiv z)))
    rw [LinearEquiv.apply_symm_apply]
    exact (h z hz).2
#print axioms BasisLifts19.lifts
end TransportStandardDiagram
end
end Q484.CrystalFull
