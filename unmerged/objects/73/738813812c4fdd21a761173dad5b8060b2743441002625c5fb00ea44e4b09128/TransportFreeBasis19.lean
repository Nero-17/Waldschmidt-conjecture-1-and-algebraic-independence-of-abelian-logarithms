import Q484.CrystalFull.TransportFreeChoice19
namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory IsLocalRing Filter
set_option maxHeartbeats 15000000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency true
noncomputable section
section
variable {R : Type} [CommRing R] {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
    {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    {V : Type} [AddCommGroup V] [Module R V]

def chosenBasisEdge19 (g : DividedPowers I) (N q : ℕ)
    (v : V ≃ₗ[R] transportCechH1 W) (w : V →ₗ[R] transportCechH1 A) : Prop :=
  ∃ P : TraceFrobAction g N A W q, ∀ z : R × R, z = (1,0) ∨ z = (0,1) →
    standardFreeRead P z ((traceTransportBasis A).equiv.symm
      (w (v.symm ((traceTransportBasis W).equiv z))))

theorem chosenBasisEdge19.map {v : V ≃ₗ[R] transportCechH1 W} {w : V →ₗ[R] transportCechH1 A}
    (h : chosenBasisEdge19 g N q v w) :
    ∃ P : TraceFrobAction g N A W q, ∀ x, w x = P.cover.homologyMap P.start P.stop (v x) := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P, fun x => ?_⟩
  have test : ∀ z : R × R, z = (1,0) ∨ z = (0,1) →
      w (v.symm ((traceTransportBasis W).equiv z)) =
        P.cover.homologyMap P.start P.stop ((traceTransportBasis W).equiv z) := by
    intro z hz
    have e := standardPDRead.eq P _ _ (standardAugmentedRead.read P _ _
      (standardFreeRead.read P _ _ (hp z hz)))
    rw [LinearEquiv.apply_symm_apply] at e
    exact e.symm
  obtain ⟨⟨a,b⟩,hab⟩ := (traceTransportBasis W).equiv.surjective (v x)
  have t : (a,b) = a • ((1,0) : R × R) + b • ((0,1) : R × R) := by
    ext <;> simp
  have u := test (1,0) (.inl rfl)
  have s := test (0,1) (.inr rfl)
  conv_lhs => rw [← v.symm_apply_apply x]
  rw [← hab,t]
  simp only [map_add,map_smul,u,s]

def TransportStandardDiagram.BasisPath19 (G : TransportStandardDiagram A B D E W Z)
    (g : DividedPowers I) (N q : ℕ) : Prop :=
  letI := G.cc
  letI := G.ss
  chosenBasisEdge19 g N q G.μ (G.α.toLinearMap.comp (G.F.map (G.fr.app G.a ≫ G.base.map G.i.hom).op).hom) ∧
  chosenBasisEdge19 g N q G.μ (G.β.toLinearMap.comp (G.F.map (G.fr.app G.b ≫ G.base.map G.j.hom).op).hom) ∧
  chosenBasisEdge19 g N q G.ν (G.δ.toLinearMap.comp (G.F.map (G.fr.app G.d ≫ G.base.map G.k.hom).op).hom) ∧
  chosenBasisEdge19 g N q G.ν (G.ε.toLinearMap.comp (G.F.map (G.fr.app G.e ≫ G.base.map G.l.hom).op).hom)
#print axioms chosenBasisEdge19.map
end
variable {R : Type} [CommRing R] {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B D E W Z : WeierstrassCurve R}
    [A.IsElliptic] [B.IsElliptic] [D.IsElliptic] [E.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
local notation "J" => Ideal.span {(p:R)}
theorem transportBasisLevel19
    (ha : TraceFrobRelated p r A W) (hb : TraceFrobRelated p r B W)
    (hd : TraceFrobRelated p r D Z) (he : TraceFrobRelated p r E Z)
    (hv : ¬ IsUnit (p:R)) (n : ℕ)
    (x : transportCechH1 D →ₗ[R] transportCechH1 A)
    (y : transportCechH1 E →ₗ[R] transportCechH1 B) :
    let π := Ideal.Quotient.mk (J^(n+1))
    ∀ G : TransportStandardDiagram (A.map π) (B.map π) (D.map π) (E.map π) (W.map π) (Z.map π),
      G.Lifts (cechLiftReduce π A D x) (cechLiftReduce π B E y) →
      G.BasisPath19 (traceTransportPadicPD p (R ⧸ J^(n+1))) (p^(n+1)) (p^r) →
      TransportArrowCrys ((ha.matrix hv).map π) ((hb.matrix hv).map π)
        ((hd.matrix hv).map π) ((he.matrix hv).map π)
        ((cechLiftRows A D x).map π) ((cechLiftRows B E y).map π) := by
  intro π G lifts pd
  letI := G.cc
  letI := G.ss
  obtain ⟨nx,ny⟩ := lifts
  obtain ⟨na,nb,nd,ne⟩ := pd
  obtain ⟨Pa,ua⟩ := chosenBasisEdge19.map na
  obtain ⟨Pb,ub⟩ := chosenBasisEdge19.map nb
  obtain ⟨Pd,ud⟩ := chosenBasisEdge19.map nd
  obtain ⟨Pe,ue⟩ := chosenBasisEdge19.map ne

  exact transportCechSix ha hb hd he hv n _ _ G.red G.base G.fr G.i G.j G.k G.l G.f G.g G.h
    G.hf G.hg G.F G.α G.β G.δ G.ε G.μ G.ν Pa Pb Pd Pe _ _
    ua ub ud ue nx ny
    (cechLiftReduce_rows π A D x) (cechLiftReduce_rows π B E y)
#print axioms transportBasisLevel19
end
end Q484.CrystalFull



