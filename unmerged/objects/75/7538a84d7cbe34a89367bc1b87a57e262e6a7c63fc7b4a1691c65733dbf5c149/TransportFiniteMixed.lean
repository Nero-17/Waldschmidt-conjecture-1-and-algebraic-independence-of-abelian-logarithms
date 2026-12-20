import Q484.CrystalFull.TransportMixedLevel
import Q484.CrystalFull.TransportAugmentedLevel
import Q484.CrystalFull.TransportStandardLevel
import Q484.CrystalFull.TransportCechMarked
import Q484.CrystalFull.TransportCardinalLift
import Q484.CrystalFull.TransportCardinalFinite
import Q484.CrystalFull.TransportCechFinite
namespace Q484.CrystalFull
open Q484.JointCrystal Q484.Crystal IsLocalRing PowerSeries Matrix Filter
set_option maxHeartbeats 5000000
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype
theorem transportFiniteMixed (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (A B C D : WeierstrassCurve Ball) [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic]
    (ab : B.map (residue _) = A.map (residue _)) (cd : D.map (residue _) = C.map (residue _)) :
    letI := transport_ball_algebra p K
    letI := transportFiniteComplete (K:=K) p
    ∃ (φ : K →+* ℂ_[p]) (hφ : Isometry φ),
    (∀ a : ℚ_[p], φ (algebraMap ℚ_[p] K a) = algebraMap ℚ_[p] ℂ_[p] a) ∧
    ∃ (r : ℕ), Nat.card (ResidueField Ball) = p^r ∧
    ∃ (hball : ¬ IsUnit (p:Ball)) (W Z : WeierstrassCurve Ball)
      (_ : W.IsElliptic) (_ : Z.IsElliptic),
      W.map (residue _) = A.map (residue _) ∧ Z.map (residue _) = C.map (residue _) ∧
    ∃ S T, TransportLineIntrinsic A B S ∧ TransportLineIntrinsic C D T ∧
      TransportIntrinsicTangent A B S ∧ TransportIntrinsicTangent C D T ∧
      TransportMarkedLine p φ hφ A B S ∧ TransportMarkedLine p φ hφ C D T ∧
      (S⁻¹).det = 1 ∧ (T⁻¹).det = 1 ∧
      (∀ X, CrystalShortCompare p r A B W X ↔ X = S⁻¹) ∧
      (∀ Y, CrystalShortCompare p r C D Z Y ↔ Y = T⁻¹) ∧

    ∀ (x : transportCechH1 C →ₗ[Ball] transportCechH1 A)
      (y : transportCechH1 D →ₗ[Ball] transportCechH1 B),
    (∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let π := Ideal.Quotient.mk ((Ideal.span {(p:Ball)})^(n+1))
      ∃ G : TransportStandardDiagram (A.map π) (B.map π) (C.map π) (D.map π) (W.map π) (Z.map π),
        G.Lifts (cechLiftReduce π A C x) (cechLiftReduce π B D y) ∧
        G.Mixed (traceTransportPadicPD p (Ball ⧸ (Ideal.span {(p:Ball)})^(n+1))) (p^(n+1)) (p^(r*m))) →
    traceGauge (transportShortEntry D) * (cechLiftRows B D y).map emb * traceGauge (-transportShortEntry B) * S =
      T * (traceGauge (transportShortEntry C) * (cechLiftRows A C x).map emb * traceGauge (-transportShortEntry A)) := by
  letI := transport_ball_algebra p K
  letI := transportFiniteComplete (K:=K) p
  obtain ⟨τ⟩ := transportCardinalLift K (transportCardinalFinite p K)
  obtain ⟨r,card,hball,W,Z,hW,hZ,hw,hz,S,T,hs,ht,ds,dt,cs,ct,funct⟩ :=
    transportFiniteFunctor p A B C D ab cd
  obtain ⟨φ,hφ,hbase⟩ := transport_cp_isometry p K
  refine ⟨φ,hφ,hbase,r,card,hball,W,Z,hW,hZ,hw,hz,S,T,hs,ht,
    transportIntrinsicTangent p hs,transportIntrinsicTangent p ht,
    transportMarkedLine p φ hφ A B hs τ lattice uniform,
    transportMarkedLine p φ hφ C D ht τ lattice uniform,ds,dt,cs,ct,?_⟩
  intro x y natural
  apply funct
  filter_upwards [natural] with m hm
  intro l j k t n
  obtain ⟨G,lifts,pd⟩ := hm n
  exact transportStandardLevel l j k t hball n x y G lifts (TransportStandardDiagram.Augmented.toLocalPD G (TransportStandardDiagram.Mixed.toAugmented G pd))
#print axioms transportFiniteMixed
end
end Q484.CrystalFull
