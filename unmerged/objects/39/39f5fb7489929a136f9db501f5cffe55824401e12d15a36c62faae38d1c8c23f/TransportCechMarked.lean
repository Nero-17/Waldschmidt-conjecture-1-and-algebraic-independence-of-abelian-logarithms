import Q484.CrystalFull.TransportMarkedLine
import Q484.CrystalFull.TransportCechFinite
namespace Q484.CrystalFull
open Q484.JointCrystal Q484.Crystal IsLocalRing PowerSeries Matrix Filter
set_option maxHeartbeats 5000000
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype
theorem transportCechMarked (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K]
    (τ : K →+* ℂ) (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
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
    ∀ X Y : Matrix (Fin 2) (Fin 2) Ball,
    (∀ᶠ m : ℕ in atTop, ∀ n : ℕ, TransportCechCertificate p (r*m) A B C D W Z n X Y) →
    traceGauge (transportShortEntry D) * Y.map emb * traceGauge (-transportShortEntry B) * S =
      T * (traceGauge (transportShortEntry C) * X.map emb * traceGauge (-transportShortEntry A)) := by
  letI := transport_ball_algebra p K
  letI := transportFiniteComplete (K:=K) p
  obtain ⟨r,card,hball,W,Z,hW,hZ,hw,hz,S,T,hs,ht,ts,tt,ds,dt,cs,ct,funct⟩ :=
    transportCechTangent p A B C D ab cd
  obtain ⟨φ,hφ,hbase⟩ := transport_cp_isometry p K
  exact ⟨φ,hφ,hbase,r,card,hball,W,Z,hW,hZ,hw,hz,S,T,hs,ht,ts,tt,
    transportMarkedLine p φ hφ A B hs τ lattice uniform,
    transportMarkedLine p φ hφ C D ht τ lattice uniform,ds,dt,cs,ct,funct⟩
#print axioms transportCechMarked
end
end Q484.CrystalFull
