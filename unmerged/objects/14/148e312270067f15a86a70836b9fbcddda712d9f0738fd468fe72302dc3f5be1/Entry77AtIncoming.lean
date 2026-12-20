import Q484.Katz.Entry77FullIntrinsic
import Q484.Katz.Entry77AtFrames
import Q484.Katz.Entry77ModelField
import Q484.Katz.Entry77AtChosen
import Q484.Katz.Entry77PotentialDense
import Q484.Katz.PointEnd
namespace Q484.Katz
open Q484.JointCrystal Q484.Signed Q484.HeightFull Q484.Upper Q484.Division
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Filter Topology IsLocalRing WeierstrassCurve Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]

/-- The base L is already algebraically closed. The integrality input is the
classical theorem for all CM elliptic curves over L. -/
theorem entry77_at_incoming [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (prime : ℕ) [Fact prime.Prime] (hπ : ‖(prime:K)‖ = (prime:ℝ)⁻¹) (t₀ : L)
    [NormedAlgebra ℚ_[prime] K]
    [(legendreShiftModel t₀).IsElliptic]
    (cm : ¬ Function.Surjective (Int.cast : ℤ → geometricEnd (legendreShiftModel t₀).toAffine))
    (integral : ∀ (W : WeierstrassCurve L) [W.IsElliptic],
      ¬ Function.Surjective (Int.cast : ℤ → geometricEnd W.toAffine) → IsIntegral ℤ W.j)
    (dense : DenseRange (algebraMap L K))
    (good : ∀ (W : WeierstrassCurve L) [W.IsElliptic], ‖algebraMap L K W.j‖ ≤ 1 →
      potentialGood (W.map (algebraMap L K))) :
    ∃ (H : WeierstrassCurve (traceTransportBall K)) (_ : H.IsElliptic) (v : VariableChange L),
    H.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel (algebraMap L K t₀) ∧
    ∀ᶠ z in 𝓝 (algebraMap L K t₀),
    ∃ H' : WeierstrassCurve (traceTransportBall K),
    H'.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel z ∧
    H'.map (residue _) = H.map (residue _) ∧ H'.IsElliptic ∧
    ∃ B : Matrix (Fin 2) (Fin 2) K, (B.det = 1 ∧ TransportLineIntrinsic H H' B⁻¹) ∧
    (∀ C : Matrix (Fin 2) (Fin 2) K, C.det = 1 ∧ TransportLineIntrinsic H H' C⁻¹ → C = B) ∧
    ∀ t : L, algebraMap L K t = z →
    (∃ F : IntermediateField ℚ L, FiniteDimensional ℚ F ∧
      ∃ W₀ W : WeierstrassCurve F,
        W₀.map (algebraMap F L) = v • legendreShiftModel t₀ ∧
        W.map (algebraMap F L) = v • legendreShiftModel t ∧
        ∀ [alg : Algebra F K] [@IsScalarTower F L K (inferInstance : Algebra F L).toSMul (inferInstance : Algebra L K).toSMul alg.toSMul] [@IsScalarTower ℚ F K (inferInstance : Algebra ℚ F).toSMul alg.toSMul (inferInstance : Algebra ℚ K).toSMul],
        ∀ [NumberField F] {d : ℕ} (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
        (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F),
        Entry77FullIncoming W₀ W B index fixedCols a prime hπ) ∧
    ∀ e : L,
    Entry77Pure L prime B →
    let D := entry77JetD (z - algebraMap L K t₀) (algebraMap L K t₀)
    let x := entry77X (z - algebraMap L K t₀) (algebraMap L K t₀)
    ∀ f g : entry77Ring (z - algebraMap L K t₀), D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center (z - algebraMap L K t₀) f = 1 → entry77Center (z - algebraMap L K t₀) g = 0 →
    entry77Center (z - algebraMap L K t₀) (D f) = algebraMap L K e → entry77Center (z - algebraMap L K t₀) (D g) = 1 →
    entry77Endpoint (z - algebraMap L K t₀) f * entry77Endpoint (z - algebraMap L K t₀) (D g) - entry77Endpoint (z - algebraMap L K t₀) g * entry77Endpoint (z - algebraMap L K t₀) (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint (z - algebraMap L K t₀) f,entry77Endpoint (z - algebraMap L K t₀) g;
        entry77Endpoint (z - algebraMap L K t₀) (D f),entry77Endpoint (z - algebraMap L K t₀) (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  obtain ⟨H,goodH,v,h,near⟩ := entry77_at_ball (K:=K) prime t₀
    (integral (legendreShiftModel t₀) cm) (entry77_potential_dense dense good)
  refine ⟨H,goodH,v,h,?_⟩
  filter_upwards [near] with z hz
  obtain ⟨H',hm,hr,hell,B,hB,uniq,main⟩ := hz
  refine ⟨H',hm,hr,hell,B,hB,uniq,?_⟩
  intro t ht
  constructor
  · rw [← ht] at hm
    obtain ⟨F,dim,W₀,W,a,b,tower⟩ := entry77ModelFieldTower (K:=K)
      (v • legendreShiftModel t₀) (v • legendreShiftModel t)
    refine ⟨F,dim,W₀,W,a,b,?_⟩
    intro alg tw qt nf d index fixedCols cols
    obtain ⟨a',b'⟩ := @tower alg tw
    exact entry77FullIntrinsic W₀ W B index fixedCols cols lattice uniform prime hπ H H'
      ((entry77SharedLegendre t₀ H v h).trans a'.symm)
      ((entry77SharedLegendre t H' v hm).trans b'.symm) hr hB.1 uniq
  · intro e pure
    exact main t e ht pure
#print axioms entry77_at_incoming
end Q484.Katz



