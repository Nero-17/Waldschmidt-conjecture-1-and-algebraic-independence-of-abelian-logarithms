import Q484.Katz.Entry77FullIncoming
import Q484.Katz.Entry77SharedActual
import Q484.CrystalFull.JetModelBall
open Q484.Upper Q484.Stopping Q484.Height.MarkedProjection Q484.HeightFull Q484.Height.ComplexFactor 
open Q484.Height Q484.Signed
namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Readout
open Q484.JointCrystal Q484.Criterion Q484.HeightGrid MvPolynomial Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext Q484.Tensor
open scoped Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

open Q484.Mixed Q484.Local Q484.Spectral Q484.MovingCompare
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open scoped Q484.Signed.Direct
attribute [local instance] primeFact weierstrassAction

open IsLocalRing
theorem entry77FullGood {F K : Type} [Field F] [NormedField K] [IsUltrametricDist K] [Algebra F K]
    (E : WeierstrassCurve F) (H : WeierstrassCurve (traceTransportBall K)) [he : H.IsElliptic]
    (eq : H.map (traceTransportBall K).subtype = E.map (algebraMap F K)) :
    E.IsElliptic ∧ ‖algebraMap F K E.Δ‖ = 1 := by
  have hn : ‖algebraMap F K E.Δ‖ = 1 := by
    rw [← WeierstrassCurve.map_Δ, ← eq, WeierstrassCurve.map_Δ]
    exact (jetModelBall_isUnit_iff H.Δ).mp H.isUnit_Δ
  refine ⟨⟨isUnit_iff_ne_zero.mpr ?_⟩,hn⟩
  intro hz
  simp [hz] at hn

theorem entry77FullIntrinsic {d : ℕ} {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [Algebra F K]
    (E₀ E₁ : WeierstrassCurve F) (Bp : Matrix (Fin 2) (Fin 2) K)
    (index : Fin d ≃ Letter Unit) (fixedCols : Fin 2 → F)
    (a : Fin (d+1) → Q484.Height.MarkedProjection.Frame Entry77Labels F)
    [IsAlgClosed K] (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (ℓ : ℕ) [hlp : Fact ℓ.Prime] (hπ : ‖(ℓ:K)‖ = (ℓ:ℝ)⁻¹)
    [NormedAlgebra ℚ_[ℓ] K] [IsScalarTower ℚ F K]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic] [H'.IsElliptic]
    (eq₀ : H.map (traceTransportBall K).subtype = E₀.map (algebraMap F K))
    (eq₁ : H'.map (traceTransportBall K).subtype = E₁.map (algebraMap F K))
    (res : H'.map (residue _) = H.map (residue _))
    (hdet : Bp.det = 1)
    (uniq : ∀ C : Matrix (Fin 2) (Fin 2) K, C.det = 1 ∧ TransportLineIntrinsic H H' C⁻¹ → C = Bp) :
    Entry77FullIncoming E₀ E₁ Bp index fixedCols a ℓ hπ := by
  obtain ⟨he₀,good⟩ := entry77FullGood E₀ H eq₀
  have he₁ := (entry77FullGood E₁ H' eq₁).1
  let ξ₀ : Fin 2 → Fin (d+1) → Fin 2 → K := fun i j =>
    ![algebraMap F K ((a j).z (some (),i)),algebraMap F K ((a j).t (some (),i))]
  apply entry77FullIncoming E₀ E₁ Bp index fixedCols a ℓ hπ
  refine entry77FullShear E₀ E₁ Bp index fixedCols a lattice uniform ℓ hπ good ξ₀ (fun _ _ => rfl) ?_ hdet
  exact entry77SharedActual (σ:=Fin (d+1)) ℓ ‖ξ₀‖ E₀ (fun _ : Unit => E₁)
    H (fun _ => H') eq₀ (fun _ => eq₁) (fun _ => res) (fun _ => Bp) (fun _ => uniq)
#print axioms entry77FullIntrinsic
end Q484.Katz
