import JActualHeightIntegralProjection
import JActualHeightProjectedRegulator
namespace Q484.Height
open IsLocalRing
set_option maxHeartbeats 4800000

theorem actualLiftedRegulator {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    {L : Type} [Field L] [Algebra ℚ_[p] L]
    (N : Submodule ℤ_[p] (I → ℤ_[p])) (a : ℕ)
    (cover : ∀ z : I → ℤ_[p], (p : ℤ_[p]) ^ a • z ∈ N)
    (projection : M ≃ₗ[ℤ_[p]] N) (b : Module.Basis I ℤ_[p] M)
    (G : Matrix I I ℚ_[p]) :
    ∃ B : Matrix I I ℤ, ∃ c : Module.Basis I ℤ_[p] M,
      (∀ i, ∀ x : M, (projection x : I → ℤ_[p]) = (fun j => (B j i : ℤ_[p])) ↔ x = c i) ∧
      (B.map (Int.castRingHom ℚ)).det ≠ 0 ∧
      let D := B.map (Int.castRingHom ℚ_[p])
      let H := D.transpose * G * D
      B.det ≠ 0 ∧ (H.det = 0 ↔ G.det = 0) ∧
        ∃ (q : ℚ) (u : ℤ_[p]ˣ),
          (H.map (algebraMap ℚ_[p] L)).det =
            algebraMap ℚ_[p] L (((u : ℤ_[p]) : ℚ_[p]) * ((B.det : ℚ_[p]) ^ 2 * q)) := by
  obtain ⟨B,c,hc⟩ := actualLiftedIntegerBasis N a cover projection b
  have hp : residue ℤ_[p] (p : ℤ_[p]) = 0 := by
    by_contra h
    have hu := (residue_ne_zero_iff_isUnit _).mp h
    have bad := hu.map (PadicInt.toZModPow 1)
    rw [map_natCast] at bad
    have zero : (p : ZMod (p^1)) = 0 := by
      exact (congrArg (fun n : ℕ => (n : ZMod (p^1))) (pow_one p).symm).trans (ZMod.natCast_self (p^1))
    rw [zero] at bad
    exact bad.ne_zero rfl
  have approx : ∀ i, ∃ z : I → ℤ_[p],
      (fun j => (B j i : ℤ_[p])) - ((c.map projection) i : I → ℤ_[p]) =
        (p : ℤ_[p]) ^ (a + 1) • z := by
    intro i
    refine ⟨0,?_⟩
    change (fun j => (B j i : ℤ_[p])) - (projection (c i) : I → ℤ_[p]) = _
    rw [(hc i (c i)).mpr rfl, sub_self, smul_zero]
  have result := actualProjectedRegulator (L := L) N a cover (c.map projection) B G approx
    (residue ℤ_[p]) hp
  refine ⟨B,c,hc,?_,result⟩
  change ((Int.castRingHom ℚ).mapMatrix B).det ≠ 0
  rw [← (Int.castRingHom ℚ).map_det B]
  exact Int.cast_ne_zero.mpr result.1
end Q484.Height

