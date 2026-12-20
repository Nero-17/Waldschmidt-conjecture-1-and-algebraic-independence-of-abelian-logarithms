import Q484.HeightFull.MarkedCurveRatio
import Q484.HeightComplex.MarkedPhysicalGalois
import Q484.HeightComplex.PoleOrbit
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
variable {L F I Z E Cp : Type} [Field L] [Field F] [Algebra L F] [DecidableEq F]
  [LinearOrder I] [AddCommGroup Z] [AddCommGroup E] {K : I → Type}
  [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem markedOrbitReceive (q : ℕ) [hq : Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
    (σ : F →+* Cp) {N d : ℕ} [NeZero N] (cop : ¬ q ∣ N)
    (idx : Fin d ≃ Col I (PairIndex I)) (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N E ≃+ ZMod N × ZMod N)
    (W : WeierstrassCurve.Affine L) (base : Z → I → E) (mark : ∀ i, K i → E)
    (aff : E → Point (W.baseChange F))
    (vec : ZMod N → Z → (Bool → Fin 2 → E) → Idx → F)
    (tor : ZMod N → Z → (Bool → Fin 2 → E) → ∀ i, Labels K i → F)
    (C B U : ℝ) (hc : 0 ≤ C) (x : Multiplicative (Fin d → ZMod N)) :
    let row := hpOrbitInput Q basis β idx x
    let coords := gridPhysicalFamily W base mark aff ZMod.val N vec tor
    let a := coords row.1 row.2.1 row.2.2
    let ok := Good (combined (base row.2.1) row.2.2) (marks mark)
    (ok → ∀ z, markedCurveOutputs a z → ‖σ z‖ ≤ exp C) →
    (ok → ∀ i, ‖σ (vec row.1 row.2.1 row.2.2 i)‖ ≤ exp B) →
    (ok → ∀ i j, ‖σ (a.Y i j)‖ ≤ exp U ∧ ‖σ ((a.Y i j)⁻¹)‖ ≤ exp U) →
    ∀ l, ‖σ (ratio (orbitProjectiveGrid Q basis β idx 1
      (projection base mark coords) x) l)‖ ≤ exp (max C (max B U)) := by
  intro row coords a ok curve hv hu
  have pa : orbitProjectiveGrid Q basis β idx 1 (projection base mark coords) x = point ok a := by
    dsimp only [orbitProjectiveGrid]
    rw [one_zsmul]
    rfl
  rw [pa]
  have hh := hc.trans (le_max_left C (max B U))
  refine markedCurveRatioPlace a (fun z => ‖σ z‖) (by simp) (by simp) _ hh ?_ ?_ ?_ ?_
  · intro _
    change ‖σ ((row.1.val:F)/N)‖ ≤ _
    have hn : ‖(N:Cp)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[q] Cp) N,norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr (hq.out.coprime_iff_not_dvd.mpr cop)
    rw [map_div₀,map_natCast,map_natCast,norm_div,hn,div_one]
    exact (IsUltrametricDist.norm_natCast_le_one Cp _).trans (one_le_exp hh)
  · exact fun h i => (hv h i).trans (exp_le_exp.mpr ((le_max_left B U).trans (le_max_right _ _)))
  · exact fun h z hz => (curve h z hz).trans (exp_le_exp.mpr (le_max_left _ _))
  · exact fun h i j => ⟨U,(le_max_right B U).trans (le_max_right _ _),hu h i j⟩
#print axioms markedOrbitReceive
end Q484.HeightFull
