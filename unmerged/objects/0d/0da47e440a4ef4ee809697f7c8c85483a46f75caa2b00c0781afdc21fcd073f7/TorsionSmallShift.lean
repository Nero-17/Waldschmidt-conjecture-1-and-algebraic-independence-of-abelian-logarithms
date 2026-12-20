import Q484.HeightFull.HValueJetBounds
import Q484.HeightFull.SmallJetInitial
import Q484.HeightFull.HValueCommonLaw
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull Q484.HeightDisk
set_option maxHeartbeats 1200000
variable {k F L : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    [NormedField L] [CompleteSpace L] [CharZero L] [IsUltrametricDist L]

theorem torsionSmallShift (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e b)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (pos : 0 < N) (h : ¬ p ∣ N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (h1 : ‖g E.a₁‖ ≤ 1) (h2 : ‖g E.a₂‖ ≤ 1) (h3 : ‖g E.a₃‖ ≤ 1)
    (h4 : ‖g E.a₄‖ ≤ 1) (h6 : ‖g E.a₆‖ ≤ 1)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → ‖g (affineCoords E.toAffine (jetLabelPoint e P) false)‖ ≤ 1)
    (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :
    let x := affineCoords E.toAffine (jetLabelPoint e T) false
    let y := affineCoords E.toAffine (jetLabelPoint e T) true
    let X := g (x + E.b₂/12)
    let Y := g (2*y+E.a₁*x+E.a₃)
    let B := g (b T)
    ∀ {u v g₂ : L}, ‖g₂ / 2‖ ≤ (p:ℝ)^6 → ‖u‖ ≤ ((p:ℝ)^6)⁻¹ → ‖v‖ ≤ (p:ℝ)^2 →
    ‖jetShift (initialX X Y B g₂) u 0‖ ≤ (p:ℝ)^2 ∧
    ‖jetShift (initialY X Y B g₂) u 0‖ ≤ (p:ℝ)^2 ∧
    ‖jetShiftB (initialB X Y B g₂) u v 0‖ ≤ (p:ℝ)^2 := by
  intro x y X Y B u v g₂ hg hu hv
  obtain ⟨hX,hY,hB⟩ := jet_torsion_xyz D E e b law p g pos h card h1 h2 h3 h4 h6 hx T ht nt
  obtain ⟨jet,i,j,k⟩ := initial_spec X Y B g₂
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  exact smallJetInitial p jet (by rw [i]; exact hX)
    (by rw [j]; exact hY.trans (one_le_pow₀ hp1))
    (by rw [k]; exact hB.trans (le_self_pow₀ hp1 (by decide))) hg hu hv
#print axioms torsionSmallShift
end Q484.Height
