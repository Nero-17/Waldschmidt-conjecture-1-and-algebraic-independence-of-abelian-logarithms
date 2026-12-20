import Q484.HeightFull.HValueJetLong
import Q484.HeightFull.TowerDivision
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull Q484.HeightDisk
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {N : ℕ}

theorem jetLabelPoint_refl (P : G) (kill : N • P = 0) :
    jetLabelPoint (AddEquiv.refl (killedBy N G)) P = P :=
  jetLabelPoint_val _ P kill

theorem jet_card_split (f : G →+ H) (inj : Function.Injective f)
    (split : ∀ Q : H, N • Q = 0 → ∃ P : G, f P = Q)
    (card : Nat.card (killedBy N H) = N^2) :
    Nat.card {P : G // N • P = 0} = N^2 := by
  have bij : Function.Bijective (torsionProjection N f) := by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    intro Q
    obtain ⟨P,hP⟩ := split Q Q.property
    have hp : N • P = 0 := by
      apply inj
      rw [map_nsmul,hP,map_zero]
      exact Q.property
    exact ⟨⟨P,hp⟩,Subtype.ext hP⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).trans card

variable {F L : Type} [Field F] [DecidableEq F] [CharZero F]
    [NormedField L] [IsUltrametricDist L]
theorem jet_torsion_xyz_refl (M : WeierstrassCurve F)
    (b : M.toAffine.Point → F)
    (law : JetModelSlopeLaw M M (AddEquiv.refl (killedBy N M.toAffine.Point)) b)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (pos : 0 < N) (h : ¬ p ∣ N)
    (card : Nat.card (killedBy N M.toAffine.Point) = N^2)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (P : M.toAffine.Point) (kill : N • P = 0) (nz : P ≠ 0) :
    let x := affineCoords M.toAffine P false
    let y := affineCoords M.toAffine P true
    ‖g (x + M.b₂/12)‖ ≤ (p:ℝ)^2 ∧ ‖g (2*y+M.a₁*x+M.a₃)‖ ≤ 1 ∧ ‖g (b P)‖ ≤ (p:ℝ) := by
  have bound := jet_torsion_xyz_long M M _ b law p g pos h card h1 h2 h3 h4 h6 P kill nz
  rw [jetLabelPoint_refl P kill] at bound
  exact bound
#print axioms jetLabelPoint_refl
#print axioms jet_card_split
#print axioms jet_torsion_xyz_refl
end Q484.Height
