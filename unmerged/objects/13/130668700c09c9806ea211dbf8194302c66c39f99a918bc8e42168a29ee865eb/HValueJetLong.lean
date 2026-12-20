import Q484.HeightFull.LongTorsionPoint
import Q484.HeightFull.HValueJetBounds
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull Q484.HeightDisk
set_option maxHeartbeats 1200000
variable {k F L : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    [NormedField L] [IsUltrametricDist L]

theorem jet_torsion_xyz_long (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e b)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (pos : 0 < N) (h : ¬ p ∣ N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (h1 : ‖g E.a₁‖ ≤ 1) (h2 : ‖g E.a₂‖ ≤ 1) (h3 : ‖g E.a₃‖ ≤ 1)
    (h4 : ‖g E.a₄‖ ≤ 1) (h6 : ‖g E.a₆‖ ≤ 1)
    (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :
    let x := affineCoords E.toAffine (jetLabelPoint e T) false
    let y := affineCoords E.toAffine (jetLabelPoint e T) true
    ‖g (x + E.b₂/12)‖ ≤ (p:ℝ)^2 ∧ ‖g (2*y+E.a₁*x+E.a₃)‖ ≤ 1 ∧ ‖g (b T)‖ ≤ (p:ℝ) := by
  classical
  apply jet_torsion_xyz D E e b law p g pos h card h1 h2 h3 h4 h6 _ T ht nt
  intro P kill np
  letI : Algebra F L := g.toAlgebra
  letI : CharZero L := ⟨by
    intro m n heq
    apply Nat.cast_injective (R := F)
    apply g.injective
    rw [map_natCast,map_natCast]; exact heq⟩
  let r : E.toAffine.Point →+ (E.map g).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId F L)
  have inj : Function.Injective r :=
    WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F L)
  have nz : r (jetLabelPoint e P) ≠ 0 := by
    rw [jetLabelPoint_val e P kill]
    intro he
    have eq : e.symm ⟨P,kill⟩ = 0 := Subtype.ext (inj (he.trans (map_zero r).symm))
    exact np (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have mul : N • r (jetLabelPoint e P) = 0 := by
    rw [← map_nsmul,jetLabelPoint_val e P kill,(e.symm ⟨P,kill⟩).property,map_zero]
  have unit : ‖(N:L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr h)
  have coord (U : E.toAffine.Point) :
      affineCoords (E.map g).toAffine (r U) false = g (affineCoords E.toAffine U false) := by
    cases U with
    | zero => exact (map_zero g).symm
    | some _ _ _ => rfl
  rw [← coord]
  exact torsion_long_integral (E.map g).toAffine h1 h2 h3 h4 h6 _ nz N mul unit
#print axioms jet_torsion_xyz_long
end Q484.Height

