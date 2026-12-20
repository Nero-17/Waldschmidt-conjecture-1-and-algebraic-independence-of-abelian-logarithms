import Q484.HeightFull.HValueCoset
import Q484.CrystalFull.JetModelSlopePeriod

namespace Q484.Height
open Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 1200000
variable {k F L : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    [NormedField L] [IsUltrametricDist L]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e b)
include law

theorem jet_slope_sq (P T : D.toAffine.Point) (hp : N • P = 0) (ht : N • T = 0)
    (np : P ≠ 0) (nt : T ≠ 0) (ne : P ≠ T) (nn : P ≠ -T) :
    let x := fun U => affineCoords E.toAffine (jetLabelPoint e U) false + E.b₂/12
    (b P + b T - b (P+T))^2 = x P + x T + x (P+T) := by
  have sep := (trace_slope_coordinate D.toAffine T P nt np ne nn).symm
  have dif := jetModelSlope_sep D E e P T hp ht np nt sep
  have nz (U : D.toAffine.Point) (h : N • U = 0) (n : U ≠ 0) : jetLabelPoint e U ≠ 0 := by
    rw [jetLabelPoint_val e U h]
    intro he
    have eq : e.symm ⟨U,h⟩ = 0 := Subtype.ext he
    exact n (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have add : jetLabelPoint e (P+T) = jetLabelPoint e P + jetLabelPoint e T := by
    have hs : N • (P+T) = 0 := by rw [nsmul_add,hp,ht,add_zero]
    rw [jetLabelPoint_val e _ hp,jetLabelPoint_val e _ ht,jetLabelPoint_val e _ hs]
    exact congrArg Subtype.val (map_add e.symm ⟨P,hp⟩ ⟨T,ht⟩)
  have opp : jetLabelPoint e P ≠ -jetLabelPoint e T := fun ho =>
    dif.symm ((trace_slope_coordinate_iff E.toAffine _ _ (nz T ht nt) (nz P hp np)).mpr (.inr ho))
  have sum := (trace_slope_ball_sum E.toAffine _ _ (nz P hp np) (nz T ht nt) opp).1
  obtain ⟨u,v,r,s,t,h₁,h₂,h₃,h₄⟩ := law P T hp ht np nt sep
  have eq : b P + b T - b (P+T) = t - r - s := by linear_combination h₁ + h₂ - h₃
  dsimp only
  rw [eq,h₄,add,sum]
  have hc := trace_period_change E.toAffine _ (affineCoords E.toAffine (jetLabelPoint e P) true)
    _ (affineCoords E.toAffine (jetLabelPoint e T) true) dif
  rw [hc]
  ring

theorem jet_torsion_b_bound (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (pos : 0 < N) (h : ¬ p ∣ N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (hx : ∀ P, N • P = 0 → P ≠ 0 →
      ‖g (affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12)‖ ≤ (p:ℝ)^2)
    (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) : ‖g (b T)‖ ≤ (p:ℝ) :=
  torsion_b_coset p g (fun U => affineCoords E.toAffine (jetLabelPoint e U) false + E.b₂/12)
    b N pos h card hx (jet_slope_sq D E e b law) T ht nt
#print axioms jet_torsion_b_bound
end Q484.Height
