import Q484.JointCrystal.ManyRealCostVertical
namespace Q484.JointCrystal
open WeierstrassCurve.Affine Q484.Crystal
set_option maxHeartbeats 1900000
variable {O L k : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Field L] [DecidableEq L] [Algebra O L] [IsFractionRing O L] [Field k]
    (r : O →+* k) (W : WeierstrassCurve O) [(W.map r).IsElliptic]
local notation "ι" => algebraMap O L

theorem many_real_cost_y (x : O) (y : L) (h : (W.map ι).toAffine.Nonsingular (ι x) y) :
    ∃ t : O, ι t = y := by
  apply many_real_cost_quadratic (W.a₁*x+W.a₃) (-(x^3+W.a₂*x^2+W.a₄*x+W.a₆))
  simp only [map_add,map_mul,map_neg,map_pow]
  have e := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.map] at e
  linear_combination e

theorem many_real_cost_injective (N : ℕ)
    (integral : ∀ P : (W.map ι).toAffine.Point, P ≠ 0 → N • P = 0 →
      ∃ a : O, ι a = affineCoords _ P false)
    (P Q : (W.map ι).toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ht : N • P = 0) (hu : N • Q = 0)
    (same : ∀ b : Bool, ∀ a c : O, ι a = affineCoords _ P b →
      ι c = affineCoords _ Q b → r a = r c) : P = Q := by
  obtain ⟨x,hx⟩ := integral P hp ht
  obtain ⟨u,hu'⟩ := integral Q hq hu
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d f =>
      change ι x = a at hx
      change ι u = c at hu'
      subst a c
      obtain ⟨y,rfl⟩ := many_real_cost_y W x b h
      obtain ⟨v,rfl⟩ := many_real_cost_y W u d f
      have ex := same false x u rfl rfl
      have ey := same true y v rfl rfl
      by_contra ne
      let z := W.toAffine.negY u v
      have ez : ι z = (W.map ι).toAffine.negY (ι u) (ι v) := by
        simp [z,negY,WeierstrassCurve.map]
      have er : r y = (W.map r).toAffine.negY (r u) (r z) := by
        simp [z,negY,WeierstrassCurve.map,ey]
        <;> ring
      have other : (W.map ι).toAffine.Nonsingular (ι u) (ι z) := by
        rw [ez]; exact (nonsingular_neg ..).mpr f
      have hn : ¬ (ι x = ι u ∧ ι y = (W.map ι).toAffine.negY (ι u) (ι z)) := by
        rw [ez,negY_negY]
        exact fun e => ne (Point.some.injEq .. |>.mpr e)
      have hz : (Point.some _ _ other) = -Point.some _ _ f := by
        rw [Point.neg_some,Point.some.injEq]; exact ⟨rfl,ez⟩
      obtain ⟨t,he⟩ := integral (Point.some _ _ h + Point.some _ _ other)
        (by rw [hz,← sub_eq_add_neg]; exact sub_ne_zero.mpr ne)
        (by rw [hz,smul_add,smul_neg,ht,hu,neg_zero,add_zero])
      rw [Point.add_some hn] at he
      let s := (W.map ι).toAffine.slope (ι x) (ι u) (ι y) (ι z)
      change ι t = (W.map ι).toAffine.addX (ι x) (ι u) s at he
      obtain ⟨m,hm⟩ := many_real_cost_quadratic W.a₁ (-(W.a₂+x+u+t)) s (by
        simp only [map_neg,map_add,he,addX,WeierstrassCurve.map]
        ring)
      exact many_real_cost_vertical r W x y u z m h other hn hm ex er
end Q484.JointCrystal
