import Q484.CrystalFull.TransportModelGridFixed20
import Q484.CrystalFull.TransportModelGridFarRow20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 8500000
theorem pdModelGridJoint20 (R : Type u) [CommRing R]
    {A B C T B₀ B₁ B₂ C₀ C₁ C₂ T₀ T₁ : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing T]
    [CommRing B₀] [CommRing B₁] [CommRing B₂]
    [CommRing C₀] [CommRing C₁] [CommRing C₂] [CommRing T₀] [CommRing T₁]
    [Algebra A B] [Algebra A C] [Algebra A T]
    [Algebra B B₀] [Algebra B B₁] [Algebra B B₂]
    [Algebra C C₀] [Algebra C C₁] [Algebra C C₂]
    [Algebra T T₀] [Algebra T T₁]
    (a b : A) (hab : IsCoprime a b)
    [IsLocalization.Away a B] [IsLocalization.Away b C] [IsLocalization.Away (a*b) T]
    (l : B →ₐ[A] T) (r : C →ₐ[A] T)
    (c d : A) (hcd : IsCoprime c d)
    [IsLocalization.Away (algebraMap A B c) B₀] [IsLocalization.Away (algebraMap A B d) B₁]
    [IsLocalization.Away (algebraMap A B c * algebraMap A B d) B₂]
    (i : B₀ →ₐ[B] B₂) (j : B₁ →ₐ[B] B₂)
    [IsLocalization.Away (algebraMap A C c) C₀] [IsLocalization.Away (algebraMap A C d) C₁]
    [IsLocalization.Away (algebraMap A C c * algebraMap A C d) C₂]
    (k : C₀ →ₐ[C] C₂) (m : C₁ →ₐ[C] C₂)
    [IsLocalization.Away (algebraMap A T c) T₀] [IsLocalization.Away (algebraMap A T d) T₁]
    [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra R B₀] [Algebra R B₁] [Algebra R C₀] [Algebra R C₁]
    [IsScalarTower R A B] [IsScalarTower R A C]
    [IsScalarTower R B B₀] [IsScalarTower R B B₁]
    [IsScalarTower R C C₀] [IsScalarTower R C C₁]
    {X Y : Type u} [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y]
    [Algebra X A] [Algebra Y A] [IsScalarTower R X A] [IsScalarTower R Y A]
    [Algebra R B₂] [Algebra R C₂] [Algebra R T₀] [Algebra R T₁]
    [IsScalarTower R B B₂] [IsScalarTower R C C₂]
    (p : B₀ →ₐ[R] T₀) (s : C₀ →ₐ[R] T₀) (q : B₁ →ₐ[R] T₁) (t : C₁ →ₐ[R] T₁)
    (hp : ∀ u, algebraMap T T₀ (l u) = p (algebraMap B B₀ u))
    (hs : ∀ u, algebraMap T T₀ (r u) = s (algebraMap C C₀ u))
    (hq : ∀ u, algebraMap T T₁ (l u) = q (algebraMap B B₁ u))
    (ht : ∀ u, algebraMap T T₁ (r u) = t (algebraMap C C₁ u))
    (P : TraceCechBasis R X Y A) (α : Ω[X⁄R]) (β : Ω[Y⁄R])

    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (v : R × R)
    {J₀ J₁ J₂ J₃ : Type u}
    (E₀ : PrimitiveSystem R W.CoordinateRing B₀ J₀)
    (E₁ : PrimitiveSystem R (pdAffineIntersection W) B₁ J₁)
    (E₂ : PrimitiveSystem R (pdAffineIntersection W) C₀ J₂)
    (E₃ : PrimitiveSystem R (pdInfinityRing W) C₁ J₃)
    (i₀ j₀ : J₀) (i₁ j₁ : J₁) (i₂ j₂ : J₂) (i₃ j₃ : J₃)
    (s₀ t₀ : B₀) (s₁ t₁ : B₁) (s₂ t₂ : C₀) (s₃ t₃ : C₁)
    {I : Ideal R} (g : DividedPowers I) {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)
    {K₀ : Ideal B₀} {d₀ : DividedPowers K₀} {n₀ : (N : B₀) = 0}
    (P₀ : TraceChartSystem E₀ K₀ d₀ pos n₀)
    {K₁ : Ideal B₁} {d₁ : DividedPowers K₁} {n₁ : (N : B₁) = 0}
    (P₁ : TraceChartSystem E₁ K₁ d₁ pos n₁)
    (g₁ : g.IsDPMorphism d₁ (algebraMap R B₁))
    {K₂ : Ideal C₀} {d₂ : DividedPowers K₂} {n₂ : (N : C₀) = 0}
    (P₂ : TraceChartSystem E₂ K₂ d₂ pos n₂)
    (g₂ : g.IsDPMorphism d₂ (algebraMap R C₀))
    {K₃ : Ideal C₁} {d₃ : DividedPowers K₃} {n₃ : (N : C₁) = 0}
    (P₃ : TraceChartSystem E₃ K₃ d₃ pos n₃)
    {J₄ : Type u} (E₄ : PrimitiveSystem R (pdAffineIntersection W) B₂ J₄)
    {K₄ : Ideal B₂} {d₄ : DividedPowers K₄} {n₄ : (N : B₂) = 0}
    (P₄ : TraceChartSystem E₄ K₄ d₄ pos n₄)
    {J₅ : Type u} (E₅ : PrimitiveSystem R (pdAffineIntersection W) C₂ J₅)
    {K₅ : Ideal C₂} {d₅ : DividedPowers K₅} {n₅ : (N : C₂) = 0}
    (P₅ : TraceChartSystem E₅ K₅ d₅ pos n₅)
    {J₆ : Type u} (E₆ : PrimitiveSystem R (pdAffineIntersection W) T₀ J₆)
    {K₆ : Ideal T₀} {d₆ : DividedPowers K₆} {n₆ : (N : T₀) = 0}
    (P₆ : TraceChartSystem E₆ K₆ d₆ pos n₆)
    {J₇ : Type u} (E₇ : PrimitiveSystem R (pdAffineIntersection W) T₁ J₇)
    {K₇ : Ideal T₁} {d₇ : DividedPowers K₇} {n₇ : (N : T₁) = 0}
    (P₇ : TraceChartSystem E₇ K₇ d₇ pos n₇)
    (hp₄ : d₀.IsDPMorphism d₄ (i.restrictScalars R).toRingHom) (hq₄ : d₁.IsDPMorphism d₄ (j.restrictScalars R).toRingHom)
    (a₄ b₄ c₄ : J₄)
    (hi₄ : (i.restrictScalars R).comp (E₀.f i₀) = (E₄.f a₄).comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)))
    (hj₄ : (i.restrictScalars R).comp (E₀.f j₀) = (E₄.f b₄).comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)))
    (hk₄ : (j.restrictScalars R).comp (E₁.f i₁) = E₄.f a₄) (hm₄ : (j.restrictScalars R).comp (E₁.f j₁) = E₄.f c₄)
    (hs₄ : (i.restrictScalars R) s₀ = (j.restrictScalars R) s₁)
    (split₄ : let z := ((traceTransportBasis W).vector v).val
               let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
               (i.restrictScalars R) t₀ - (j.restrictScalars R) t₁ = E₄.f b₄ z.2 - E₄.integral b₄ c₄ ω)
    (hp₅ : d₃.IsDPMorphism d₅ (m.restrictScalars R).toRingHom) (hq₅ : d₂.IsDPMorphism d₅ (k.restrictScalars R).toRingHom)
    (a₅ b₅ c₅ : J₅)
    (hi₅ : (m.restrictScalars R).comp (E₃.f i₃) = (E₅.f c₅).comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)))
    (hj₅ : (m.restrictScalars R).comp (E₃.f j₃) = (E₅.f b₅).comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)))
    (hk₅ : (k.restrictScalars R).comp (E₂.f j₂) = E₅.f a₅) (hm₅ : (k.restrictScalars R).comp (E₂.f i₂) = E₅.f c₅)
    (hs₅ : (m.restrictScalars R) s₃ = (k.restrictScalars R) s₂)
    (split₅ : let z := ((traceTransportBasis W).vector v).val
               let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
               (k.restrictScalars R) t₂ - (m.restrictScalars R) t₃ = E₅.f a₅ z.2 - E₅.integral a₅ b₅ ω)
    (hp₆ : d₀.IsDPMorphism d₆ p.toRingHom) (hq₆ : d₂.IsDPMorphism d₆ s.toRingHom)
    (a₆ b₆ c₆ : J₆)
    (hi₆ : p.comp (E₀.f j₀) = (E₆.f a₆).comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)))
    (hj₆ : p.comp (E₀.f i₀) = (E₆.f b₆).comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)))
    (hk₆ : s.comp (E₂.f j₂) = E₆.f a₆) (hm₆ : s.comp (E₂.f i₂) = E₆.f c₆)
    (hs₆ : p t₀ = s t₂)
    (split₆ : let z := ((traceTransportBasis W).vector v).val
               let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
               p s₀ - s s₂ = E₆.f b₆ z.2 - E₆.integral b₆ c₆ ω)
    (hp₇ : d₃.IsDPMorphism d₇ t.toRingHom) (hq₇ : d₁.IsDPMorphism d₇ q.toRingHom)
    (a₇ b₇ c₇ : J₇)
    (hi₇ : t.comp (E₃.f j₃) = (E₇.f c₇).comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)))
    (hj₇ : t.comp (E₃.f i₃) = (E₇.f b₇).comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)))
    (hk₇ : q.comp (E₁.f i₁) = E₇.f a₇) (hm₇ : q.comp (E₁.f j₁) = E₇.f c₇)
    (hs₇ : t t₃ = q t₁)
    (split₇ : let z := ((traceTransportBasis W).vector v).val
               let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
               q s₁ - t s₃ = E₇.f a₇ z.2 - E₇.integral a₇ b₇ ω)
    :
    let u := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) u.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) u.1.1
    let x := -E₀.integral i₀ j₀ u.1.1 - s₀ + t₀
    let y := E₁.f i₁ u.2 - E₁.integral i₁ j₁ ω - s₁ + t₁
    let z := -(E₂.f j₂ u.2 - E₂.integral j₂ i₂ ω) - s₂ + t₂
    let w := -E₃.integral i₃ j₃ u.1.2 - s₃ + t₃
    let δ := KaehlerDifferential.map R R X A α - KaehlerDifferential.map R R Y A β
    KaehlerDifferential.map R R B B₀ (KaehlerDifferential.map R R A B δ) =
      (E₀.pull i₀ u.1.1 - D R B₀ s₀) - (E₀.pull j₀ u.1.1 - D R B₀ t₀) →
    KaehlerDifferential.map R R B B₁ (KaehlerDifferential.map R R A B δ) =
      (E₁.pull i₁ η - D R B₁ s₁) - (E₁.pull j₁ ω - D R B₁ t₁) →
    KaehlerDifferential.map R R C C₀ (KaehlerDifferential.map R R A C δ) =
      (E₂.pull i₂ ω - D R C₀ s₂) - (E₂.pull j₂ η - D R C₀ t₂) →
    KaehlerDifferential.map R R C C₁ (KaehlerDifferential.map R R A C δ) =
      (E₃.pull i₃ u.1.2 - D R C₁ s₃) - (E₃.pull j₃ u.1.2 - D R C₁ t₃) →
    ∃! q : R × R, ∃ v : LinearMap.ker (kahlerTotalNext R X Y A), v.val.1 = (α,β) ∧
      algebraMap B B₀ (algebraMap A B v.val.2) = x ∧
      algebraMap B B₁ (algebraMap A B v.val.2) = y ∧
      algebraMap C C₀ (algebraMap A C v.val.2) = z ∧
      algebraMap C C₁ (algebraMap A C v.val.2) = w ∧
      curveCechForms R X Y A (P.equiv q) = Submodule.Quotient.mk v := by
  intro u ω η x y z w δ dx dy dz dw
  have e₄ := pdModelGridRow20 g pos hN W g₁ (i.restrictScalars R) (j.restrictScalars R) hp₄ hq₄ P₀ P₁ P₄
    i₀ j₀ i₁ j₁ a₄ b₄ c₄ hi₄ hj₄ hk₄ hm₄ v s₀ t₀ s₁ t₁ hs₄ split₄
  have e₅ := pdModelGridFarRow20 g pos hN W g₂ (m.restrictScalars R) (k.restrictScalars R) hp₅ hq₅ P₃ P₂ P₅
    i₃ j₃ j₂ i₂ a₅ b₅ c₅ hi₅ hj₅ hk₅ hm₅ v s₃ t₃ s₂ t₂ hs₅ split₅
  have e₆ := pdModelGridRow20 g pos hN W g₂ p s hp₆ hq₆ P₀ P₂ P₆
    j₀ i₀ j₂ i₂ a₆ b₆ c₆ hi₆ hj₆ hk₆ hm₆ v t₀ s₀ t₂ s₂ hs₆ split₆
  have e₇ := pdModelGridFarRow20 g pos hN W g₁ t q hp₇ hq₇ P₃ P₁ P₇
    j₃ i₃ i₁ j₁ a₇ b₇ c₇ hi₇ hj₇ hk₇ hm₇ v t₃ s₃ t₁ s₁ hs₇ split₇
  exact pdModelGridFixed20 R a b hab l r c d hcd i j k m p.toRingHom s.toRingHom q.toRingHom t.toRingHom hp hs hq ht P α β W v
    E₀ E₁ E₂ E₃ i₀ j₀ i₁ j₁ i₂ j₂ i₃ j₃ s₀ t₀ s₁ t₁ s₂ t₂ s₃ t₃ dx dy dz dw e₄ e₅.symm e₆ e₇
#print axioms pdModelGridJoint20
end Q484.CrystalFull
