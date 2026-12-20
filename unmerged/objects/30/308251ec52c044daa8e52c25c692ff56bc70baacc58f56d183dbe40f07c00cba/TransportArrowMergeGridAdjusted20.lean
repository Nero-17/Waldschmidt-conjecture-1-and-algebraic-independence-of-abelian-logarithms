import Q484.CrystalFull.TransportArrowMergeSameShift20
namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

theorem arrowMergeGridAdjusted20 (R : Type u) [CommRing R]
    {A B C B₀ B₁ C₀ C₁ : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing B₀] [CommRing B₁] [CommRing C₀] [CommRing C₁]
    [Algebra A B] [Algebra A C] [Algebra B B₀] [Algebra B B₁] [Algebra C C₀] [Algebra C C₁]
    (a b c d : A) (hab : IsCoprime a b) (hcd : IsCoprime c d)
    [IsLocalization.Away a B] [IsLocalization.Away b C]
    [IsLocalization.Away (algebraMap A B c) B₀] [IsLocalization.Away (algebraMap A B d) B₁]
    [IsLocalization.Away (algebraMap A C c) C₀] [IsLocalization.Away (algebraMap A C d) C₁]
    {X Y : Type u} [CommRing X] [CommRing Y] [Algebra R A] [Algebra R X] [Algebra R Y]
    [Algebra X A] [Algebra Y A] [IsScalarTower R X A] [IsScalarTower R Y A]
    [Algebra R B₀] [Algebra R B₁] [Algebra R C₀] [Algebra R C₁]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (v : R × R)
    {J₀ J₁ J₂ J₃ : Type u}
    (E₀ : PrimitiveSystem R W.CoordinateRing B₀ J₀)
    (i₀ j₀ k₀ m₀ : J₀) (s₀ t₀ : B₀)
    (E₁ : PrimitiveSystem R (pdAffineIntersection W) B₁ J₁)
    (i₁ j₁ k₁ m₁ : J₁) (s₁ t₁ : B₁)
    (E₂ : PrimitiveSystem R (pdAffineIntersection W) C₀ J₂)
    (i₂ j₂ k₂ m₂ : J₂) (s₂ t₂ : C₀)
    (E₃ : PrimitiveSystem R (pdInfinityRing W) C₁ J₃)
    (i₃ j₃ k₃ m₃ : J₃) (s₃ t₃ : C₁)
    (new old : LinearMap.ker (kahlerTotalNext R X Y A)) (f : X) (g : Y)
    (hx : new.val.1.1 - old.val.1.1 = D R X f)
    (hy : new.val.1.2 - old.val.1.2 = D R Y g) :
    let δ := algebraMap X A f - algebraMap Y A g
    let z := ((traceTransportBasis W).vector v).val
    let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
    let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
    algebraMap B B₀ (algebraMap A B old.val.2) =
      -E₀.integral i₀ j₀ z.1.1 - s₀ + t₀ →
    algebraMap B B₀ (algebraMap A B (new.val.2 - δ)) =
      -E₀.integral k₀ m₀ z.1.1 - (s₀ + E₀.integral i₀ k₀ z.1.1) + (t₀ + E₀.integral j₀ m₀ z.1.1) →
    algebraMap B B₁ (algebraMap A B old.val.2) =
      E₁.f i₁ z.2 - E₁.integral i₁ j₁ ω - s₁ + t₁ →
    algebraMap B B₁ (algebraMap A B (new.val.2 - δ)) =
      E₁.f k₁ z.2 - E₁.integral k₁ m₁ ω - (s₁ + E₁.integral i₁ k₁ η) + (t₁ + E₁.integral j₁ m₁ ω) →
    algebraMap C C₀ (algebraMap A C old.val.2) =
      -(E₂.f j₂ z.2 - E₂.integral j₂ i₂ ω) - s₂ + t₂ →
    algebraMap C C₀ (algebraMap A C (new.val.2 - δ)) =
      -(E₂.f m₂ z.2 - E₂.integral m₂ k₂ ω) - (s₂ + E₂.integral i₂ k₂ ω) + (t₂ + E₂.integral j₂ m₂ η) →
    algebraMap C C₁ (algebraMap A C old.val.2) =
      -E₃.integral i₃ j₃ z.1.2 - s₃ + t₃ →
    algebraMap C C₁ (algebraMap A C (new.val.2 - δ)) =
      -E₃.integral k₃ m₃ z.1.2 - (s₃ + E₃.integral i₃ k₃ z.1.2) + (t₃ + E₃.integral j₃ m₃ z.1.2) →
    Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R X Y A) _
      (kahlerTotalSquare R X Y A)) new = Submodule.Quotient.mk old := by
  intro δ z ω η o₀ n₀ o₁ n₁ o₂ n₂ o₃ n₃
  apply arrowMergeGridChange20 R (B:=B) (C:=C) (B₀:=B₀) (B₁:=B₁) (C₀:=C₀) (C₁:=C₁)
    a b c d hab hcd new old f g hx hy
  · rw [show new.val.2 - old.val.2 - (algebraMap X A f - algebraMap Y A g) =
        new.val.2 - δ - old.val.2 by unfold δ; abel,map_sub,map_sub]
    exact sub_eq_zero.mpr (n₀.trans ((arrowMergeSameShift20 E₀ z.1.1 i₀ j₀ k₀ m₀ s₀ t₀).trans o₀.symm))
  · rw [show new.val.2 - old.val.2 - (algebraMap X A f - algebraMap Y A g) =
        new.val.2 - δ - old.val.2 by unfold δ; abel,map_sub,map_sub]
    exact sub_eq_zero.mpr (n₁.trans ((arrowMergeShift20 W E₁ v i₁ j₁ k₁ m₁ s₁ t₁).1.trans o₁.symm))
  · rw [show new.val.2 - old.val.2 - (algebraMap X A f - algebraMap Y A g) =
        new.val.2 - δ - old.val.2 by unfold δ; abel,map_sub,map_sub]
    exact sub_eq_zero.mpr (n₂.trans ((arrowMergeShift20 W E₂ v j₂ i₂ m₂ k₂ t₂ s₂).2.trans o₂.symm))
  · rw [show new.val.2 - old.val.2 - (algebraMap X A f - algebraMap Y A g) =
        new.val.2 - δ - old.val.2 by unfold δ; abel,map_sub,map_sub]
    exact sub_eq_zero.mpr (n₃.trans ((arrowMergeSameShift20 E₃ z.1.2 i₃ j₃ k₃ m₃ s₃ t₃).trans o₃.symm))


#print axioms arrowMergeGridAdjusted20
end Q484.Crystal

