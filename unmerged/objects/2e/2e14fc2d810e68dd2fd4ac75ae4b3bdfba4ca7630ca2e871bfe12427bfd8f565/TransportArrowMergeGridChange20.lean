import Q484.CrystalFull.TransportArrowMergeClass20
namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 2400000
theorem arrowMergeGridChange20 (R : Type u) [CommRing R]
    {A B C B₀ B₁ C₀ C₁ : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing B₀] [CommRing B₁] [CommRing C₀] [CommRing C₁]
    [Algebra A B] [Algebra A C] [Algebra B B₀] [Algebra B B₁] [Algebra C C₀] [Algebra C C₁]
    (a b c d : A) (hab : IsCoprime a b) (hcd : IsCoprime c d)
    [IsLocalization.Away a B] [IsLocalization.Away b C]
    [IsLocalization.Away (algebraMap A B c) B₀] [IsLocalization.Away (algebraMap A B d) B₁]
    [IsLocalization.Away (algebraMap A C c) C₀] [IsLocalization.Away (algebraMap A C d) C₁]
    {X Y : Type u} [CommRing X] [CommRing Y] [Algebra R A] [Algebra R X] [Algebra R Y]
    [Algebra X A] [Algebra Y A] [IsScalarTower R X A] [IsScalarTower R Y A]
    (u v : LinearMap.ker (kahlerTotalNext R X Y A)) (f : X) (g : Y)
    (hx : u.val.1.1 - v.val.1.1 = D R X f)
    (hy : u.val.1.2 - v.val.1.2 = D R Y g) :
    let e := u.val.2 - v.val.2 - (algebraMap X A f - algebraMap Y A g)
    algebraMap B B₀ (algebraMap A B e) = 0 →
    algebraMap B B₁ (algebraMap A B e) = 0 →
    algebraMap C C₀ (algebraMap A C e) = 0 →
    algebraMap C C₁ (algebraMap A C e) = 0 →
    Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R X Y A) _
      (kahlerTotalSquare R X Y A)) u = Submodule.Quotient.mk v := by
  intro e h₀ h₁ h₂ h₃
  have he : e = 0 := by
    apply cech_injective a b hab (A:=B) (B:=C)
    · apply cech_injective _ _ (hcd.map (algebraMap A B)) (A:=B₀) (B:=B₁)
      · rw [h₀,map_zero,map_zero]
      · rw [h₁,map_zero,map_zero]
    · apply cech_injective _ _ (hcd.map (algebraMap A C)) (A:=C₀) (B:=C₁)
      · rw [h₂,map_zero,map_zero]
      · rw [h₃,map_zero,map_zero]
  rw [Submodule.Quotient.eq]
  refine ⟨(f,g),Subtype.ext ?_⟩
  exact Prod.ext (Prod.ext hx.symm hy.symm) (sub_eq_zero.mp he).symm
#print axioms arrowMergeGridChange20
end Q484.Crystal
