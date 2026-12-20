import Q484.CrystalFull.TransportArrowMergeGridChange20
namespace Q484.Crystal
open KaehlerDifferential
universe u

def torsorCell21 {A T : Type u} [CommRing A] [CommRing T]
    (ρ : A →+* T) (old new h k : A) : Prop :=
  ∃ (J : Type u) (F : J → J → T) (_ : ∀ i j k, F i k = F i j + F j k)
    (l r l' r' : J) (s t s' t' : T),
    ρ old = -F l r - s + t ∧ ρ new = -F l' r' - s' + t' ∧
    ρ h = F l l' + s - s' ∧ ρ k = F r r' + t - t'

theorem torsorCell21.zero {A T : Type u} [CommRing A] [CommRing T]
    {ρ : A →+* T} {old new h k : A} (cell : torsorCell21 ρ old new h k) :
    ρ (new - old - (h - k)) = 0 := by
  obtain ⟨J,F,add,l,r,l',r',s,t,s',t',ho,hn,hh,hk⟩ := cell
  rw [map_sub,map_sub,map_sub,ho,hn,hh,hk]
  have e := (add l l' r').symm.trans (add l r r')
  linear_combination -e

set_option maxHeartbeats 2400000
theorem torsorGridClass21 (R : Type u) [CommRing R]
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
    (hy : u.val.1.2 - v.val.1.2 = D R Y g)
    (h₀ : torsorCell21 ((algebraMap B B₀).comp (algebraMap A B)) v.val.2 u.val.2 (algebraMap X A f) (algebraMap Y A g))
    (h₁ : torsorCell21 ((algebraMap B B₁).comp (algebraMap A B)) v.val.2 u.val.2 (algebraMap X A f) (algebraMap Y A g))
    (h₂ : torsorCell21 ((algebraMap C C₀).comp (algebraMap A C)) v.val.2 u.val.2 (algebraMap X A f) (algebraMap Y A g))
    (h₃ : torsorCell21 ((algebraMap C C₁).comp (algebraMap A C)) v.val.2 u.val.2 (algebraMap X A f) (algebraMap Y A g)) :
    Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R X Y A) _
      (kahlerTotalSquare R X Y A)) u = Submodule.Quotient.mk v := by
  exact arrowMergeGridChange20 R (B:=B) (C:=C) (B₀:=B₀) (B₁:=B₁) (C₀:=C₀) (C₁:=C₁)
    a b c d hab hcd u v f g hx hy h₀.zero h₁.zero h₂.zero h₃.zero

#print axioms torsorGridClass21
end Q484.Crystal
