import Q484.CrystalFull.TransportStandardLifts
namespace Q484.CrystalFull
open Q484.Crystal CategoryTheory IsLocalRing Filter
set_option maxHeartbeats 15000000
set_option maxRecDepth 21000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
noncomputable section

structure TransportStandardDiagram {R : Type} [CommRing R]
    (A B D E W Z : WeierstrassCurve R) where
  C : Type 1
  S : Type 1
  [cc : Category.{0} C]
  [ss : Category.{0} S]
  red : C ⥤ S
  base : S ⥤ C
  fr : 𝟭 C ⟶ red ⋙ base
  a : C
  b : C
  d : C
  e : C
  w : S
  z : S
  i : red.obj a ≅ w
  j : red.obj b ≅ w
  k : red.obj d ≅ z
  l : red.obj e ≅ z
  f : a ⟶ d
  g : b ⟶ e
  h : w ⟶ z
  hf : red.map f ≫ k.hom = i.hom ≫ h
  hg : red.map g ≫ l.hom = j.hom ≫ h
  F : Cᵒᵖ ⥤ ModuleCat.{0} R
  α : F.obj (.op a) ≃ₗ[R] transportCechH1 A
  β : F.obj (.op b) ≃ₗ[R] transportCechH1 B
  δ : F.obj (.op d) ≃ₗ[R] transportCechH1 D
  ε : F.obj (.op e) ≃ₗ[R] transportCechH1 E
  μ : F.obj (.op (base.obj w)) ≃ₗ[R] transportCechH1 W
  ν : F.obj (.op (base.obj z)) ≃ₗ[R] transportCechH1 Z

namespace TransportStandardDiagram
variable {R : Type} [CommRing R] {A B D E W Z : WeierstrassCurve R}
  (G : TransportStandardDiagram A B D E W Z)
def Lifts (x : transportCechH1 D →ₗ[R] transportCechH1 A)
    (y : transportCechH1 E →ₗ[R] transportCechH1 B) : Prop :=
  letI := G.cc
  letI := G.ss
  (∀ v, G.α ((G.F.map G.f.op).hom v) = x (G.δ v)) ∧
  (∀ v, G.β ((G.F.map G.g.op).hom v) = y (G.ε v))
end TransportStandardDiagram
end
end Q484.CrystalFull
