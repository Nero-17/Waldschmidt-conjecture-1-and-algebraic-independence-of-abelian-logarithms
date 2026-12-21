import Q484.HeightFull.ActualVectorAtlasCubic

open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem oddTransition {I V : Scheme.{0}} (b : I ⟶ V) (ni : I ⟶ I) (nv : V ⟶ V)
    (h : ni ≫ b = b ≫ nv) (s : Γ(V,⊤)) (d : Γ(I,⊤))
    (hd : d * b.appTop s = 1) (hs : nv.appTop s = -s) :
    ni.appTop d = -d := by
  have he : ni.appTop (b.appTop s) = -(b.appTop s) := by
    rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,h,
      Scheme.Hom.comp_appTop,CommRingCat.comp_apply,hs,map_neg]
  have hn := congrArg (fun t => ni.appTop t) hd
  simp only [map_mul,he,map_one] at hn
  calc
    ni.appTop d = ni.appTop d * (d * b.appTop s) := by rw [hd,mul_one]
    _ = (ni.appTop d * -(b.appTop s)) * (-d) := by ring
    _ = -d := by rw [hn,one_mul]

#print axioms oddTransition
end
end Q484.HeightFull.ActualVectorAtlas
