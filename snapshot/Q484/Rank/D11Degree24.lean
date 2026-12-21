import Q484.Rank.D11ProductLeft23
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000

theorem d11Degree24 (W P : AbelianVariety ℚ) (a : W.variety ⟶ P.variety)
    (hf : IsFinite a.left) (ht : Flat a.left) (hs : Surjective a.left)
    (y : P.variety.left) : 0 < a.left.finrank y := by
  have hr : 1 ≤ a.left.finrank := (a.left.one_le_finrank_iff_surjective).mpr hs
  exact hr y

theorem d11ProductDegree24 (P : AbelianVariety ℚ)
    (milne : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ P.variety) (_hk : IsMonHom k),
        let a := (q ≫ i) * (t ≫ k)
        IsFinite a.left ∧ Flat a.left ∧ Surjective a.left ∧
        ∃ (u : P.variety ⟶ W.variety) (_hu : IsMonHom u) (y : P.variety.left),
          a ≫ u = W.multiplication (a.left.finrank y)) :
    d11ProductData P := by
  apply d11ProductFromAddition23 P
  intro B i hi hcl
  obtain ⟨C,W,q,t,hq,ht,h,k,hk,hf,hflat,hs,u,hu,y,inv⟩ := milne B i hcl
  let a := (q ≫ i) * (t ≫ k)
  exact ⟨C,W,q,t,hq,ht,h,k,hk,u,hu,a.left.finrank y,
    d11Degree24 W P a hf hflat hs y,inv⟩

#print axioms d11Degree24
#print axioms d11ProductDegree24
end Q484.Rank
