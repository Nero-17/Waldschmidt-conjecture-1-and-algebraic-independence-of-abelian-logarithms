import JActualMilneTransportComplement
import JActualMilneTransportInverse
import Q484.Geometry.MonHom
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main
open Q484.Rank

set_option backward.isDefEq.respectTransparency false

theorem actualMilneSamePowerWitness {A P Q : AbelianVariety ℚ}
    (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety))
    (ρ : powerIndex A (AlgebraicClosure ℚ) → (Q.variety ⟶ A.variety))
    [∀ i, IsMonHom (π i)] [∀ i, IsMonHom (ρ i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π))
    (k : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) Q.variety ρ))
    (s : MilneDegreeSections25 P) :
    ∃ e : P.variety ≅ Q.variety, IsMonHom e.hom ∧ IsMonHom e.inv ∧
      (∀ j, e.hom ≫ ρ j = π j) ∧ (∀ j, e.inv ≫ π j = ρ j) ∧
    ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ Q.variety)
      [IsMonHom i], IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (j : C.variety ⟶ Q.variety) (_hj : IsMonHom j),
        let a := (q ≫ i) * (t ≫ j)
        IsMonHom a ∧ IsFinite a.left ∧ Surjective a.left ∧ Flat a.left ∧
        ∃ (u : Q.variety ⟶ W.variety) (_hu : IsMonHom u),
          ∀ y : Q.variety.left,
            a ≫ u = W.multiplication ((a ≫ e.inv).left.finrank (e.inv.left y)) := by
  obtain ⟨e,hf,hg,hπ,hρ,_⟩ := actualMilnePowerGroupIso π ρ h k
  refine ⟨e,hf,hg,hπ,hρ,?_⟩
  intro B i hiMon hi
  obtain ⟨C,W,q,t,hq,ht,hlim,j,hj,ha,hfin,hs⟩ :=
    actualMilneTransportComplement s e B i hi
  exact ⟨C,W,q,t,hq,ht,hlim,j,hj,ha,hfin,hs,
    actualMilneTransportInverse s e ((q ≫ i) * (t ≫ j)) hfin hs⟩

end Q484.Main
