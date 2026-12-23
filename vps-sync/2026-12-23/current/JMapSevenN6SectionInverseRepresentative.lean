import JMapSevenN6SectionPowerTransition
import JMapSevenN6FixedTraceDegrees

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open N6Power
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem n6GlobalQuotientRes {X : Scheme.{0}} (L : X.Modules)
    (h : Γ(L,⊤)) (M : ℕ) (s : Γ(tensorPower L M,⊤))
    {W O : X.Opens} (hw : W ≤ n6SectionStalkOpen L h) (i : O ≤ W) :
    X.presheaf.map (homOfLE i).op
      (n6SectionQuotient L h M W hw (n6SectionValue (tensorPower L M) s W)) =
    n6SectionQuotient L h M O (i.trans hw) (n6SectionValue (tensorPower L M) s O) := by
  have eq := ((n6AllSectionCoordinates L h M W hw).2.2
    (n6SectionValue (tensorPower L M) s W)).2.2 O i
  rw [n6SectionValue_res] at eq
  exact eq.symm

private theorem n6RepResComp {X : Scheme.{0}} {O D V : X.Opens}
    (i : O ≤ D) (j : D ≤ V) (a : Γ(X,V)) :
    X.presheaf.map (homOfLE i).op (X.presheaf.map (homOfLE j).op a) =
      X.presheaf.map (homOfLE (i.trans j)).op a := by
  rw [← ConcreteCategory.comp_apply,← X.presheaf.map_comp]
  rfl

theorem n6SectionInverseRepresentative {X : Scheme.{0}} (L : X.Modules)
    (h t : Γ(L,⊤)) (W V : X.Opens)
    (hw : W ≤ n6SectionStalkOpen L h) (hv : V ≤ n6SectionStalkOpen L t)
    (M : ℕ) (s : Γ(tensorPower L M,⊤)) :
    let r := (n6SectionBasisEquiv L t V hv).symm (n6SectionValue L h V)
    let x := n6SectionQuotient L h M W hw (n6SectionValue (tensorPower L M) s W)
    let u := n6SectionQuotient L t M V hv (n6SectionValue (tensorPower L M) s V)
    N6InverseRep (X := X) (W := W) (V := V) r M x u := by
  intro r x u
  let D := V ⊓ n6SectionStalkOpen L h
  let O := W ⊓ V
  have left : O ≤ W := inf_le_left
  have right : O ≤ V := inf_le_right
  have i : O ≤ D := le_inf right (left.trans hw)
  have j : D ≤ V := inf_le_left
  have k : D ≤ n6SectionStalkOpen L h := inf_le_right
  have tr := (n6SectionPowerTransition L t h V hv).2.2 M
    (n6SectionValue (tensorPower L M) s V)
  rw [n6SectionValue_res] at tr
  change X.presheaf.map (homOfLE j).op u =
    (X.presheaf.map (homOfLE j).op r)^M *
      n6SectionQuotient L h M D k (n6SectionValue (tensorPower L M) s D) at tr
  have eq := congrArg (fun a : Γ(X,D) => X.presheaf.map (homOfLE i).op a) tr
  change X.presheaf.map (homOfLE i).op (X.presheaf.map (homOfLE j).op u) =
    X.presheaf.map (homOfLE i).op ((X.presheaf.map (homOfLE j).op r)^M *
      n6SectionQuotient L h M D k (n6SectionValue (tensorPower L M) s D)) at eq
  rw [map_mul,map_pow,n6RepResComp i j u,n6RepResComp i j r,
    n6GlobalQuotientRes L h M s k i] at eq
  change X.presheaf.map (homOfLE right).op u =
    (X.presheaf.map (homOfLE right).op r)^M * X.presheaf.map (homOfLE left).op x
  unfold x
  rw [n6GlobalQuotientRes L h M s hw left]
  exact eq

#print axioms n6SectionInverseRepresentative
end
end Q484.Projection
