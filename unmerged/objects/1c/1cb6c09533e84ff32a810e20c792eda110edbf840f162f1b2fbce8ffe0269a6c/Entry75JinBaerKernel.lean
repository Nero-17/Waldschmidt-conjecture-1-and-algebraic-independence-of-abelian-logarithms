import Q484.JointCrystal.CurveBaerEvaluation
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
set_option maxHeartbeats 1600000
noncomputable section
variable {L D : Type} [Field L] [AddCommGroup D]
    {X Y S T : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L)
    (p : X ⟶ A.variety) (q : Y ⟶ A.variety)
    [IsMonHom p] [IsMonHom q] (hp : curveHasSections p)
    (inc : S ⟶ X) (j : T ⟶ Y) [IsMonHom j]
    (src : IsPullback inc (terminal.from S) p 1)
    (dst : IsPullback j (terminal.from T) q 1)
    (f g : X ⟶ Y) (δ : X ⟶ T)
    [IsMonHom f] [IsMonHom g] [IsMonHom δ]
    (overF : f ≫ q = p) (overG : g ≫ q = p)
    (sum : inc ≫ f = (inc ≫ g) * ((inc ≫ δ) ≫ j))
    (read : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D)

def entry75JinBaerKernel : CurveBaerDiagram L D := by
  letI : Mono j := ⟨fun _ _ h => dst.hom_ext h (Subsingleton.elim _ _)⟩
  have hs : inc ≫ p = 1 := src.w.trans (MonObj.comp_one _)
  have hj : j ≫ q = 1 := dst.w.trans (MonObj.comp_one _)
  have hg : (inc ≫ g) ≫ q = terminal.from S ≫ (1 : _ ⟶ A.variety) := by
    rw [Category.assoc,overG,hs,MonObj.comp_one]
  refine {
    X := X
    Y := Y
    A := A
    T := T
    S := S
    inclusion := inc
    j := j
    p := p
    q := q
    pe := curveLocalSectionEpi p hp
    src := ?_
    dst := ?_
    zero := hj
    f := f
    g := g
    δ := δ
    mh := curve_mon_hom_mul g (δ ≫ j)
    l := dst.lift (inc ≫ g) (terminal.from S) hg
    d := inc ≫ δ
    sum := ?_
    left := (dst.lift_fst _ _ _).symm
    right := rfl
    overF := overF
    overG := overG
    v := read }
  · intro U a ha
    exact ⟨src.lift a (terminal.from U) (by rw [MonObj.comp_one,ha]),src.lift_fst _ _ _⟩
  · intro U a ha
    exact ⟨dst.lift a (terminal.from U) (by rw [MonObj.comp_one,ha]),dst.lift_fst _ _ _⟩
  · rw [MonObj.mul_comp,dst.lift_fst,sum]

theorem entry75JinBaerKernel_eval (x : Over.mk (fieldSpecMap L L) ⟶ X) :
    (entry75JinBaerKernel A p q hp inc j src dst f g δ overF overG sum read).Evaluates
      (read (Additive.ofMul (x ≫ f))) (read (Additive.ofMul (x ≫ g)))
      (read (Additive.ofMul (x ≫ δ ≫ j))) :=
  ⟨Additive.ofMul x, rfl, rfl, rfl⟩

#print axioms entry75JinBaerKernel_eval
end
end Q484.JointCrystal
