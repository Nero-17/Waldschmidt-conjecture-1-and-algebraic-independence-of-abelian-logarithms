import Q484.JointCrystal.CurveTwistOfPullback

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
set_option maxHeartbeats 1800000
noncomputable section
variable {L D : Type} [Field L] [AddCommGroup D]
  {G X Y T : Over (Spec (.of L))}
  [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
  [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
  (A : AbelianVariety L)
  (p : G ⟶ A.variety) (n : A.variety ⟶ A.variety) [IsMonHom n]
  (u : X ⟶ G) (v : X ⟶ A.variety) [IsMonHom v] (sq : IsPullback u v p n)
  (hp : curveHasSections p)
  (a : T ⟶ G) (ka : IsPullback a (terminal.from T) p (1 : ⊤_ _ ⟶ A.variety))
  (j : T ⟶ Y) [IsMonHom j] (r : Y ⟶ A.variety) [IsMonHom r]
  (kj : IsPullback j (terminal.from T) r (1 : ⊤_ _ ⟶ A.variety))

def entry75JinKernelInclusion : T ⟶ X :=
  sq.lift a 1 (by rw [ka.w,MonObj.comp_one,MonObj.one_comp])

variable (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
  (hf : entry75JinKernelInclusion A p n u v sq a ka ≫ f = j)
  (hg : entry75JinKernelInclusion A p n u v sq a ka ≫ g = j)
  (overF : f ≫ r = v) (overG : g ≫ r = v)
  (read : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D)

def entry75JinTwistKernel : CurveTwistDiagram L D := by
  letI : Mono j := ⟨fun _ _ e => kj.hom_ext e (Subsingleton.elim _ _)⟩
  refine curveTwistOfPullback A p n u v sq hp a ?_
    (entry75JinKernelInclusion A p n u v sq a ka) ?_ ?_ j r ?_ f g hf hg overF overG read
  · intro U z hz
    exact ⟨ka.lift z (terminal.from U) (by rw [hz,MonObj.comp_one]),ka.lift_fst _ _ _⟩
  · exact sq.lift_fst _ _ _
  · exact sq.lift_snd _ _ _
  · intro U z hz
    exact ⟨kj.lift z (terminal.from U) (by rw [hz,MonObj.comp_one]),kj.lift_fst _ _ _⟩

theorem entry75JinTwistEvaluates (x : Over.mk (fieldSpecMap L L) ⟶ G)
    (y : Over.mk (fieldSpecMap L L) ⟶ A.variety) (e : x ≫ p = y ≫ n) :
    (entry75JinTwistKernel A p n u v sq hp a ka j r kj f g hf hg overF overG read).Evaluates
      (read (Additive.ofMul (sq.lift x y e ≫ f)))
      (read (Additive.ofMul (sq.lift x y e ≫ g))) :=
  ⟨Additive.ofMul (sq.lift x y e),rfl,rfl⟩
#print axioms entry75JinTwistEvaluates
end
end Q484.JointCrystal
