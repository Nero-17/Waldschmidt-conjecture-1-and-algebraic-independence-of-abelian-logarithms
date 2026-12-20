import Q484.Unnumbered.OmegaJointAnchorN6
import Q484.Unnumbered.ChordQuotientN6
import Q484.Unnumbered.CubicYN6
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true

theorem omegaQTestN6 [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E) [IsIntegral (powerBaseObject E).variety.left]
    [Algebra Ω (powerBaseObject E).variety.left.functionField]
    [Algebra.EssFiniteType Ω (powerBaseObject E).variety.left.functionField]
    [∀ x : fieldSource Ω ⟶ (powerBaseObject E).variety, IsScalarTower Ω
      (stollStalk (powerBaseObject E).variety x) (powerBaseObject E).variety.left.functionField]
    (dim : topologicalKrullDim (powerBaseObject E).variety.left ≤ 1)
    (good : ∀ (A : AbelianVariety Ω) (U : A.variety.left.Opens) (he : pointSupport A.variety A.origin ∈ U)
    (a b x y : Γ(A.variety.left,U))
    (hx : sectionValue U x A.origin.left he = sectionValue U a A.origin.left he)
    (hy : sectionValue U y A.origin.left he = sectionValue U b A.origin.left he)
    (hb : sectionValue U b A.origin.left he ≠ 0)
    (V : A.variety.left.Opens) (hv : pointSupport A.variety A.origin ∈ V)
    (h : V ≤ U) (t : Γ(A.variety.left,V))
    (eq : t * A.variety.left.presheaf.map (homOfLE h).op (chordC a b x y) =
        A.variety.left.presheaf.map (homOfLE h).op (-(x-a)*chordB a b x y))
    (dim : Module.finrank Ω (lieSpace A.variety A.origin) = 1)
    (v : lieSpace A.variety A.origin)
    (hd : germDifferential A.variety A.origin (A.variety.left.presheaf.germ U _ he (x-a)) v ≠ 0), A.goodParameters (cubicYChart A V hv t))
    (rank : Module.finrank Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin) = 1) :
    let A := powerBaseObject E
    ∃ (V : A.variety.left.Opens) (hv : pointSupport A.variety A.origin ∈ V)
      (t : Γ(A.variety.left,V)), A.goodParameters (cubicYChart A V hv t) ∧
      ∀ (u : A.points) (hu : pointSupport A.variety u.toMul ∈ V),
        sectionValue V t u.toMul.left hu =
          ellipticParameter (c.coordinates.t Ω ((extendedPoints E).symm u)) := by
  intro A
  obtain ⟨U,_,s,r,ev,p,_,ho,v,hv⟩ := omegaJointAnchorN6 E c dim
  let g := (pointTranslation p).left
  let W := g ⁻¹ᵁ U
  let x := g.app U s
  let y := g.app U r
  let f := (extendedPoints E).symm.trans (c.coordinates.t Ω)
  have shifted (u : A.points) (hu : pointSupport A.variety u.toMul ∈ W) :
      let i := sectionValue W x u.toMul.left hu
      let j := sectionValue W y u.toMul.left hu
      j ≠ 0 ∧ ∃ h : (descentCurve Ω).Nonsingular i j, f (p+u) = .some i j h := by
    have hg : u.toMul.left ≫ g = (p+u).toMul.left :=
      congrArg Over.Hom.left (pointTranslation_apply p u)
    have hw : pointSupport A.variety (p+u).toMul ∈ U := by
      change (p+u).toMul.left (⊥ : PrimeSpectrum Ω) ∈ U
      rw [← hg]
      exact hu
    have val (z : Γ(A.variety.left,U)) : sectionValue W (g.app U z) u.toMul.left hu =
        sectionValue U z (p+u).toMul.left hw := by
      rw [← Scheme.Hom.appLE_eq_app g (U := U)]
      refine (sectionValue_pullLE g U W le_rfl z u.toMul.left hu).trans ?_
      simp only [hg]
    dsimp only [x,y]
    rw [val,val]
    exact ev (p+u) hw
  let i := sectionValue W x A.origin.left ho
  let j := sectionValue W y A.origin.left ho
  have base : j ≠ 0 ∧ ∃ h : (descentCurve Ω).Nonsingular i j, f p = .some i j h := by
    have H := shifted 0 ho
    rw [add_zero] at H
    exact H
  let S := fun z => A.variety.left.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
    (baseConstant A.variety z)
  have const (u : fieldSource Ω ⟶ A.variety) (hu : pointSupport A.variety u ∈ W) (z : Ω) :
      sectionValue W (S z) u.left hu = z := by
    unfold S
    rw [sectionValue_restrict,sectionValue_baseConstant]
  have hx := (const A.origin ho i).symm
  have hy := (const A.origin ho j).symm
  have hb : sectionValue W (S j) A.origin.left ho ≠ 0 := by rw [const]; exact base.1
  obtain ⟨V,he,h,t,eq,vals⟩ := chordQuotientN6 A.variety A.origin W ho (S i) (S j) x y hx hy hb
  have hd : germDifferential A.variety A.origin
      (A.variety.left.presheaf.germ W _ ho (x-S i)) v ≠ 0 := by
    unfold S
    rw [map_sub,A.variety.left.presheaf.germ_res_apply]
    change germDifferential A.variety A.origin
      (A.variety.left.presheaf.germ W _ ho x - Lie.constants A.variety A.origin i) v ≠ 0
    rw [differential_sub_constant]
    exact ne_of_eq_of_ne hv one_ne_zero
  refine ⟨V,he,t,good A W ho (S i) (S j) x y hx hy hb V he h t eq rank v hd,?_⟩
  intro u hu
  obtain ⟨ha,ea⟩ := base.2
  obtain ⟨hq,eq'⟩ := (shifted u (h hu)).2
  have H := vals u.toMul hu
  dsimp only at H
  erw [const u.toMul (h hu) i,const u.toMul (h hu) j] at H
  change sectionValue V t u.toMul.left hu = ellipticParameter (f u)
  have sub : f u = f (p+u) - f p := by
    have cancel {G T : Type} [AddCommGroup G] [AddCommGroup T] (r : G ≃+ T) (a b : G) :
        r b = r (a+b) - r a := by rw [map_add,add_sub_cancel_left]
    exact cancel (G := A.points) f p u
  rw [sub,eq',ea]
  exact H.2.trans (chord_parameter_regularN6 ha hq H.1).symm
#print axioms omegaQTestN6
end Q484.Unnumbered



