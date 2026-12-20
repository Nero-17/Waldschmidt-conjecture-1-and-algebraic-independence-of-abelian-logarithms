import Q484.Crystal.ExceptionNeroSpecialN7JointLift23
import Q484.Crystal.ExceptionNeroSpecialN7AdjustRational23
import Q484.Crystal.ExceptionNeroSpecialN7GoodClass23
import Q484.Crystal.ExceptionNeroSpecialN7SectionComp23
open CategoryTheory MonoidalCategory AlgebraicGeometry MulOpposite
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]
    {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    {k K : Type} [Field k] [Field K] [Algebra k K]
    {E V H D B W : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module K H] [Ring D] [AddCommGroup B] [Module k B]
    [AddCommGroup W] [Module K W]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))
set_option maxHeartbeats 3600000

theorem specialN7JointRat23
    (red : M ⥤ Over (Spec (.of L))) (crys : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (d : Mᵒᵖ ⥤ ModuleCat.{0} k) (compare : red.op ⋙ crys ≅ d ⋙ specialN7Extend k K)
    {S T R : M} (f : S ⟶ T) {X Y : Over (Spec (.of L))} [GrpObj Y]
    [LocallyOfFiniteType Y.hom] [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (m : red.obj S ≅ X) (phi : X ≅ Y) (n₀ : red.obj T ≅ Y)
    (xc : crys.obj (Opposite.op X) ≃ₗ[K] W)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (a : d.obj (Opposite.op S) ≃ₗ[k] V)
    (b : d.obj (Opposite.op T) ≃ₗ[k] E)
    (changeBasis : V ≃ₗ[k] B)
    (D₀ : WeierstrassCurve.Affine L) [D₀.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative D₀.Point)
    (inclD : traceEndRing D₀ →+* D) (ζ j : traceEndRing D₀) (p : Dᵐᵒᵖ →+* Module.End K H)
    (geo : ∀ r : traceEndRing D₀, ∃ c : Y ⟶ Y,
      (∀ P : U ⟶ Y, (pt (P ≫ c)).toAdd = r.val (pt P).toAdd) ∧
      specialN7Read crys yc yc c = p (op (inclD r)))
    (l : Fin 4)
    (Z : WeierstrassCurve.Affine L) [Z.IsElliptic] {A A' G : Type} (r : A → G) (s : A' → Z.Point) (q : A → A')
    (src : G → D₀.Point) (dst dst₀ : Z.Point ≃+ D₀.Point)
    (sur : Function.Surjective r)
    (point : (U ⟶ red.obj S) → G) (inj : Function.Injective point)
    (mark : ∀ P, (pt (P ≫ (m.trans phi).hom)).toAdd = src (point P))
    (base : U ⟶ red.obj R)
    (liftS : A → (R ⟶ S)) (liftT : A' → (R ⟶ T))
    {genericObj : M} (generic : genericObj ⟶ R)
    (sep : Function.Injective (fun t : R ⟶ T => generic ≫ t))
    (ptS : A → (genericObj ⟶ S)) (ptT : A' → (genericObj ⟶ T))
    (extS : ∀ z, generic ≫ liftS z = ptS z)
    (extT : ∀ w, generic ≫ liftT w = ptT w)
    (quotient : ∀ z, ptS z ≫ f = ptT (q z))
    (source : ∀ z, point (base ≫ red.map (liftS z)) = r z)
    (pointT : (U ⟶ red.obj T) → Z.Point)
    (specialize : ∀ w, pointT (base ≫ red.map (liftT w)) = s w)
    (hb : TraceRationalMap dst.toAddMonoidHom)
    (hi : TraceRationalMap dst.symm.toAddMonoidHom)
    (hb₀ : TraceRationalMap dst₀.toAddMonoidHom)
    (hi₀ : TraceRationalMap dst₀.symm.toAddMonoidHom)
    (readT : ∀ P, (pt (P ≫ n₀.hom)).toAdd = dst₀ (pointT P))
    (velu : ∀ z, dst (s (q z)) = (firstQuotientArrow (2*ζ+1) j l).val (src (r z)))
    (basis : Module.Basis (Fin 2) k E)
    {F F' : Type*} [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (cl : F →ₗ[k] V) (scale : F) (pull : F' →ₐ[k] F) (X' : F')
    (good : Submodule k F') (one : (1 : F') ∈ good) (negX : -X' ∈ good)
    (clT : good →ₗ[k] E)
    (hf₀ : clT ⟨1,one⟩ = basis 0) (hf₁ : clT ⟨-X',negX⟩ = basis 1)
    {ZS ZT C : Type*} [AddCommGroup ZS] [Module k ZS]
    [AddCommGroup ZT] [Module k ZT] [AddCommGroup C] [Module k C]
    (qs : ZS →ₗ[k] d.obj (Opposite.op S)) (qt : ZT →ₗ[k] d.obj (Opposite.op T))
    (chain : ZT →ₗ[k] ZS) (boundary : C →ₗ[k] ZS)
    (kill : ∀ c, qs (boundary c) = 0)
    (induced : ∀ z, (d.map f.op).hom (qt z) = qs (chain z))
    (reps : ∀ g : good, ∃ t : ZT, ∃ s : ZS, ∃ c : C,
      b (qt t) = clT g ∧ a (qs s) = cl (pull g.val * scale) ∧
        chain t = s + boundary c) :
    ∃ n : red.obj T ≅ Y, (∀ P, (pt (P ≫ n.hom)).toAdd = dst (pointT P)) ∧
    let ordinary := specialN7Comparison red crys (d ⋙ specialN7Extend k K) compare m xc
      (specialN7SrcCoordinates (LinearEquiv.baseChange k K _ _ a) changeBasis)
    let x := specialN7Comparison red crys (d ⋙ specialN7Extend k K) compare
      (m.trans phi) yc (LinearEquiv.baseChange k K _ _ a)
    let y := specialN7Comparison red crys (d ⋙ specialN7Extend k K) compare
      n yc (LinearEquiv.baseChange k K _ _ b)
    let qmap := a.toLinearMap.comp ((d.map f.op).hom.comp b.symm.toLinearMap)
    (qmap (basis 0) = cl scale ∧ qmap (basis 1) = cl (-pull X' * scale)) ∧
    (∀ z, changeBasis.toLinearMap.baseChange K (x z) =
      ordinary (specialN7Red crys xc yc phi z)) ∧
    (∀ z, qmap.baseChange K (y z) =
      x (p (op (firstQuotientArrow (2*inclD ζ+1) (inclD j) l)) z)) := by
  obtain ⟨n, hn⟩ := specialN7AdjustRational23 n₀ D₀ Z pt (fun e => by
    obtain ⟨c, hc, _⟩ := geo e
    exact ⟨c, hc⟩) dst dst₀ hb hi hb₀ hi₀ pointT readT
  have lift_comp := specialN7SectionComp23 f generic sep q liftS liftT ptS ptT extS extT quotient
  have actual := specialN7GoodClass23 d f a b cl scale pull good clT qs qt chain boundary kill induced reps
  have target : ∀ w, (pt (base ≫ red.map (liftT w) ≫ n.hom)).toAdd = dst (s w) := by
    intro w
    rw [← Category.assoc, hn, specialize]
  refine ⟨n, hn, ?_⟩
  exact specialN7JointLift23 red crys d compare f m phi n xc yc a b changeBasis
    D₀ pt inclD ζ j p geo l r s q src dst sur point inj mark base liftS liftT
    lift_comp source target velu basis cl scale pull X' good one negX clT hf₀ hf₁ actual

#print axioms specialN7JointRat23
end Q484.Crystal.NeroFirstCopy

