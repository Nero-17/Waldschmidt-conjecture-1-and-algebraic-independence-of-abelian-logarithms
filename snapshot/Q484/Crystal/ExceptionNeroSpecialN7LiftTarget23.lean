import Q484.Crystal.ExceptionNeroSpecialN7JointLift23
import Q484.Crystal.ExceptionNeroSpecialN7AdjustMark23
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

theorem specialN7LiftTarget23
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
    {A A' G G' : Type} (r : A → G) (s : A' → G') (q : A → A')
    (src : G → D₀.Point) (dst : G' → D₀.Point)
    (sur : Function.Surjective r)
    (point : (U ⟶ red.obj S) → G) (inj : Function.Injective point)
    (mark : ∀ P, (pt (P ≫ (m.trans phi).hom)).toAdd = src (point P))
    (base : U ⟶ red.obj R)
    (liftS : A → (R ⟶ S)) (liftT : A' → (R ⟶ T))
    (lift_comp : ∀ z, liftS z ≫ f = liftT (q z))
    (source : ∀ z, point (base ≫ red.map (liftS z)) = r z)
    (pointT : (U ⟶ red.obj T) → G')
    (specialize : ∀ w, pointT (base ≫ red.map (liftT w)) = s w)
    (u₀ v₀ : traceEndRing D₀)
    (vu : ∀ x, v₀.val (u₀.val x) = x) (uv : ∀ x, u₀.val (v₀.val x) = x)
    (readT : ∀ P, u₀.val (pt (P ≫ n₀.hom)).toAdd = dst (pointT P))
    (velu : ∀ z, dst (s (q z)) = (firstQuotientArrow (2*ζ+1) j l).val (src (r z)))
    (basis : Module.Basis (Fin 2) k E)
    {F F' : Type*} [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (cl : F →ₗ[k] V) (scale : F) (pull : F' →ₐ[k] F) (X' : F')
    (good : Submodule k F') (one : (1 : F') ∈ good) (negX : -X' ∈ good)
    (clT : good →ₗ[k] E)
    (hf₀ : clT ⟨1,one⟩ = basis 0) (hf₁ : clT ⟨-X',negX⟩ = basis 1)
    (actual : ∀ g : good, a ((d.map f.op).hom (b.symm (clT g))) = cl (pull g.val * scale)) :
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
  obtain ⟨n, hn⟩ := specialN7AdjustMark23 n₀ D₀ pt (fun e => by
    obtain ⟨c, hc, _⟩ := geo e
    exact ⟨c, hc⟩) u₀ v₀ vu uv (fun P => dst (pointT P)) readT
  have target : ∀ w, (pt (base ≫ red.map (liftT w) ≫ n.hom)).toAdd = dst (s w) := by
    intro w
    rw [← Category.assoc, hn, specialize]
  refine ⟨n, hn, ?_⟩
  exact specialN7JointLift23 red crys d compare f m phi n xc yc a b changeBasis
    D₀ pt inclD ζ j p geo l r s q src dst sur point inj mark base liftS liftT
    lift_comp source target velu basis cl scale pull X' good one negX clT hf₀ hf₁ actual

#print axioms specialN7LiftTarget23
end Q484.Crystal.NeroFirstCopy
