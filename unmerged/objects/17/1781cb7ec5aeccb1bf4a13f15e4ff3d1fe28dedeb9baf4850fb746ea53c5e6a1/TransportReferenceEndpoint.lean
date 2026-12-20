import Q484.CrystalFull.TransportAvoidKernelSmallChosen
import Q484.CrystalFull.TransportVerticalReferenceChosen
namespace Q484.Crystal
universe u
open Q484.CrystalFull Filter IsLocalRing
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
theorem transport_vertical_reference_endpoint {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (E : WeierstrassCurve F) [E.IsElliptic] (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    [DecidableEq E.toAffine.FunctionField]
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (sur : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ x, red ((a^n) x) = (β^n) (red x))
    (n : ℕ) (A : TraceAtlas E.toAffine)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (hp : tracePullEval A (a^n) p)
    (W : WeierstrassCurve O) (ge : W.map (algebraMap O F) = E) (gd : W.map (residue O) = D)
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R O] [Algebra R F] [IsFractionRing R F]
    (tower : ∀ r, algebraMap R F r = algebraMap O F (algebraMap R O r))
    (B : WeierstrassCurve.Affine R) (d : B.CoordinateRing) (c : R)
    (m : (B.map (algebraMap R F)).FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u₀ : (B.map (algebraMap R F)).FunctionField →ₐ[F] (B.map (algebraMap R F)).FunctionField)
    (hx : m (traceGenericX (B.map (algebraMap R F))) = traceGenericX E.toAffine)
    (hy : m (traceGenericY (B.map (algebraMap R F))) = traceGenericY E.toAffine -
      algebraMap F E.toAffine.FunctionField (algebraMap R F c))
    (co : p.comp m.toAlgHom = m.toAlgHom.comp u₀)
    (b : pdInfinityRing B) (e : B.CoordinateRing) (hm : ℕ) :
    letI : Algebra R E.toAffine.FunctionField :=
      ((algebraMap F E.toAffine.FunctionField).comp (algebraMap R F)).toAlgebra
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap F E.toAffine.FunctionField (algebraMap R F c)
    ∀ (i : B.CoordinateRing →ₐ[R] E.toAffine.FunctionField)
      (k : pdInfinityRing B →ₐ[R] E.toAffine.FunctionField)
      (j : pdAffineIntersection B →ₐ[R] E.toAffine.FunctionField),
    (∀ a, j (algebraMap B.CoordinateRing (pdAffineIntersection B) a) = i a) →
    i (traceFrobX B) = x → i (traceFrobY B) = y →
    k (traceFrobT B) = x/y → k (traceFrobZ B) = y⁻¹ →
    TransportReferenceIntegral R x y (p x) (p y) (i d) (i e) (k b) hm →
    let Y := B.map (algebraMap R F)
    let X := traceGenericX Y
    let Z := traceGenericY Y
    Z ≠ 0 ∧ ∃ (I : B.CoordinateRing →ₐ[R] Y.FunctionField)
      (G : pdInfinityRing B →ₐ[R] Y.FunctionField)
      (J : pdAffineIntersection B →ₐ[R] Y.FunctionField),
    (∀ a, J (algebraMap B.CoordinateRing (pdAffineIntersection B) a) = I a) ∧
    I (traceFrobX B) = X ∧ I (traceFrobY B) = Z ∧
    G (traceFrobT B) = X/Z ∧ G (traceFrobZ B) = Z⁻¹ ∧
    TransportReferenceIntegral R X Z (u₀ X) (u₀ Z) (I d) (I e) (G b) hm ∧
    (∀ {U : Type u} [CommRing U] [Algebra R U] [Algebra B.CoordinateRing U]
    [IsScalarTower R B.CoordinateRing U] [IsLocalization.Away d U]
    (l : B.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] (B.map (algebraMap R F)).FunctionField)
    (_inj : Function.Injective j)
    (hjf : ∀ x, j (l x) = u₀ (algebraMap (B.map (algebraMap R F)).CoordinateRing
      (B.map (algebraMap R F)).FunctionField ((traceCurveExtension B F).affine x)))
    (hj : ∀ x, j (algebraMap B.CoordinateRing U x) =
      algebraMap (B.map (algebraMap R F)).CoordinateRing (B.map (algebraMap R F)).FunctionField
        ((traceCurveExtension B F).affine x)),
    TraceChartAction ((residue O).comp (algebraMap R O))
      (fun b => if b then pdLocY B U + algebraMap R U c else pdLocX B U)
      (fun b => if b then l (traceFrobY B) + algebraMap R U c else l (traceFrobX B))
      D D (β^n : AddMonoid.End D.toAffine.Point)) := by
  intro x y i k j ia ix iy it iz given Y X Z
  obtain ⟨I,G,J,h,ha,hx',hy',ht,hz,hb,he,hd,_⟩ :=
    transport_vertical_reference_chosen B (D := Y) (E := E) rfl m p u₀ co hx hy given b e d i k j ia ix iy it iz rfl rfl rfl
  refine ⟨?_,I,G,J,ha,hx',hy',ht,hz,?_,?_⟩
  · have hz' := (IsLocalization.Away.algebraMap_isUnit (traceFrobY B)
      (S := pdAffineIntersection B)).map J
    rw [ha,hy'] at hz'
    exact hz'.ne_zero
  · rw [hd,he,hb]
    exact h
  · intro U _ _ _ _ _ l j' inj hjf hj
    exact transport_vertical_small_chosen (R := R) O E D a β T g rat ne red sur spec comm n A p hp W ge gd
      tower B d c m u₀ hx hy co l j' inj hjf hj
#print axioms transport_vertical_reference_endpoint
end Q484.Crystal
