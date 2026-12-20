import Q484.CrystalFull.TransportAvoidKernelSmallChart
import Q484.CrystalFull.TransportIntegralInjectAffine
namespace Q484.Crystal
universe u
open Q484.CrystalFull Filter IsLocalRing
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
theorem transport_vertical_small_chosen {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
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
    {U : Type u} [CommRing U] [Algebra R U] [Algebra B.CoordinateRing U]
    [IsScalarTower R B.CoordinateRing U] [IsLocalization.Away d U]
    (l : B.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] (B.map (algebraMap R F)).FunctionField)
    (_inj : Function.Injective j)
    (hjf : ∀ x, j (l x) = u₀ (algebraMap (B.map (algebraMap R F)).CoordinateRing
      (B.map (algebraMap R F)).FunctionField ((traceCurveExtension B F).affine x)))
    (hj : ∀ x, j (algebraMap B.CoordinateRing U x) =
      algebraMap (B.map (algebraMap R F)).CoordinateRing (B.map (algebraMap R F)).FunctionField
        ((traceCurveExtension B F).affine x)) :
    TraceChartAction ((residue O).comp (algebraMap R O))
      (fun b => if b then pdLocY B U + algebraMap R U c else pdLocX B U)
      (fun b => if b then l (traceFrobY B) + algebraMap R U c else l (traceFrobX B))
      D D (β^n : AddMonoid.End D.toAffine.Point) := by
  letI : Algebra O E.toAffine.FunctionField :=
    ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  letI : Algebra R E.toAffine.FunctionField :=
    ((algebraMap F E.toAffine.FunctionField).comp (algebraMap R F)).toAlgebra
  let jU : U →ₐ[R] E.toAffine.FunctionField :=
    { m.toAlgHom.toRingHom.comp j.toRingHom with
      commutes' := fun r => by
        change m (j (algebraMap R U r)) = _
        rw [j.commutes]
        exact m.commutes (algebraMap R F r) }
  have clear : ∀ s : O, ∃ r t : R, r ≠ 0 ∧ algebraMap R O r * s = algebraMap R O t := by
    intro s
    obtain ⟨t,r,hr,h⟩ := IsFractionRing.div_surjective R (algebraMap O F s)
    have hr' := nonZeroDivisors.ne_zero hr
    refine ⟨r,t,hr',?_⟩
    apply IsFractionRing.injective (↥O) F
    rw [map_mul,←tower,←tower,←h,mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr')]
  let i := j.comp (IsScalarTower.toAlgHom R B.CoordinateRing U)
  obtain ⟨i',inj',hx',hy',_⟩ := transport_integral_affine_range (K:=F) B (fun _ => rfl)
  have ix : i (traceFrobX B) = traceGenericX (B.map (algebraMap R F)) := by
    change j (algebraMap B.CoordinateRing U _) = _
    rw [hj,(traceCurveExtension B F).x]
    rfl
  have iy : i (traceFrobY B) = traceGenericY (B.map (algebraMap R F)) := by
    change j (algebraMap B.CoordinateRing U _) = _
    rw [hj,(traceCurveExtension B F).y]
    rfl
  have ii : Function.Injective i := by
    rw [trace_transport_u_ext B i i' (ix.trans hx'.symm) (iy.trans hy'.symm)]
    exact inj'
  have val (z : B.CoordinateRing) : jU (l z) = p (jU (algebraMap B.CoordinateRing U z)) := by
    change m (j (l z)) = p (m (j (algebraMap B.CoordinateRing U z)))
    rw [hjf,hj]
    exact (DFunLike.congr_fun co _).symm
  rw [tower] at hy
  exact transport_vertical_small_chart (R := R) (L := U) O E D a β T g rat ne red sur spec comm n A p hp W ge gd
    (fun r => congrArg (algebraMap F E.toAffine.FunctionField) (tower r))
    ((algebraMap F E.toAffine.FunctionField).injective.comp (IsFractionRing.injective R F))
    clear (fun _ => rfl) B d l jU (m.injective.comp ii) c
    ((congrArg m ix).trans hx) ((congrArg m iy).trans hy) (val _) (val _)
#print axioms transport_vertical_small_chosen
end Q484.Crystal
