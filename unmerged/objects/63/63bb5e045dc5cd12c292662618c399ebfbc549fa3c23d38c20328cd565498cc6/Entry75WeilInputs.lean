import Q484.SingleCrystal.CurveChosenWave
import Q484.SingleCrystal.WindowWeil
import Q484.SingleCrystal.WindowRigidSection
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry
attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart
attribute [local instance] WindowTorus.group WindowTorus.comm
local instance entry75WeilInputsPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true

theorem entry75WeilInputs {I K L : Type} [LinearOrder I] [Fintype I]
    [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L] [CharZero L] [DecidableEq K]
    {W W₀ : WeierstrassCurve.Affine K} [W.IsElliptic] [Algebra K ℂ] [IsScalarTower K L ℂ]
    (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
    (E : Matrix (Fin 2) (Fin 2) ℤ) (P : I → W.Point)
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ moving.A.variety)
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)] [∀ j, IsMonHom (f j)]
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (weilA : WindowWeil W L) (weilB : WindowWeil W₀ L)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((weilA.e l.val l.property.ne_zero x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, WindowRigidSection l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K (WindowTorus.waveComult K)) (i j)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (weilA.e l.val l.property.ne_zero)) :
    ∃ e : ∀ l : Nat.Primes, killedBy l.val (Point (W.baseChange L)) →+ (killedBy l.val (Point (W.baseChange L)) →+ killedBy l.val (Additive Lˣ)),
    (∀ l v, e l v v = 0) ∧
    (∀ l : Nat.Primes, ∀ (x y : killedBy l.val (Point (W.baseChange L))),
      x.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((e l x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val)) ∧
    (∀ l : Nat.Primes, ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e l v w) =
      e l (torsionTranslate l.val g v) (torsionTranslate l.val g w)) ∧
    ∃ _D : (∀ l : Nat.Primes, ∀ j : PairIndex I, CurveRigidGeometry l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K (WindowTorus.waveComult K)) (i j)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (e l)),
    (∀ (p : Nat.Primes) (n : ℕ), PerfectWeil W L (p.val^n) ∧ PerfectWeil W₀ L (p.val^n)) := by
  exact ⟨(fun l => weilA.e l.val l.property.ne_zero), (fun l => weilA.alt l.val l.property.ne_zero),
    comparison, weilA.kernel, (fun l j => (D l j).geometry (moving.div l.val l.property.pos)),
    weilA.pairings weilB moving.betti reference.betti⟩

#print axioms entry75WeilInputs
end Q484.JointCrystal
