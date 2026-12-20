import Q484.HeightComplex.PoleTowerUnit
import Q484.Height.RootReduction
import Q484.Height.PureTorsion
import Q484.Height.MarkedKummer
import Q484.Height.FibreRealization
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable {K F L I : Type} [Field K] [Field F] [Field L] [IsAlgClosed L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [Algebra F ℂ] [Algebra L ℂ] [IsScalarTower F L ℂ] [LinearOrder I]
    {N : ℕ} [NeZero N]

theorem rankStopRootValue (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hr : algebraMap F ℂ ((root 1).val.toMul : F) =
      Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
    (m : ZMod N) (z : killedBy N (Additive Lˣ))
    (hz : Units.map (algebraMap F L).toMonoidHom (root m).val.toMul = z.val.toMul) :
    canonicalBettiRoot L N (NeZero.ne N) z = m := by
  have h1 : Units.map (algebraMap F L).toMonoidHom (root 1).val.toMul =
      canonicalRoot L N (NeZero.ne N) := by
    apply Units.ext
    apply (algebraMap L ℂ).injective
    change algebraMap L ℂ (algebraMap F L ((root 1).val.toMul : F)) = _
    rw [← IsScalarTower.algebraMap_apply F L ℂ,hr,canonicalRoot_spec]
  have hm : (root m).val.toMul = (root 1).val.toMul ^ m.val := by
    have h : root m = m.val • root 1 := by
      rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    exact congrArg (fun x : killedBy N (Additive Fˣ) => x.val.toMul) h
  exact (canonicalBettiRoot_pow L N (NeZero.ne N) z m.val
    (by rw [← hz,hm,map_pow,h1])).trans (ZMod.natCast_zmod_val m)

set_option maxHeartbeats 1400000 in
theorem rankStopRoot {G G₀ : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    {S : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    (r₀ : G ⟶ G₀) [IsMonHom r₀]
    (v : ∀ j, G₀ ⟶ S j) [∀ j, IsMonHom (v j)]
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (emb : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (inj : ∀ j, Function.Injective (emb j))
    (hemb : ∀ j a, (emb j a).toMul = unitPoint K L Unit (fun _ => a) ≫ incl j)
    (i : (PairIndex I → Additive Lˣ) →+ schemePoints G₀ (Over.mk (fieldSpecMap K L)))
    (hi : ∀ j a, mapFieldPoints (v j) (i a) = emb j (a j))
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K F))) ≃+ TorsionCoords I N)
    (e : killedBy N (schemePoints G (Over.mk (fieldSpecMap K F))) ≃+
      killedBy N (schemePoints G₀ (Over.mk (fieldSpecMap K F))))
    (he : ∀ z, e z = torsionProjection N (mapFieldPoints r₀) z)
    (first : ∀ z w, torsionProjection N (towerPoints K F L G₀) z = torsionProjection N i w →
      ((e.symm.trans basis) z).1 = 0)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (hr : algebraMap F ℂ ((root 1).val.toMul : F) =
      Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)))
    (lift : ∀ b, (basis b).1 = 0 → ∀ j,
      (mapFieldPoints (r₀ ≫ v j) b.val).toMul =
        unitPoint K F Unit (fun _ => (root ((basis b).2 j)).val) ≫ incl j) :
    ∀ z w, torsionProjection N (towerPoints K F L G₀) z = torsionProjection N i w →
      ((e.symm.trans basis) z).2 =
        coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w := by
  intro z w hz
  funext j
  symm
  apply rankStopRootValue root hr
  apply poleTowerUnit (v j) (incl j) (emb j) (inj j) (hemb j) z.val
  · have h := lift (e.symm z) (first z w hz) j
    have eq : mapFieldPoints r₀ (e.symm z).val = z.val :=
      congrArg Subtype.val ((he _).symm.trans (e.apply_symm_apply z))
    rw [← eq]
    change ((e.symm z).val.toMul ≫ r₀) ≫ v j = _
    rw [Category.assoc]
    exact h
  · have eq : towerPoints K F L G₀ z.val = i w.val := congrArg Subtype.val hz
    rw [eq]
    exact hi j w.val

theorem rankStopRootInj {H : Type} (emb : Additive Lˣ → H) (value : H → ℂ)
    (axis : ∀ a, value (emb a) = algebraMap L ℂ (a.toMul : L)) : Function.Injective emb := by
  intro a b hab
  apply Additive.toMul.injective
  apply Units.ext
  apply (algebraMap L ℂ).injective
  rw [← axis,← axis,hab]

variable {A X : Type} [AddCommGroup A] [AddCommGroup X]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  (π : ∀ j, H j →+ A) (incMap : ∀ j, Additive Lˣ →+ H j)
  (hex : ∀ j y, π j y = 0 ↔ ∃ z, incMap j z = y)
  (φ : X ≃+ fibreGroup π)

theorem rankStopRootComponent (j : PairIndex I) (a : PairIndex I → Additive Lˣ) :
    realizedComponent π φ j (realizedInjection π incMap hex φ a) = incMap j (a j) := by
  change fibreComponent π j (φ (φ.symm (fibreInjection π incMap hex a))) = _
  rw [φ.apply_symm_apply]
  rfl

theorem rankStopRootFirst {Z : Type} [AddCommGroup Z]
    (tower : Z →+ X) (b : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (hb : ∀ z, (b z).1 = coordinateKilledBy N I β
      (torsionProjection N (realizedProjection π φ) (torsionProjection N tower z))) :
    ∀ z w, torsionProjection N tower z =
      torsionProjection N (realizedInjection π incMap hex φ) w → (b z).1 = 0 := by
  intro z w h
  rw [hb,h]
  have hz : torsionProjection N (realizedProjection π φ)
      (torsionProjection N (realizedInjection π incMap hex φ) w) = 0 := by
    apply Subtype.ext
    change fibreProjection π (φ (φ.symm (fibreInjection π incMap hex w.val))) = 0
    rw [φ.apply_symm_apply]
    rfl
  rw [hz,map_zero]

end Q484.HeightFull
#print axioms Q484.HeightFull.rankStopRootFirst
#print axioms Q484.HeightFull.rankStopRoot
