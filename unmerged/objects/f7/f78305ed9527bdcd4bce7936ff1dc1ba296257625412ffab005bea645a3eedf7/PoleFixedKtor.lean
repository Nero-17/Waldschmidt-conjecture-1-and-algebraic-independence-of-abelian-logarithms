import Q484.HeightComplex.PoleRootKtor
import Q484.HeightComplex.PoleTowerUnit
import Q484.Height.FibreRealization
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open IntegralTorus Q484.Geometry Q484.Readout Q484.Crystal Q484.Mixed
variable {I K M L A : Type} [LinearOrder I] [AddCommGroup A] [Field K] [Field M] [Field L]
  [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L] [Algebra L ℂ] [IsAlgClosed L]
  {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
  {S : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
  {N : ℕ} [NeZero N]
local notation "Pt" => fun T => schemePoints T (Over.mk (fieldSpecMap K L))
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem hpFixedKtor
    (π : ∀ j, Pt (S j) →+ A) (incMap : ∀ j, Additive Lˣ →+ Pt (S j))
    (hex : ∀ j y, π j y = 0 ↔ ∃ x, incMap j x = y)
    (φ : Pt G ≃+ fibreGroup π)
    (lT : ∀ j, G ⟶ S j) [∀ j, IsMonHom (lT j)]
    (hcomp : ∀ j y, mapFieldPoints (L := L) (lT j) y = realizedComponent π φ j y)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (hinc : ∀ j u, (incMap j u).toMul = unitPoint K L Unit (fun _ => u) ≫ incl j)
    (value : ∀ j, Pt (S j) → ℂ)
    (axis : ∀ j (m : Additive Lˣ), value j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j)) =
      algebraMap L ℂ (m.toMul : L))
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (hbetti : ∀ z, (basis z).1 = coordinateKilledBy N I β
      (torsionProjection N (realizedProjection π φ) (torsionProjection N (towerPoints K M L G) z)))
    (root : ZMod N ≃+ killedBy N (Additive Mˣ))
    (hroot : algebraMap L ℂ (algebraMap M L ((root 1).val.toMul : M)) =
      Complex.exp (2 * Real.pi * Complex.I / N))
    (ker : ∀ z, (basis z).1 = 0 → ∀ j, (mapFieldPoints (lT j) z.val).toMul =
      unitPoint K M Unit (fun _ => (root ((basis z).2 j)).val) ≫ incl j) :
    ∀ z w, torsionProjection N (towerPoints K M L G) z =
      torsionProjection N (realizedInjection π incMap hex φ) w →
      (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w := by
  intro z w he
  have eq : towerPoints K M L G z.val = φ.symm (fibreInjection π incMap hex w.val) :=
    congrArg Subtype.val he
  have hz : (basis z).1 = 0 := by
    rw [hbetti, ← map_zero (coordinateKilledBy N I β)]
    apply congrArg
    apply Subtype.ext
    change fibreProjection π (φ (towerPoints K M L G z.val)) = 0
    rw [eq,φ.apply_symm_apply]
    rfl
  refine hpRootKtor basis root hroot z w ?_
  intro j
  have hv (m : Additive Lˣ) : value j (incMap j m) = algebraMap L ℂ (m.toMul : L) := by
    rw [← axis j m, ← hinc j m]
    rfl
  have inj : Function.Injective (incMap j) := by
    intro a b h
    apply Additive.toMul.injective
    apply Units.ext
    apply (algebraMap L ℂ).injective
    rw [← hv,← hv,h]
  refine poleTowerUnit (lT j) (incl j) (incMap j) inj (hinc j) z.val _ _ (ker z hz j) ?_
  rw [hcomp,eq]
  change fibreComponent π j (φ (φ.symm (fibreInjection π incMap hex w.val))) = _
  rw [φ.apply_symm_apply]
  rfl

#print axioms hpFixedKtor
end Q484.Height
