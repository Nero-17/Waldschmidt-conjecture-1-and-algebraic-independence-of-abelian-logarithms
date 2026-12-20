import Q484.HeightComplex.PoleFixedKtor
import Q484.HeightComplex.MarkedFixedProjection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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

theorem rankArchTowerAxis
    (π : ∀ j, Pt (S j) →+ A) (incMap : ∀ j, Additive Lˣ →+ Pt (S j))
    (hex : ∀ j y, π j y = 0 ↔ ∃ x, incMap j x = y)
    (φ : Pt G ≃+ fibreGroup π)
    (lT : ∀ j, G ⟶ S j) [∀ j, IsMonHom (lT j)]
    (hcomp : ∀ j y, mapFieldPoints (L := L) (lT j) y = realizedComponent π φ j y)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (hinc : ∀ j u, (incMap j u).toMul = unitPoint K L Unit (fun _ => u) ≫ incl j)
    (onto : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (hbetti : ∀ z, (basis z).1 = coordinateKilledBy N I β
      (torsionProjection N (realizedProjection π φ) (torsionProjection N (towerPoints K M L G) z)))
    (ktor : ∀ z w, torsionProjection N (towerPoints K M L G) z =
      torsionProjection N (realizedInjection π incMap hex φ) w →
      (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w)
    (root : ZMod N ≃+ killedBy N (Additive Mˣ))
    (hroot : algebraMap L ℂ (algebraMap M L ((root 1).val.toMul : M)) =
      Complex.exp (2 * Real.pi * Complex.I / N))
    (b : PairIndex I → ZMod N) (j : PairIndex I) :
    (mapFieldPoints (lT j) (basis.symm (0,b)).val).toMul =
      unitPoint K M Unit (fun _ => (root (b j)).val) ≫ incl j := by
  let w : killedBy N (PairIndex I → Additive Lˣ) :=
    ⟨fun k => Additive.ofMul (Units.map (algebraMap M L).toMonoidHom (root (b k)).val.toMul),by
      change N • (fun k => Additive.ofMul (Units.map (algebraMap M L).toMonoidHom
        (root (b k)).val.toMul)) = 0
      funext k
      change Units.map (algebraMap M L).toMonoidHom (root (b k)).val.toMul ^ N = 1
      rw [← map_pow,show (root (b k)).val.toMul ^ N = 1 from (root (b k)).property,map_one]⟩
  obtain ⟨z,hz⟩ := onto (torsionProjection N (realizedInjection π incMap hex φ) w)
  have he : towerPoints K M L G z.val = φ.symm (fibreInjection π incMap hex w.val) :=
    congrArg Subtype.val hz
  have eq : basis z = (0,b) := by
    apply Prod.ext
    · change (basis z).1 = 0
      rw [hbetti, ← map_zero (coordinateKilledBy N I β)]
      apply congrArg
      apply Subtype.ext
      change fibreProjection π (φ (towerPoints K M L G z.val)) = 0
      rw [he,φ.apply_symm_apply]
      rfl
    · have hw := hpRootKtor basis root hroot (basis.symm (0,b)) w (by
        intro k
        rw [basis.apply_symm_apply]
        rfl)
      rw [basis.apply_symm_apply] at hw
      exact (ktor z w hz).trans hw.symm
  rw [← eq,basis.symm_apply_apply]
  have hv : mapFieldPoints (lT j) (towerPoints K M L G z.val) = incMap j (w.val j) := by
    rw [hcomp,he]
    change fibreComponent π j (φ (φ.symm (fibreInjection π incMap hex w.val))) = _
    rw [φ.apply_symm_apply]
    rfl
  apply Additive.ofMul.injective
  apply towerPoints_injective K M L (S j)
  apply Additive.toMul.injective
  change towerArrow K M L ≫ z.val.toMul ≫ lT j =
    towerArrow K M L ≫ unitPoint K M Unit (fun _ => (root (b j)).val) ≫ incl j
  rw [← Category.assoc,← Category.assoc (towerArrow K M L) (unitPoint K M Unit _),poleTowerPoint]
  exact (congrArg Additive.toMul hv).trans (hinc j _)

theorem rankArchTowerAxisScheme [Fintype I]
    {B : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B]
    (f : ∀ j, S j ⟶ B) (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : Pt B ≃+ A)
    (incMap : ∀ j, Additive Lˣ →+ Pt (S j))
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ x, incMap j x = y)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (hinc : ∀ j u, (incMap j u).toMul = unitPoint K L Unit (fun _ => u) ≫ incl j)
    (onto : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (root : ZMod N ≃+ killedBy N (Additive Mˣ))
    (hroot : algebraMap L ℂ (algebraMap M L ((root 1).val.toMul : M)) =
      Complex.exp (2 * Real.pi * Complex.I / N)) :
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
    (∀ z, (basis z).1 = coordinateKilledBy N I β
      (torsionProjection N (realizedProjection π φ) (torsionProjection N (towerPoints K M L G) z))) →
    (∀ z w, torsionProjection N (towerPoints K M L G) z =
      torsionProjection N (realizedInjection π incMap hex φ) w →
      (basis z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w) →
    ∀ (b : PairIndex I → ZMod N) (j : PairIndex I),
    (mapFieldPoints (v ≫ Pi.π S j) (basis.symm (0,b)).val).toMul =
      unitPoint K M Unit (fun _ => (root (b j)).val) ≫ incl j := by
  intro π φ hbetti ktor
  exact rankArchTowerAxis π incMap hex φ (fun j => v ≫ Pi.π S j)
    (fun _ _ => rfl) incl hinc onto basis β hbetti ktor root hroot

#print axioms rankArchTowerAxisScheme
#print axioms rankArchTowerAxis
end Q484.Height
