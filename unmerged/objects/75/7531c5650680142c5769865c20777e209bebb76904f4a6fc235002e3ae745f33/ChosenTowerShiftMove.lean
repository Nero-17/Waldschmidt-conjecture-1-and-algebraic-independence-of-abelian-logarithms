import Q484.HeightFull.ChosenTowerDiskMove
import Q484.HeightFull.ChosenTowerLocalBase
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Height Q484.Crystal Q484.Upper
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    {B G I : Type} [AddCommGroup B] [AddCommGroup G] [LinearOrder I]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
set_option maxHeartbeats 1400000
theorem chosenTowerShiftMove (E : WeierstrassCurve K) [E.IsElliptic] (W Z : PowerSeries K)
    (D : AddSubgroup E.toAffine.Point) (param : parameterDisk p K ≃+ D)
    (hp : ∀ q : parameterDisk p K, (param q).val = longGroupPoint E W Z q.val)
    (P : B →+ E.toAffine.Point) (π : I → G →+ B) (R Q : G) (n : ℕ) (hQ : N • Q = n • R)
    (e : Fin d ≃ Col I (PairIndex I)) (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
    (hscalar : ∀ y₀, (columnSplit I N ((shift y₀).toAdd ∘ e.symm)).1.1 = (columnSplit I N (y₀.toAdd ∘ e.symm)).1.1)
    (y : Multiplicative (Fin d → ZMod N)) (z : I → K) (u : I → Fin 2 → K) :
    let w := shift y
    let T := fun i : I => chosenGeneratorBase lab (w.toAdd ∘ e.symm) (.inl i)
    let a := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    (∀ i, rankArchTorusRow (π i) (D.comap P) a = QuotientAddGroup.mk' (D.comap P) (T i)) →
    (∀ i, ‖z i‖ ≤ ((p:ℝ)^6)⁻¹) → (∀ i, ‖u i 0‖ ≤ ((p:ℝ)^6)⁻¹) →
    (∀ i, P (π i R) = longGroupPoint E W Z (z i)) →
    (∀ i, u i 0 = (n:K)*(((columnSplit I N (w.toAdd ∘ e.symm)).1.1.val:K)/(N:K))*z i) →
    ∀ i, P (π i a) = P (T i) + longGroupPoint E W Z (u i 0) := by
  intro w T a hs hz hu hR he i
  have ha : N • a = (y.toAdd (e.symm .scalar)).val • (n • R) := by
    let b := basis.symm (columnSplit I N (y.toAdd ∘ e.symm)).1.2
    change N • ((y.toAdd (e.symm .scalar)).val • Q + b.val) = _
    rw [smul_add,show N • b.val = 0 from b.property,add_zero,smul_comm N (y.toAdd (e.symm .scalar)).val,hQ]
  refine chosenTowerDiskMove p E W Z D param hp P (π i) R a (T i) n _
    (chosenGeneratorKilled lab (w.toAdd ∘ e.symm) (.inl i)) ha (hs i) (z i) (u i 0) (hz i) (hu i) (hR i) ?_
  rw [he i]
  unfold w
  rw [hscalar y] <;> rfl
#print axioms chosenTowerShiftMove
end Q484.Signed.Direct
