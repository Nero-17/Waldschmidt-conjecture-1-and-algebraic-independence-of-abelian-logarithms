import Q484.HeightFull.ChosenTowerBad
import Q484.HeightFull.RankStopMassShift
import Q484.HeightFull.ChosenActualShiftAt
import Q484.Height.ColumnSplitField
import Q484.Division.MarkedAbove
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Upper Q484.Crystal Q484.Readout Q484.Geometry
variable {I K M L : Type} [LinearOrder I] [Field K] [NumberField K]
  [Field M] [NumberField M] [Field L] [Algebra K M] [Algebra K L] [Algebra M L]
  [IsScalarTower K M L] {d : ℕ} [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (ix : Fin d ≃ Col I (PairIndex I))
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
set_option quotPrecheck false


local notation "FinPts" => schemePoints G (Over.mk (fieldSpecMap K M))
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

open Q484.HeightGrid Q484.Scales Q484.Signed.Direct Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

include ix in
theorem chosenTowerGeoBad :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ (mult : ℕ) (basis : killedBy N FinPts ≃+ TorsionCoords I N)
      (Q : FinPts) (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
      (hs : Function.Surjective (torsionProjection N (towerPoints K M L G)))
      (q : ExtPts) (hq : N • q = mult • restrictPoints G (fieldPointArrow K L) R)
      {B : Type} [AddCommGroup B] {H : I → Type} [∀ i, AddCommGroup (H i)]
      (lab : killedBy N B ≃+ ZMod N × ZMod N)
      (row : ∀ i, ExtPts →+ H i) (inc : ∀ i, B →+ H i)
      (ht : ∀ a i, row i (towerPoints K M L G (basis.symm a).val) =
        inc i (lab.symm (a.1 i)).val)
      (hz : ∀ i, row i q = 0)
      (hinj : ∀ i, Function.Injective (fun z : killedBy N B => inc i z.val))
      (V A : Type),
    let proj := fun i => (row i).comp (towerPoints K M L G)
    ∃ rr : I → ZMod N × ZMod N, (∀ i, proj i (mult • Q) = inc i (lab.symm (rr i)).val) ∧
    ∃ (except : V → A → Finset Y) (ok : Y → Prop),
      (∀ v u, (except v u).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y) ∧
      (∀ v u y, y ∉ except v u → ok y) ∧
      ∀ y : Y, ok y → ∀ i : I, proj i
        (orbitMarkedPoint (mult • Q) basis (y.toAdd ∘ ix.symm)) ≠ 0 := by
  filter_upwards [chosenTowerBad ix] with m del
  intro k hk nz N Y mult basis Q hQ hs q hq B _ H _ lab row inc ht hz hinj V A proj
  obtain ⟨rr,hr⟩ := rankStopMassShiftRow G R mult basis Q hQ hs q hq
    (B:=fun _ => B) (fun _ => lab) row inc ht hz
  obtain ⟨chart,hcard,good⟩ := del k hk (B:=fun _ => B) (fun _ => lab)
    (mult • Q) basis proj inc ht hinj rr hr
  exact ⟨rr,hr,fun _ _ => chart,fun y => y ∉ chart,fun _ _ => hcard,fun _ _ _ h => h,good⟩

#print axioms chosenTowerGeoBad
end Q484.Height
