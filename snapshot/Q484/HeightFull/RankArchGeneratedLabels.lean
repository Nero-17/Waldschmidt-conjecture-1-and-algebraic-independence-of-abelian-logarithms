import Q484.HeightFull.RankArchGeneratedRestriction
import Q484.HeightFull.RankStopSectionSubgroup
import Q484.HeightFull.RankArchGeneratedTor
import Q484.Height.PureTorsion
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection Q484.HeightGrid Q484.JointCrystal Q484.Upper
open Q484.Crystal Q484.Local Q484.Height.SigmaPeriods Q484.Signed.Direct Q484.Height.MarkedUnit Q484.Height.ComplexFactor
open scoped Classical
set_option maxHeartbeats 1800000
theorem rankArchGeneratedLabels {I G B F : Type} [LinearOrder I] [AddCommGroup G]
    [AddCommGroup B] [Field F] {N : ℕ} [NeZero N]
    (π : I → G →+ B)
    {T : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (T i j)]
    (πT : ∀ i j, T i j →+ B) (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
    (liftT : ∀ i j, G →+ T i j)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (c : killedBy N G ≃+ TorsionCoords I N) (Q₀ : G)
    (newRow : ∀ x, (c x).1 = coordinateKilledBy N I β (torsionProjection N (AddMonoidHom.pi π) x))
    (colT : ∀ x, (c x).1 = 0 → ∀ i j, liftT i j x.val =
      ((κ i j).symm (root ((c x).2 ⟨(i,j.val),j.property⟩)).val).val) :
    let U := AddSubgroup.zmultiples Q₀ ⊔ killedBy N G
    let π' := fun i => (π i).comp U.subtype
    let tors := (rankStopSectionTorsion N Q₀).trans c
    let fT := fun j : PairIndex I => (liftT j.val.1 ⟨j.val.2,j.property⟩).comp U.subtype
    (∀ a i, π' i (tors.symm a).val = (β.symm (a.1 i)).val) ∧
    (∀ (a : PairIndex I → ZMod N) j, fT j (tors.symm (0,a)).val =
      ((κ j.val.1 ⟨j.val.2,j.property⟩).symm (root (a j)).val).val) := by
  intro U π' tors fT
  let v := fun a => rankStopSectionTorsion N Q₀ (tors.symm a)
  have hv (a) : c (v a) = a := tors.apply_symm_apply a
  constructor
  · intro a i
    have e := newRow (v a)
    rw [hv] at e
    have e' := congrArg (coordinateKilledBy N I β).symm e
    rw [AddEquiv.symm_apply_apply] at e'
    exact congrArg (fun y : killedBy N (I → B) => y.val i) e'.symm
  · intro a j
    have e := colT (v (0,a)) (by rw [hv]) j.val.1 ⟨j.val.2,j.property⟩
    rw [hv] at e
    exact e
#print axioms rankArchGeneratedLabels
end Q484.HeightFull
