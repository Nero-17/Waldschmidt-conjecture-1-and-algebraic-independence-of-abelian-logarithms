import Q484.HeightFull.ChosenJinMove
import Q484.HeightFull.RankArchDiskDivision
import Q484.JointCrystal.CurveBoxChartPoints
namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.HeightDisk Q484.JointCrystal Q484.Upper
open scoped Classical
set_option maxHeartbeats 1800000
variable {I B G C L : Type} [LinearOrder I] [AddCommGroup B] [AddCommGroup G] [AddCommGroup C]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I (PairIndex I)) (β : killedBy N B ≃+ ZMod N × ZMod N)

theorem chosenJinShiftMultiple (Q R : I → B) (n : ℕ) (hQ : ∀ i, N • Q i = n • R i)
    (i : I) (a : ZMod N) (v : Fin 2 → ZMod N) :
    N • curveBoxMarkedPoint β Q i a v = (a.val*n) • R i := by
  have ht : N • curveBoxTorsion β (-v) = 0 := (β.symm ((-v) 0,(-v) 1)).property
  rw [curveBoxMarkedPoint,smul_add,ht,add_zero,smul_comm,hQ,mul_smul]

theorem chosenJinShift (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (cop : ¬ p ∣ N) (n : ℕ) (inc : B →+ C) (inj : Function.Injective inc)
    (D : AddSubgroup C) (param : parameterDisk p L ≃+ D)
    (size : Nat.card {a : C // N • a = 0} = N^2)
    (π : I → G →+ B) (R Q : G) (hQ : N • Q = n • R)
    (small : ∀ i, π i R ∈ D.comap inc) :
    let H := D.comap inc
    ∃ r : I → ZMod N × ZMod N,
    (∀ i, rankArchTorusRow (π i) H Q = QuotientAddGroup.mk' H (β.symm (r i)).val) ∧
    ∀ (c : PairIndex I → ZMod N) (f : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
      (y : Multiplicative (Fin d → ZMod N)) (i : I),
    let shift := rankArchShift idx r c (fun _ a _ => f a)
    let a := y.toAdd (idx.symm .scalar)
    let T := curveBoxMarkedPoint β 0 i a (curveBoxPair idx (.inl i) (shift y).toAdd)
    let A := curveBoxMarkedPoint β (fun j => π j Q) i a (curveBoxPair idx (.inl i) y.toAdd)
    N • T = 0 ∧ N • A = (a.val*n) • π i R ∧
      rankArchTorusRow (AddMonoidHom.id B) H A = QuotientAddGroup.mk' H T := by
  intro H
  have div := rankArchDiskDivision inc inj param cop β size π R Q n hQ small
  obtain ⟨r,hr⟩ := rankArchTorusRow_division β π H (n • R) Q hQ
    (fun i => by rw [map_nsmul]; exact div i)
  refine ⟨r,hr,?_⟩
  intro c f y i shift a T A
  let t := (columnSplit I N (y.toAdd ∘ idx.symm)).1
  have hT : T = (β.symm (t.2.1 i + a • r i)).val := by
    unfold T curveBoxMarkedPoint
    rw [Pi.zero_apply,smul_zero,zero_add]
    change (β.symm ((columnSplit I N ((shift y).toAdd ∘ idx.symm)).1.2.1 i)).val = _
    unfold shift
    rw [rankArchShift_split]
    rfl
  have hπ (j : I) : N • π j Q = n • π j R := by rw [← map_nsmul,hQ,map_nsmul]
  refine ⟨by rw [hT]; exact (β.symm _).property,
    chosenJinShiftMultiple β (fun j => π j Q) (fun j => π j R) n hπ i a _,?_⟩
  rw [hT]
  let q := QuotientAddGroup.mk' H
  have he : q (π i Q) = q (β.symm (r i)).val := hr i
  change q (a.val • π i Q + (β.symm (t.2.1 i)).val) = q (β.symm (t.2.1 i + a • r i)).val
  have ha : a • r i = a.val • r i := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]
  rw [ha,map_add,map_nsmul,he,map_add, map_nsmul,AddSubgroup.coe_add,AddSubgroup.coe_nsmul,
    map_add,map_nsmul,add_comm]

#print axioms chosenJinShiftMultiple
#print axioms chosenJinShift
end Q484.HeightGrid
