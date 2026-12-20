import Q484.HeightFull.ChosenTowerBad
import Q484.HeightFull.RankStopTowerProj

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem chosenTowerLocalBad {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    (e : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {B K G C : Type} [AddCommGroup B] [AddCommGroup C]
      [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
      (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
      (hpN : ¬ p ∣ N) (n : ℕ) (R Q : G) (hQ : N • Q = R)
      (basis : killedBy N G ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (P : B →+ C) (inj : Function.Injective P)
      (D : AddSubgroup C) (param : parameterDisk p K ≃+ D)
      (size : Nat.card {a : C // N • a = 0} = N^2)
      (π : I → G →+ B)
      (ht : ∀ (a : TorsionCoords I N) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
      (small : ∀ i, π i R ∈ D.comap P)
      (ok : Y → Prop) (bad : Finset Y)
      (hb : bad.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y)
      (hg : ∀ y ∉ bad, ok y),
    let proj := fun i => rankArchTorusRow (π i) (D.comap P)
    ∃ (keep : Y → Prop) (except : Finset Y),
      except.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      (∀ y ∉ except, ok y ∧ keep y) ∧
      ∀ y, keep y → ok y ∧ ∀ i, proj i (orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)) ≠ 0 := by
  filter_upwards [chosenGeneratorDeleteAll e,chosenDeleteBudget (2*(Fintype.card I+4))] with m del bud
  intro k hk nz N Y B K G C _ _ _ _ _ _ _ p _ _ hpN n R Q hQ basis β P inj D param size π ht small ok bad hb hg proj
  obtain ⟨r,q,_,_,_,ht',hinj,_,horbit,rr,hrr⟩ :=
    rankStopTowerProj p hpN n R Q hQ basis β P inj D param size π ht small
  let shift := rankArchShift e rr 0 (fun _ _ _ => 0)
  obtain ⟨chart,hc,_,good⟩ := del k hk β shift
  have hhalf : chart.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y := by
    have hbudget : (Fintype.card I + 4) * (2 * ⌊smoothR m⌋₊^40) ≤ N^2 := by
      rw [← mul_assoc,mul_comm _ 2]
      exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ 4)).trans (bud k hk)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card I+4 by omega)
    rw [← mul_assoc,mul_comm (Fintype.card I+4),mul_assoc]
    exact (Nat.mul_le_mul_left _ hbudget).trans hc
  let keep := fun y : Y => ok y ∧ y ∉ chart
  refine ⟨keep,bad ∪ chart,?_,?_,?_⟩
  · refine (Nat.mul_le_mul_right _ (Finset.card_union_le bad chart)).trans ?_
    linarith only [hb,hhalf]
  · intro y hy
    have h := hg y (fun h => hy (Finset.mem_union_left _ h))
    exact ⟨h,h,fun h => hy (Finset.mem_union_right _ h)⟩
  intro y hy
  refine ⟨hy.1,fun i hz => good y hy.2 (.inl i) ?_⟩
  let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
  let lab := rankArchTorusBasis U (show killedBy N G ≤ U from le_sup_right) basis
  let inc := QuotientAddGroup.mk' (D.comap P)
  have hrow : proj i (orbitMarkedPoint (n • Q) basis (y.toAdd ∘ e.symm)) =
      inc (chosenGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i)) := by
    rw [← horbit]
    exact rankFamilyRow_shift e (B:=fun _ => B) (fun _ => β) lab
      (fun j => (proj j).comp U.subtype) (fun _ => inc) ht' q rr hrr 0 0 y i
  let a := (columnSplit I N ((shift y).toAdd ∘ e.symm)).1.2.1 i
  have he : β.symm a = 0 := hinj (hrow.symm.trans (hz.trans (map_zero inc).symm))
  exact congrArg Subtype.val he

#print axioms chosenTowerLocalBad
end Q484.HeightGrid
