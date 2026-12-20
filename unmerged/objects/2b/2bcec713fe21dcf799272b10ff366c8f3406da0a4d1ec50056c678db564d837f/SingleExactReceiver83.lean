import Q484.SignedFull.SingleChartBudget
import Q484.SignedFull.AxisSinglePerm
import Q484.HeightFull.ChosenTowerBad
import Q484.HeightFull.RankStopTowerProj

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem rank83SingleExactReceiver {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    (e : Fin d ≃ SingleCol I (PairIndex I)) :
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
      (c : PairIndex I → ZMod N)
      (f : ZMod N → (I → ZMod N × ZMod N) → PureCopies (ZMod N) → PairIndex I → ZMod N),
    let proj := fun i => rankArchTorusRow (π i) (D.comap P)
    let label := fun y : Y => columnSplit I N ((y.toAdd ∘ e.symm) ∘ collapseCol)
    ∃ (rr : I → ZMod N × ZMod N) (shift : Equiv.Perm Y) (chart : Finset Y),
      (∀ y, label (shift y) = rankArchShiftLabels rr c f (label y)) ∧
      (∀ y, label (shift.symm y) = (rankArchShiftLabels rr c f).symm (label y)) ∧
      chart.card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
      chart.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card Y ∧
      (∀ {A : Type} [AddCommGroup A] (β' : killedBy N A ≃+ ZMod N × ZMod N),
        ∀ y ∉ chart, ∀ i, chosenGeneratorBase β' (((shift y).toAdd ∘ e.symm) ∘ collapseCol) i ≠ 0) ∧
      ∀ y ∉ chart, ∀ i, proj i (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) ≠ 0 := by
  filter_upwards [singleChartBudget e] with m del
  intro k hk nz N Y B K G C _ _ _ _ _ _ _ p _ _ hpN n R Q hQ basis β P inj D param size π ht small c f proj label
  obtain ⟨r,q,_,_,_,ht',hinj,_,horbit,rr,hrr⟩ :=
    rankStopTowerProj p hpN n R Q hQ basis β P inj D param size π ht small
  obtain ⟨shift,forward,back⟩ := axisSinglePerm e rr c f
  obtain ⟨chart,count,hhalf,good⟩ := del k hk β shift
  refine ⟨rr,shift,chart,forward,back,count,hhalf,good,?_⟩
  intro y hy i hz
  apply good β y hy (.inl i)
  let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
  let lab := rankArchTorusBasis U (show killedBy N G ≤ U from le_sup_right) basis
  let inc := QuotientAddGroup.mk' (D.comap P)
  have hrow : proj i (orbitMarkedPoint (n • Q) basis ((y.toAdd ∘ e.symm) ∘ collapseCol)) =
      inc (chosenGeneratorBase β (((shift y).toAdd ∘ e.symm) ∘ collapseCol) (.inl i)) := by
    rw [← horbit]
    let row := (proj i).comp U.subtype
    let t := (columnSplit I N ((y.toAdd ∘ e.symm) ∘ collapseCol)).1
    change row (t.1.val • q + (lab.symm t.2).val) =
      inc (β.symm ((columnSplit I N (((shift y).toAdd ∘ e.symm) ∘ collapseCol)).1.2.1 i)).val
    have hs := forward y
    dsimp only at hs
    rw [hs, map_add, map_nsmul]
    have hq : row q = inc (β.symm (rr i)).val := hrr i
    have ht₀ : row (lab.symm t.2).val = inc (β.symm (t.2.1 i)).val := ht' t.2 i
    rw [hq,ht₀]
    change t.1.val • inc (β.symm (rr i)).val + inc (β.symm (t.2.1 i)).val =
      inc (β.symm (t.2.1 i + t.1 • rr i)).val
    have heq : t.1 • rr i = t.1.val • rr i := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]
    rw [heq,map_add,map_nsmul,AddSubgroup.coe_add,AddSubgroup.coe_nsmul,map_add,map_nsmul,add_comm]
  let a := (columnSplit I N (((shift y).toAdd ∘ e.symm) ∘ collapseCol)).1.2.1 i
  have he : β.symm a = 0 := hinj (hrow.symm.trans (hz.trans (map_zero inc).symm))
  exact congrArg Subtype.val he

#print axioms rank83SingleExactReceiver
end Q484.HeightGrid
