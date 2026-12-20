import Q484.HeightFull.ChosenGeneratorDeleteAll
import Q484.SignedFull.DirectPsiOrbitRecvFamily

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection
open Q484.Scales Q484.Signed.Direct Filter
open scoped Classical
set_option maxHeartbeats 1400000

theorem chosenTowerBad {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    (e : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {B : PsiAxis I → Type} [∀ i, AddCommGroup (B i)]
      (β : ∀ i, killedBy N (B i) ≃+ ZMod N × ZMod N)
      {G : Type} [AddCommGroup G] (Q : G)
      (basis : killedBy N G ≃+ TorsionCoords I N)
      {H : I → Type} [∀ i, AddCommGroup (H i)]
      (proj : ∀ i, G →+ H i) (ι : ∀ i : I, B (.inl i) →+ H i)
      (ht : ∀ (a : TorsionCoords I N) (i : I),
        proj i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)
      (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B (.inl i)) => ι i z.val))
      (rr : I → ZMod N × ZMod N)
      (hq : ∀ i, proj i Q = ι i ((β (.inl i)).symm (rr i)).val),
    ∃ chart : Finset (Multiplicative (Fin d → ZMod N)),
      chart.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
      ∀ y ∉ chart, ∀ i : I, proj i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) ≠ 0 := by
  filter_upwards [chosenGeneratorDeleteAll e] with m del
  intro k hk nz N B _ β G _ Q basis H _ proj ι ht hinj rr hq
  let π := rankArchShift e rr 0 (fun _ _ _ => 0)
  let b := β (.inr (.inl 0))
  obtain ⟨chart,_,hc,good⟩ := del k hk b π
  refine ⟨chart,hc,?_⟩
  intro y hy i h
  let a := (columnSplit I N ((π y).toAdd ∘ e.symm)).1.2.1 i
  have hx : ι i ((β (.inl i)).symm a).val = 0 :=
    (rankFamilyRow_shift e β basis proj ι ht Q rr hq 0 0 y i).symm.trans h
  have hz : (β (.inl i)).symm a = 0 := (hinj i) (hx.trans (map_zero (ι i)).symm)
  have ha : a = 0 := (β (.inl i)).symm.injective (hz.trans (map_zero _).symm)
  apply good y hy (.inl i)
  change (b.symm a).val = 0
  rw [ha,map_zero]
  rfl

#print axioms chosenTowerBad
end Q484.HeightGrid
