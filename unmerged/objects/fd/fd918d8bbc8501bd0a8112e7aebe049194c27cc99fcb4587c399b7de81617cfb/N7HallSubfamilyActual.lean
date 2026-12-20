import Q484.HeightFull.N7SubfamilyLoss
namespace Q484.Height
open Q484.Crystal Q484.HeightGrid Q484.Scales Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.Criterion Filter Finset
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ SingleCol I (PairIndex I))
    {K : I → Type} [∀ i, Fintype (K i)]
open Q484.HeightFull Q484.HeightGrid.Direct Q484.Signed Q484.Upper Q484.FourierCut
theorem n7HallSubfamilyActual :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P Q : E) (hQ : N • Q = P)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (base : I → E →+ B) (mark : ∀ i, K i → B)
      (proj : ∀ z : killedBy N E, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val),
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I)),
    let keep := fun z : Multiplicative (Fin d₀ → ZMod N) =>
      ∀ i, chosenGeneratorBase β (z.toAdd ∘ idx.symm) i ≠ 0
    let π := e.symm ∘ collapseCol ∘ idx
    let ok := manyNodeDoubleRows P Q hQ basis β β idx (manyNodeDoubleGood (fun z i => base i z) mark)
    ∃ exc : Finset Y, let removed := univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ π))

    (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
    exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
    (∀ family : Finset Y,
    ((family ∩ exc) \ (family ∩ removed)).card * N^2 ≤
        (Fintype.card I + 2) * Fintype.card Y ∧
    (family ∩ exc).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
    (Fintype.card Y < family.card * ⌊smoothR m⌋₊^40 →
      0 < ((family \ exc).card : ℝ)) ∧
    ((Fintype.card I + 2) * Fintype.card Y <
        (family \ removed).card * N^2 →
      0 < (((family \ removed) \ exc).card : ℝ))) ∧
      ∀ y ∉ exc, keep (Multiplicative.ofAdd (y.toAdd ∘ π)) ∧ ok (y.toAdd ∘ π) ∧
        ∀ (perm₀ : Equiv.Perm Y) (t : Y), perm₀ t = y →
          ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (r : ZMod N ≃+ ZMod N),
          let w := ((perm₀ t).toAdd ∘ e.symm) ∘ collapseCol
          let w' := chosenBasisChange β β' r w
          ∀ i, chosenGeneratorBase β' w' i ≠ 0 := by
  filter_upwards [n6DeleteHallRows (K:=K) e] with m rows
  intro k hk nz N E B _ _ P Q hQ basis β base mark proj Y d₀ idx keep π ok
  obtain ⟨exc,extra,total,valid⟩ := rows k hk P Q hQ basis β base mark proj idx
  exact ⟨exc,extra,total,fun family => n7SubfamilyLoss (I:=I) m N exc
    (univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ π))) family extra total,valid⟩
#print axioms n7HallSubfamilyActual
end Q484.Height
