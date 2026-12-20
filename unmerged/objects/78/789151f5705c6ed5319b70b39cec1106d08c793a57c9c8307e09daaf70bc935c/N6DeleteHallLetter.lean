import Q484.HeightFull.N6DeleteHallWindow
import Q484.HeightFull.Rank61SingleTowerRows
namespace Q484.Height
open Q484.Crystal Q484.HeightGrid Q484.Scales Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.Criterion Filter Finset
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d ≃ SingleCol I (PairIndex I))
    {K : I → Type} [∀ i, Fintype (K i)]
open Q484.HeightFull Q484.HeightGrid.Direct Q484.Signed Q484.Upper Q484.FourierCut
open Q484.Local Q484.Division Q484.AddChange Q484.Geometry Q484.Signed.Direct Q484.Mixed Q484.Readout Q484.CrystalFull Q484.Smooth Q484.Height.MarkedUnit Q484.Height.ComplexFactor
set_option maxHeartbeats 1400000
theorem n6DeleteHallLetter :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
    let N := m^k
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
      (P₀ Q : E) (hQ : N • Q = P₀)
      (basis : killedBy N E ≃+ TorsionCoords I N)
      (β : killedBy N B ≃+ ZMod N × ZMod N)
      (base : I → E →+ B) (mark : ∀ i, K i → B)
      (proj : ∀ z : killedBy N E, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val),
    let Y := Multiplicative (Fin d → ZMod N)
    ∀ {d₀ : ℕ} (idx : Fin d₀ ≃ Col I (PairIndex I)),
    let π := e.symm ∘ collapseCol ∘ idx
    let ok := manyNodeDoubleRows P₀ Q hQ basis β β idx (manyNodeDoubleGood (fun z i => base i z) mark)
    ∃ exc : Finset Y, let removed := univ.filter (fun y : Y => ¬ ok (y.toAdd ∘ π))

    (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y ∧
    exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
      ∀ (perm₀ : Equiv.Perm Y) (t : Y), perm₀ t ∉ exc →
        ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N) (r : ZMod N ≃+ ZMod N),
        let z := (perm₀ t).toAdd
        let w := (z ∘ e.symm) ∘ collapseCol
        let w' := chosenBasisChange β β' r w
        ∀ {F : Type} [Field F] [CharZero F] {L₀ : PsiAxis I → Type}
          [Fintype (Unit × P L₀)] (axis : Sigma L₀ ≃ PairIndex I)
          (raw : (Fin d₀ → ZMod N) → PsiGenerator I (PairIndex I) → F)
          (n₀ : ℕ) (g₂ : F) (tfield : I → F)
          (poly : MvPolynomial (Unit × P L₀) F) (a : Fin d → ℕ),
          let row := fun j : PairIndex I => j.val.1
          let col := fun j : PairIndex I => j.val.2
          let W := rank61SingleFields π (rawPsiField n₀ g₂ tfield row col idx)
          let pt := fun y : Fin d → ZMod N => if ok (y ∘ π) then raw (y ∘ π) else 0
          let jet := fun b : PsiGenerator I (PairIndex I) → F => letterCoeff poly
            (fun j => algebraicJet (fun i => hjetField W i) (MvPolynomial.eval b)
              ((psiChartVar axis j).elim 1 MvPolynomial.X)) a
          (if (∀ i, chosenGeneratorBase β' w' i ≠ 0) then
            (if ok (z ∘ π) then jet (pt z) else 0) else 0) = jet (raw (z ∘ π)) := by
  filter_upwards [n6DeleteHallWindow (K:=K) e] with m rows
  intro k hk nz N E B _ _ P₀ Q hQ basis β base mark proj Y d₀ idx π ok
  obtain ⟨exc,extra,total,valid⟩ := rows k hk P₀ Q hQ basis β base mark proj idx
  refine ⟨exc,extra,total,?_⟩
  intro perm₀ t ht β' r z w w' F _ _ L₀ _ axis raw n₀ g₂ tfield poly a row col W pt jet
  exact valid perm₀ t ht β' r raw jet
#print axioms n6DeleteHallLetter
end Q484.Height

