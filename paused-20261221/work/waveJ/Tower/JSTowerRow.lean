import Q484.MixedFull.JetRowCosts
import JPTowerU
namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.Division NumberField IsDedekindDomain
open scoped NumberField Classical
theorem towerPaidRowGrid {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Nonempty I] {d J c : ℕ}
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (fw : complexBallApproximation F)
    {R Y : ℝ} (hr : 0 ≤ R) (a : S → I → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c
      (Y*R^70) (Y*R^70) (Y*R^70)) :
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (Multiplicative.toAdd : Multiplicative I ≃ I)
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      jointEnvelope (fun z => ∃ u i j, (productJet J (a u) * U) i j = z) (Y*R^70) ∧
      ((1 - U.submatrix e e).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × Multiplicative I) : ℝ) * (2*(c:ℝ)) ∧
      ∀ v z i j, ‖algebraMap F (receiveField F q place v)
        (((productJet J (a z)).submatrix e e * U.submatrix e e) i j)‖ ≤ (2:ℝ)^(Y*R^70) := by
  intro e
  obtain ⟨U,hu,henv,hrecv,_⟩ := physicalJetCosts q place fw hr a data
  exact ⟨U,henv,towerPhysicalGridTransport q place a U (Y*R^70) R c hu hrecv⟩
end Q484.Mixed
