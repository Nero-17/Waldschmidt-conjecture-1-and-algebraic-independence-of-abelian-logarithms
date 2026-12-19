import Q484.CrystalFull.JetLabelValuation
import Q484.CrystalFull.JetLabelAux
import Q484.Crystal.TraceResidueMap

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing

theorem jetLabelAuxValuation {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r) :
    JetLabelAux E D r := by
  let : IsAlgClosed (ResidueField B) := trace_residue_closed B
  obtain ⟨q,hq,hs⟩ := trace_valuation_reduction_of_model B W E D he.symm hd.symm
  have eq := TracePointResidue.unique (B := ↥B) B.toSubring.subtype (residue B) hr hs
  apply jetLabelAuxOfSurj E D r
  exact eq.symm ▸ hq

set_option maxHeartbeats 2000000 in
theorem jetLabelPair {F K I : Type} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    [IsAlgClosed F] [IsAlgClosed K]
    (A : ValuationSubring F) (B : ValuationSubring K)
    [DecidableEq (ResidueField A)] [DecidableEq (ResidueField B)]
    (W₀ : WeierstrassCurve A) (W : WeierstrassCurve B)
    (E₀ : WeierstrassCurve F) [E₀.IsElliptic] (E : WeierstrassCurve K) [E.IsElliptic]
    (D₀ : WeierstrassCurve (ResidueField A)) [D₀.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he₀ : W₀.map A.toSubring.subtype = E₀) (hd₀ : W₀.map (residue A) = D₀)
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    (f : D₀.toAffine.Point ≃+ D.toAffine.Point)
    {N : ℕ} (unit₀ : IsUnit (N : A)) (unit : IsUnit (N : B))
    (card₀ : Nat.card (killedBy N E₀.toAffine.Point) = N^2)
    (card : Nat.card (killedBy N E.toAffine.Point) = N^2)
    (cardD : Nat.card (killedBy N D.toAffine.Point) = N^2)
    (offZero : Set I) :
    ∃ (r₀ : E₀.toAffine.Point →+ D₀.toAffine.Point) (r : E.toAffine.Point →+ D.toAffine.Point)
      (l : killedBy N E.toAffine.Point ≃+ killedBy N E₀.toAffine.Point)
      (grid : JetGrid N E.toAffine.Point offZero ≃ JetGrid N E₀.toAffine.Point offZero),
      TracePointResidue (B := ↥A) A.toSubring.subtype (residue A) E₀ D₀ r₀ ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      (∀ x, f (r₀ (l x).val) = r x.val) ∧ (∀ x j, (grid x).val j = l (x.val j)) ∧
      (∀ x, l x = 0 ↔ x = 0) ∧ (∀ x y (n : ℤ), l (x - n • y) = l x - n • l y) := by
  have cardD₀ := (Nat.card_congr (jetMarkEquiv N f).toEquiv).trans cardD
  obtain ⟨r₀,_,hr₀,e₀,h₀⟩ := jetLabelValuation A W₀ E₀ D₀ he₀ hd₀ unit₀ card₀ cardD₀
  obtain ⟨r,_,hr,e,h⟩ := jetLabelValuation B W E D he hd unit card cardD
  let a := e₀.trans (jetMarkEquiv N f)
  refine ⟨r₀,r,jetLabel a e,jetLabelGrid a e offZero,hr₀,hr,?_,fun _ _ => rfl,
    jetLabel_zero a e,jetLabel_shift a e⟩
  intro x
  rw [← h₀,← h]
  exact congrArg Subtype.val (jetLabel_spec a e x)

end Q484.CrystalFull
