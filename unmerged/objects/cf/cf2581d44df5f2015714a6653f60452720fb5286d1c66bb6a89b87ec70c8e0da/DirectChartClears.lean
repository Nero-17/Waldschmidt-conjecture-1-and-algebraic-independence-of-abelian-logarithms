import Q484.SignedFull.MarkedFamilyShift
namespace Q484.HeightGrid.Direct
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix NumberField Q484.Tensor

theorem chartSubstitution_clearsGrid {I J F V : Type} [Field F] [NumberField F]
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    {D : MvPolynomial V F} {d : ℕ} (hd : clearsGrid d D) :
    clearsGrid d (chartSubstitution row col scale idx D) := by
  simpa only [rename_id, AlgHom.id_apply] using cm_chart_clear_substitution row col scale idx D hd

#print axioms chartSubstitution_clearsGrid
end Q484.HeightGrid.Direct
