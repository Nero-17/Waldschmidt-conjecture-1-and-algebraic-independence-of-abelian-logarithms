import Q484.MixedFull.MarkGrid
import Q484.MixedFull.NodeRaw
import Q484.ChartPhysical.DivisionLeft
import Q484.ReceivingFull.Perm

namespace Q484.Mixed
open Q484.ChartPhysical Q484.ReceivingFull Q484.Smooth Q484.General Q484.Readout Q484.Main
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {place : Ideal (𝓞 K)} [place.IsMaximal] {n N : ℕ} [NeZero N]
    (b : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N)
    (l order : ℕ) (v : Ideal (𝓞 F))

def markGridPerm : Equiv.Perm (JetIndex l order ×
    Multiplicative (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ZMod N)) :=
  let e := Equiv.prodCongr (Equiv.refl (JetIndex l order)) (divisionGridEquiv n N)
  (e.trans (discJetPerm b l order v)).trans e.symm

theorem markGridPerm_eq :
    markGridPerm b l order v = nodePerm l order (divisionGridEquiv n N)
      (markGrid (if hv : v ∈ primesOverFinset place (𝓞 F) then b ⟨v,hv⟩ else 0)).toEquiv := by
  apply Equiv.ext
  rintro ⟨j,g⟩
  let e := Equiv.prodCongr (Equiv.refl (JetIndex l order)) (divisionGridEquiv n N)
  let a := if hv : v ∈ primesOverFinset place (𝓞 F) then b ⟨v,hv⟩ else 0
  change e.symm (discJetPerm b l order v (j, Multiplicative.ofAdd (divisionGridEquiv n N g))) =
    e.symm (j, markGrid a (divisionGridEquiv n N g))
  rw [discJetPerm_all]
  change e.symm (j, markAddEquiv a (divisionGridEquiv n N g)) = _
  rw [markAddEquiv_apply, markGrid_apply]

theorem markGridPerm_mem (hv : v ∈ primesOverFinset place (𝓞 F)) :
    markGridPerm b l order v = nodePerm l order (divisionGridEquiv n N)
      (markGrid (b ⟨v,hv⟩)).toEquiv := by
  rw [markGridPerm_eq, dif_pos hv]

end
end Q484.Mixed
