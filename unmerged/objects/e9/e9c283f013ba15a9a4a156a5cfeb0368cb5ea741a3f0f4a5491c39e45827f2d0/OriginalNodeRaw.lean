import Q484.MixedFull.MarkedNodePlaces
import Q484.ChartPhysical.DiscWord
namespace Q484.Mixed
open Q484.ChartPhysical Q484.CompareFull Q484.Readout Q484.Arch Q484.Smooth
open Q484.PositiveSection Q484.Criterion Q484.ReceivingFull
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def nodeDigit {R : Type} {d m : ℕ} (w : R × BoundedFrequency d m) :
    BoundedAlphabet R d m :=
  (w.1, ⟨.inl w.2.val,w.2.property⟩)

theorem originalNodeRaw {F A B : Type} [Field F] {n d N m J : ℕ} [NeZero N]
    (a : BoundedAlphabet (A × B) d m → FullGrid (Fin n) N → (Fin d → ℕ) →
      MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F)
    (w : (A × B) × BoundedFrequency d m) :
    let Gr := FullGrid (Fin n) N
    let idx := globalJetOrder Gr d J
    let ord := fun x : JetIndex d J × Multiplicative Gr => (x.2.toAdd, (globalJetOrder (Multiplicative Gr) d J x).2)
    let raw := boundedExtension m (fun _ : Unit => fun u =>
      shiftedJet (jetIndices d J) idx 1 (fun x j => zeroSpecialize (a u x j))) ()
    raw (trueIndex (nodeDigit w)) =
      ((polyGridJet (jetIndices d J) (a (nodeDigit w))).map zeroSpecialize).submatrix ord ord := by
  intro Gr idx ord raw
  refine (discWordTrue m (fun u => shiftedJet (jetIndices d J) idx 1
    (fun x j => zeroSpecialize (a u x j))) (nodeDigit w)).trans ?_
  apply Matrix.ext
  intro y x
  simp only [Matrix.submatrix_apply, Matrix.map_apply, shiftedJet, polyGridJet,
    Matrix.of_apply, Equiv.Perm.one_apply, idx, ord, globalJetOrder, Equiv.coe_fn_mk]
  have hid (x : Gr) : (Multiplicative.toAdd (show Multiplicative Gr from x)) = x := rfl
  simp only [hid]
  split_ifs <;> first | rfl | exact (map_zero _).symm | tauto

#print axioms originalNodeRaw
end Q484.Mixed

