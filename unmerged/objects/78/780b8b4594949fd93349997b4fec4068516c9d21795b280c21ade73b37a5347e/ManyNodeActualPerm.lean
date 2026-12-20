import Q484.JointCrystal.ManyNodeStation
import Q484.JointCrystal.CurveBoxChartDecode
import Q484.JointCrystal.CurveBoxTransport
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Readout Q484.Upper Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {I Γ : Type} [Group Γ] [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {N d : ℕ} [NeZero N]
  {Y A D : Type} [AddCommGroup Y] [AddCommGroup A] [AddCommGroup D]
  [DistribMulAction Γ Y] [DistribMulAction Γ A] [DistribMulAction Γ D]
  (h : Fin d ≃ Col I (PairIndex I))
  (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
  (π : I → Y →+ A)
  (proj : ∀ (z : killedBy N Y) (i : I), π i z.val = (β.symm ((b z).1 i)).val)
  (equiv : ∀ i (g : Γ) y, π i (g • y) = g • π i y)

include hQ fixed in
theorem manyNodePointFixed (i : I) (g : Γ) (he : ∀ y, π i (g • y) = g • π i y) :
    g • (N • π i Q) = N • π i Q := by
  rw [← map_nsmul,hQ,← he,fixed]

include proj equiv in
theorem manyNodeActualPerm
    (label : (Fin 2 → ZMod N) →+ A) (hl : ∀ v, label v = curveBoxTorsion β v)
    (hi : Function.Injective label) (ho : ∀ t : A, N • t = 0 → ∃ v, label v = t)
    (i : I) (g : Γ) (x : Fin d → ZMod N) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    fullGridPerm label hi ho (π i Q)
      (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g (curveMarkedSource h i x) =
      curveMarkedSource h i (curveBoxTransport M.val M.isUnit x) := by
  intro ρ M
  let y := curveBoxTransport M.val M.isUnit x
  have hy : y ∘ h.symm = ρ g (x ∘ h.symm) := by
    have hh := curveBoxTransport_col h ρ g (x ∘ h.symm)
    rw [show (x ∘ h.symm) ∘ h = x from funext fun j => congrArg x (h.symm_apply_apply j)] at hh
    funext j
    exact (congrFun hh (h.symm j)).trans (congrArg (ρ g (x ∘ h.symm)) (h.apply_symm_apply j))
  have hs : y (h.symm .scalar) = x (h.symm .scalar) :=
    congrArg (fun z => z.1.1) (curveBoxTransport_parts h P Q hQ fixed b β₀ β g x)
  let decode := curveModelDecode N P Q hQ b β₀ β
  have hd : decode (y ∘ h.symm) = curveModelTranslate N P fixed g (decode (x ∘ h.symm)) := by
    rw [hy]
    exact curveModelDecode_act N P Q hQ fixed b β₀ β g _
  apply manyNodePerm
  · exact hs
  · apply hi
    rw [map_sub,label_torsionAction,map_nsmul,label_shiftLabel,hl,hl]
    have hm := congrArg (fun z => π i (curveModelMarked N P z.1)) hd
    change π i (curveModelMarked N P (decode (y ∘ h.symm)).1) =
      π i (curveModelMarked N P (markedTranslate N P fixed g (decode (x ∘ h.symm)).1)) at hm
    rw [← curveModelMarked_act,equiv] at hm
    unfold decode at hm
    rw [curveBoxDecode_marked P Q hQ h b β₀ β π proj,
      curveBoxDecode_marked P Q hQ h b β₀ β π proj,hs] at hm
    have neg (v : Fin 2 → ZMod N) : curveBoxTorsion β (-v) = -curveBoxTorsion β v := by
      rw [← hl,← hl,map_neg]
    simp only [curveBoxMarkedPoint,neg,smul_add,smul_neg,smul_comm g (x (h.symm .scalar)).val] at hm
    change curveBoxTorsion β (curveBoxPair h (.inl i) y) = _
    rw [smul_sub]
    calc
      _ = (x (h.symm .scalar)).val • π i Q - ((x (h.symm .scalar)).val • π i Q + -curveBoxTorsion β (curveBoxPair h (.inl i) y)) := by abel
      _ = _ := by rw [hm]; abel
  · intro j
    apply hi
    rw [label_torsionAction,hl,hl]
    exact congrArg (fun z => (z.2.2 j).val) hd

#print axioms manyNodeActualPerm
end
end Q484.JointCrystal

