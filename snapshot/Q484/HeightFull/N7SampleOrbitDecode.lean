import Q484.HeightFull.N7SampleOrbitBasis
import Q484.JointCrystal.CurveBoxChartDecode
import Q484.JointCrystal.ManyNodeFrameDoublePhysical

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.JointCrystal Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {I E B : Type} [LinearOrder I] [Fintype I] [AddCommGroup E] [AddCommGroup B]
    {N d : ℕ} [NeZero N] (e : Fin d ≃ SingleCol I (PairIndex I))
    (P Q : E) (hQ : N • Q = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (base : I → E →+ B)
    (proj : ∀ z : killedBy N E, ∀ i, base i z.val = (β.symm ((basis z).1 i)).val)

include proj in
theorem n7SampleOrbitDecode (w : Fin d → ZMod N) :
    let dec := curveModelDecode N P Q hQ basis β β (w ∘ e.symm ∘ collapseCol)
    (∀ i, base i (curveModelMarked N P dec.1) =
      (w (e.symm (.inl ()))).val • base i Q +
        (β.symm (-(rank61SingleSamplePair e (.inl i) w))).val) ∧
    (∀ j, dec.2.1 j = β.symm (rank61SingleSamplePair e (.inr j) w)) ∧
    (∀ j, dec.2.2 j = β.symm (rank61SingleSamplePair e (.inr j) w)) := by
  intro dec
  refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
  intro i
  let s := (columnSplit I N (w ∘ e.symm ∘ collapseCol)).1
  change base i (curveModelMarked N P ((markedCoordinates N P Q hQ).symm
    (s.1, basis.symm s.2))) = _
  rw [curveModelMarked_coordinates, map_add, map_nsmul, proj, basis.apply_symm_apply]
  rfl

include proj in
theorem n7SampleOrbitGood {K : I → Type} (mark : ∀ i, K i → B)
    (t : Fin (N^2) ↪ ZMod N × ZMod N) (x y : Fin d → ZMod N)
    (hy : y ∈ univ.map (rank61SingleSample e t)) :
    let dec := curveModelDecode N P Q hQ basis β β ((x+y) ∘ e.symm ∘ collapseCol)
    manyNodeDoubleGood (fun z i => base i z) mark (x (e.symm (.inl ())))
      (curveModelMarked N P dec.1) (fun j => (dec.2.1 j).val) (fun j => (dec.2.2 j).val) ↔
      MarkedProjection.Good (fun i => (x (e.symm (.inl ()))).val • base i Q +
        (β.symm (-(rank61SingleSamplePair e (.inl i) (x+y)))).val) mark ∧
      ∀ j, (β.symm (rank61SingleSamplePair e (.inr j) (x+y))).val ≠ 0 := by
  intro dec
  have scalar : (x+y) (e.symm (.inl ())) = x (e.symm (.inl ())) := by
    obtain ⟨a, _, rfl⟩ := mem_map.mp hy
    rw [Pi.add_apply, rank61SingleSample_scalar, add_zero]
  obtain ⟨hm, h₀, h₁⟩ := n7SampleOrbitDecode e P Q hQ basis β base proj (x+y)
  change (∀ i, base i (curveModelMarked N P dec.1) = _) at hm
  change (∀ j, dec.2.1 j = _) at h₀
  change (∀ j, dec.2.2 j = _) at h₁
  simp only [manyNodeDoubleGood, hm, scalar, h₀, h₁, and_self]

include proj in
theorem n7SampleOrbitDecodedBudget {K : I → Type} [∀ i, Fintype (K i)]
    {V : Type} {m c : ℕ} (mark : ∀ i, K i → B)
    (t : Fin (N^2) ↪ ZMod N × ZMod N) (S : Finset (Fin d → ZMod N))
    (sub : S ⊆ univ.map (rank61SingleSample e t)) (size : S.card = m^2)
    (bad : V → Finset (Fin d → ZMod N))
    (fees : ∀ v x, (S.filter fun y => x + y ∈ bad v).card ≤ c)
    (x : Fin d → ZMod N) (v : V) :
    let rows := S.filter fun y =>
      let dec := curveModelDecode N P Q hQ basis β β ((x+y) ∘ e.symm ∘ collapseCol)
      manyNodeDoubleGood (fun z i => base i z) mark (x (e.symm (.inl ())))
        (curveModelMarked N P dec.1) (fun j => (dec.2.1 j).val)
        (fun j => (dec.2.2 j).val) ∧ x+y ∉ bad v
    m^2 ≤ rows.card + (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i) + c) ∧
      (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i) + c < m^2 →
        0 < (rows.card : ℝ)) := by
  intro rows
  have eq : rows = S.filter (fun y =>
      (MarkedProjection.Good (fun i => (x (e.symm (.inl ()))).val • base i Q +
        (β.symm (-(rank61SingleSamplePair e (.inl i) (x+y)))).val) mark ∧
        ∀ j, (β.symm (rank61SingleSamplePair e (.inr j) (x+y))).val ≠ 0) ∧
      x+y ∉ bad v) := by
    apply Finset.filter_congr
    intro y hy
    exact and_congr (n7SampleOrbitGood e P Q hQ basis β base proj mark t x y (sub hy)) Iff.rfl
  rw [eq]
  exact n7SampleOrbitBasis e t S sub size β (fun i => base i Q) mark bad fees x v

#print axioms n7SampleOrbitDecodedBudget
#print axioms n7SampleOrbitDecode
#print axioms n7SampleOrbitGood
end Q484.HeightFull
