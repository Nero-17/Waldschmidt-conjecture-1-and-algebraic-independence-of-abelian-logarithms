import Q484.CrystalFull.LiftDeuring
import Q484.CrystalFull.LiftMarkingField

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

set_option maxHeartbeats 3000000 in
theorem simultaneous_nonscalar_lifts
    {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p]
    [Algebra (ZMod p) (ResidueField B)]
    (single : ∀ (k : IntermediateField (ZMod p) (ResidueField B)), Finite k →
      ∀ (V : WeierstrassCurve k), V.IsElliptic →
      ∀ (T : Bool × Bool → MvPolynomial Bool k)
        (Y : WeierstrassCurve (ResidueField B)) [h : Y.IsElliptic]
        (a : AddMonoid.End Y.toAffine.Point),
        V.map (algebraMap k (ResidueField B)) = Y → a ≠ 0 →
        represents Y (MvPolynomial.map (algebraMap k (ResidueField B)) ∘ T) a →
        AtSomePlace (K := K) p V T)
    {I : Type*} [Finite I]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧ ∀ i,
    ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
      (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
      (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
      (hE : E.IsElliptic) (hD : D.IsElliptic),
      letI := hE
      letI := hD
      ∃ (a : AddMonoid.End E.toAffine.Point)
        (r : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ (Y i).toAffine.Point),
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E ∧
        V.map ((residue B).comp j) = D ∧
        represents E (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a ∧
        (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
        TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
        linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧ ∀ x, f (r (a x)) = β i (f (r x)) := by
  have nz (i : I) : β i ≠ 0 := by
    obtain ⟨x,hx⟩ := nonscalar_pointwise _ (ns i) 0
    intro hz
    apply hx
    rw [hz]
    exact (show (0 : ℤ) • x = 0 from zero_smul ℤ x).symm
  obtain ⟨M,hM,hL,h⟩ := simultaneous_marked_lifts B p single L Y β rat nz
  obtain ⟨F,hF,inc,g⟩ := common_field_including_markings B M Y β h
  refine ⟨F,hF,hL.trans inc,fun i => ?_⟩
  obtain ⟨V,U,E,D,hE,hD,a,b,hV,he,hd,ha,hb,f,hf,hi,hf'⟩ := g i
  letI : E.IsElliptic := hE
  letI : D.IsElliptic := hD
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  letI : Infinite D.toAffine.Point := infinite_affine_points D.toAffine
  let j := (integralPart B.toSubring F).subtype
  have eg : E = (V.map j).map B.toSubring.subtype := by rw [WeierstrassCurve.map_map]; exact he.symm
  have ed : D = (V.map j).map (residue B) := by rw [WeierstrassCurve.map_map]; exact hd.symm
  obtain ⟨r,surj,hr⟩ := trace_valuation_reduction_of_model B (V.map j) E D eg ed
  have chart := affine_reduction_of_residue (R := ↥B) _ _ E D r hr
  have comm := reduction_from_graphs (R := ↥B) B.toSubring.subtype Subtype.val_injective
    (residue B) (fun _ => residue_ne_zero_iff_isUnit _ |>.mp) E D r surj chart a b
    (MvPolynomial.map j ∘ U)
    (by simpa only [Function.comp_def,MvPolynomial.map_map,j] using ha)
    (by simpa only [Function.comp_def,MvPolynomial.map_map,j] using hb)
  have nonscalar := nonscalar_of_reduction r surj a b comm
    (nonscalar_pointwise _ (nonscalar_through_marking f b (β i) hf' (ns i)))
  exact ⟨V,U,E,D,hE,hD,a,r,f,hV,he,hd,ha,nonscalar,surj,hr,hf,hi,
    fun x => (congrArg f (comm x)).trans (hf' _)⟩

end Q484.CrystalFull
