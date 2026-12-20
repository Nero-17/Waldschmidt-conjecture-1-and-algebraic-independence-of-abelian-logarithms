import Q484.CrystalFull.LiftBothMarkings
import Q484.CrystalFull.LiftDeuring

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

set_option maxHeartbeats 3000000 in
theorem common_field_including_markings {K I : Type*} [Field K] [CharZero K]
    [DecidableEq K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [Finite I]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (h : ∀ i, DefinedMarkedGraph B L (Y i) (β i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧ ∀ i,
    ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
      (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
      (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
      (hE : E.toAffine.IsElliptic) (hD : D.toAffine.IsElliptic),
      letI := hE
      letI := hD
      ∃ (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End D.toAffine.Point),
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E ∧
        V.map ((residue B).comp j) = D ∧
        represents E (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a ∧
        represents D (MvPolynomial.map ((residue B).comp j) ∘ U) b ∧
        ∃ f : D.toAffine.Point ≃+ (Y i).toAffine.Point,
          linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧
          ∀ x, f (b x) = β i (f x) := by
  haveI := trace_residue_closed B
  unfold DefinedMarkedGraph at h
  choose V U E D hE hD a b hV he hd ha hb f hf comm using h
  letI : ∀ i, (E i).toAffine.IsElliptic := hE
  letI : ∀ i, (D i).toAffine.IsElliptic := hD
  obtain ⟨F,hF,inc,coeff⟩ := descend_both_markings B L (fun i => (D i).toAffine)
    (fun i => (Y i).toAffine) f hf
  let j := restrictIntegralInclusion B.toSubring inc
  let s := (integralPart B.toSubring F).subtype
  let t := (integralPart B.toSubring L).subtype
  have eg : (B.toSubring.subtype.comp s).comp j = B.toSubring.subtype.comp t := rfl
  have ed : ((residue B).comp s).comp j = (residue B).comp t := rfl
  refine ⟨F,hF,inc,fun i => ⟨(V i).map j,MvPolynomial.map j ∘ U i,E i,D i,
    hE i,hD i,a i,b i,?_,?_,?_,?_,?_,f i,(coeff i).1,(coeff i).2,comm i⟩⟩
  · letI := hV i
    exact ⟨by rw [WeierstrassCurve.map_Δ]; exact (V i).isUnit_Δ.map j⟩
  · rw [WeierstrassCurve.map_map]
    exact he i
  · rw [WeierstrassCurve.map_map]
    exact hd i
  · simp only [Function.comp_def,MvPolynomial.map_map]
    exact ha i
  · simp only [Function.comp_def,MvPolynomial.map_map]
    exact hb i

end Q484.CrystalFull
