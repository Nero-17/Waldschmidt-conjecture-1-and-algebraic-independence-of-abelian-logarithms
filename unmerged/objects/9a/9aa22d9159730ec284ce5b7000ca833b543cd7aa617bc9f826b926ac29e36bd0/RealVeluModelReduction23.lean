import Q484.Crystal.RealVeluLiftInput23
import Q484.Crystal.RealVeluSameReduction23
import Q484.CrystalFull.JetLabelCount
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.Height IsLocalRing
set_option maxHeartbeats 4200000
theorem firstDeuringRealVeluModelReduction23
    {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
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
    {I : Type} [Finite I]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point))
    (ss : ∀ i (P : (Y i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    {N : ℕ} (unit : IsUnit (N : B))
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B))) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
    ∃ (V : I → WeierstrassCurve (integralPart B.toSubring F)) (hV : ∀ i, (V i).IsElliptic),
    letI := hV
    let W := fun i => (V i).map (integralPart B.toSubring F).subtype
    let spec := fun i => (W i).map (residue B)
    (∀ i (P : (spec i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0) ∧
    ∀ i, ∃ f : (spec i).toAffine.Point ≃+ (Y i).toAffine.Point,
      linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧
      ∃ (a : AddMonoid.End ((W i).map B.toSubring.subtype).toAffine.Point)
        (r : ((W i).map B.toSubring.subtype).toAffine.Point →+ (spec i).toAffine.Point),
      (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B)
        ((W i).map B.toSubring.subtype) (spec i) r ∧
      (∀ x, f (r (a x)) = β i (f (r x))) ∧
      ∃ e : killedBy N ((W i).map B.toSubring.subtype).toAffine.Point ≃+
        killedBy N (spec i).toAffine.Point, ∀ x, (e x).val = r x.val := by
  obtain ⟨F,dim,inc,V,hV,hs,h⟩ :=
    firstDeuringRealVeluLiftInput23 B p single L Y β rat ns ss
  letI := hV
  let W := fun i => (V i).map (integralPart B.toSubring F).subtype
  refine ⟨F,dim,inc,V,hV,hs,fun i => ?_⟩
  obtain ⟨f,hf,hg,a,r,na,sur,hr,act⟩ := h i
  refine ⟨f,hf,hg,a,r,na,sur,hr,act,?_⟩
  obtain ⟨r',_,hr',e,he⟩ := jetLabelCount B (W i) ((W i).map B.toSubring.subtype)
    ((W i).map (residue B)) rfl rfl unit countE countD
  refine ⟨e,fun x => (he x).trans ?_⟩
  exact (realVeluSameReduction23 B (W i) rfl rfl rfl rfl r r' hr hr' x.val).symm

#print axioms firstDeuringRealVeluModelReduction23
end Q484.Crystal.NeroFirstCopy
