import Q484.CrystalFull.LiftFinal
import Q484.Crystal.RealVeluModelGood23
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 4200000
theorem firstDeuringRealVeluLiftInput23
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
    (ss : ∀ i (P : (Y i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0) :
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
      ∀ x, f (r (a x)) = β i (f (r x)) := by
  classical
  obtain ⟨F,dim,inc,h⟩ := simultaneous_nonscalar_lifts B p single L Y β rat ns
  choose V hv using h
  have hV (i : I) : (V i).IsElliptic := by
    obtain ⟨_,_,_,_,_,_,_,_,good,_⟩ := hv i
    exact good
  letI := hV
  let j := (integralPart B.toSubring F).subtype
  let W := fun i => (V i).map j
  let spec := fun i => (W i).map (residue B)
  refine ⟨F,dim,inc,V,hV,?_⟩
  suffices aux : ∀ i, ∃ f : (spec i).toAffine.Point ≃+ (Y i).toAffine.Point,
      linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧
      ∃ (a : AddMonoid.End ((W i).map B.toSubring.subtype).toAffine.Point)
        (r : ((W i).map B.toSubring.subtype).toAffine.Point →+ (spec i).toAffine.Point),
      (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B)
        ((W i).map B.toSubring.subtype) (spec i) r ∧
      ∀ x, f (r (a x)) = β i (f (r x)) by
    refine ⟨?_,aux⟩
    intro i P hp
    obtain ⟨f,_⟩ := aux i
    apply f.injective
    rw [map_zero]
    exact ss i (f P) (by rw [← map_nsmul,hp,map_zero])
  intro i
  obtain ⟨U,E,D,hE,hD,a,r,f,_,he,hd,_,hn,sur,hr,hf,hi,act⟩ := hv i
  have eg : (W i).map B.toSubring.subtype = E := by
    unfold W
    rw [WeierstrassCurve.map_map]
    exact he
  have ed : spec i = D := by
    unfold spec W
    rw [WeierstrassCurve.map_map]
    exact hd
  clear he hd
  subst E
  subst D
  exact ⟨f,hf,hi,a,r,hn,sur,hr,act⟩
#print axioms firstDeuringRealVeluLiftInput23
end Q484.Crystal.NeroFirstCopy