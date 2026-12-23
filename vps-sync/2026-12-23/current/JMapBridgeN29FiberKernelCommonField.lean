import Q484.Crystal.ExceptionCommonFiber
import Q484.Crystal.ExceptionLiftQuotient

namespace Q484.Crystal
open Q484.CrystalFull Q484.Height IsLocalRing

/- N29fiber, 7.8 lines 3327–3336. At the lift of the separable kernels,
   supply W,E,D,he,hd from the good models, ss from supersingularity,
   countE/countD from the torsion counts, and φ,sur,degree and finite kernels
   from the untwisted isogenies to T. The scheme quotients, base change,
   nonisogeny and period-field comparison remain in N29fiber. -/
theorem n29FiberKernelCommonField (k : Type) [Field k] {K : Type} [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    {I : Type} [Finite I] (W : I → WeierstrassCurve B)
    (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i)
    (hd : ∀ i, (W i).map (residue B) = D i)
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField B) p]
    (ss : ∀ i, ∀ x : (D i).toAffine.Point, p • x = 0 → x = 0)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B)))
    {T : Type} [AddCommGroup T] (φ : ∀ i, (D i).toAffine.Point →+ T)
    [∀ i, Finite (φ i).ker] (sur : ∀ i, Function.Surjective (φ i))
    (N : I → ℕ) (degree : ∀ i, N i = Nat.card (φ i).ker) :
    ∃ (r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point)
      (L : ∀ i, AddSubgroup (E i).toAffine.Point) (F : IntermediateField k K),
      FiniteDimensional k F ∧
      (∀ i, ∀ x : L i, ∀ b, affineCoords (E i).toAffine x.val b ∈ F) ∧
      (∀ G : IntermediateField k K,
        (∀ i, ∀ x : L i, ∀ b, affineCoords (E i).toAffine x.val b ∈ G) → F ≤ G) ∧
      ∀ i, Nat.Coprime p (N i) ∧
        TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i) ∧
        Nat.card (L i) = N i ∧
        (∀ x, x ∈ L i ↔ N i • x = 0 ∧ φ i (r i x) = 0) ∧
        (L i).map (r i) = (φ i).ker ∧
        ∃ q : (E i).toAffine.Point ⧸ L i →+ (D i).toAffine.Point ⧸ (φ i).ker,
          ∃ e : (D i).toAffine.Point ⧸ (φ i).ker ≃+ T,
            ∀ x : (E i).toAffine.Point, e (q (QuotientAddGroup.mk x)) = φ i (r i x) := by
  classical
  choose r hr using fun i => exceptionLiftQuotient k B (W i) (E i) (D i)
    (he i) (hd i) (p := p) (ss i) countE countD (φ i) (sur i) (degree i)
  choose L hL using fun i => (hr i).2
  letI : ∀ i, Finite (L i) := fun i => Nat.finite_of_card_ne_zero (by
    rw [(hL i).1, degree i]
    exact Nat.card_pos.ne')
  let coord : (Σ i, (L i) × Bool) → K :=
    fun z => affineCoords (E z.1).toAffine z.2.1.val z.2.2
  letI := Fintype.ofFinite (Σ i, (L i) × Bool)
  let S : Finset K := Finset.univ.image coord
  refine ⟨r,L,IntermediateField.adjoin k (S : Set K),?_,?_,?_,?_⟩
  · exact IntermediateField.finiteDimensional_adjoin
      fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  · intro i x b
    apply IntermediateField.subset_adjoin k (S : Set K)
    change affineCoords (E i).toAffine x.val b ∈ S
    exact Finset.mem_image.mpr ⟨⟨i,x,b⟩, Finset.mem_univ _, rfl⟩
  · intro G hG
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    exact hG z.1 z.2.1 z.2.2
  · intro i
    obtain ⟨card,mem,image,_,comm⟩ := hL i
    exact ⟨exception_separable_degree p (φ i) (ss i) (N i) (degree i),
      (hr i).1,card,mem,image,comm⟩

#print axioms n29FiberKernelCommonField
end Q484.Crystal
