import Q484.Crystal.ExceptionSupersingularLift
import Q484.Crystal.ExceptionKernelField
import Q484.Crystal.ExceptionReduceQuotient
namespace Q484.Crystal
open Q484.CrystalFull Q484.Height IsLocalRing
theorem exceptionLiftQuotient (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    {N p : ℕ} [Fact p.Prime] [CharP (ResidueField B) p]
    (ss : ∀ x : D.toAffine.Point, p • x = 0 → x = 0)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B)))
    {T : Type} [AddCommGroup T] (φ : D.toAffine.Point →+ T)
    [Finite φ.ker] (sur : Function.Surjective φ) (degree : N = Nat.card φ.ker) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ L : AddSubgroup E.toAffine.Point, Nat.card L = N ∧
        (∀ x, x ∈ L ↔ N • x = 0 ∧ φ (r x) = 0) ∧
        L.map r = φ.ker ∧
        (∃ F : IntermediateField k K, FiniteDimensional k F ∧
          ∀ x : L, ∀ b, affineCoords E.toAffine x.val b ∈ F) ∧
        ∃ q : E.toAffine.Point ⧸ L →+ D.toAffine.Point ⧸ φ.ker,
          ∃ e : D.toAffine.Point ⧸ φ.ker ≃+ T,
            ∀ x : E.toAffine.Point, e (q (QuotientAddGroup.mk x)) = φ (r x) := by
  obtain ⟨r,hr,L,card,hL,f,hf⟩ :=
    exceptionSupersingularLift B W E D he hd (p := p) ss countE countD φ degree
  obtain ⟨hmap,q,e,_,_,comm⟩ := exception_reduce_quotient r φ sur L f hf
  obtain ⟨F,hF,hc,_⟩ := exception_kernel_field k E L card (by rw [degree]; exact Nat.card_pos.ne')
  exact ⟨r,hr,L,card,hL,hmap,⟨F,hF,hc⟩,q,e,comm⟩

#print axioms exceptionLiftQuotient
end Q484.Crystal
