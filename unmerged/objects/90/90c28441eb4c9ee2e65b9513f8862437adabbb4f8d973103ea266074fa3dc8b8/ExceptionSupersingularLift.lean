import Q484.Crystal.ExceptionCommonFiber
import Q484.Crystal.ExceptionEtale
namespace Q484.Crystal
open Q484.CrystalFull Q484.Height IsLocalRing
theorem exceptionSupersingularLift {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    {N p : ℕ} [Fact p.Prime] [CharP (ResidueField B) p]
    (ss : ∀ x : D.toAffine.Point, p • x = 0 → x = 0)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B)))
    {T : Type} [AddCommGroup T] (φ : D.toAffine.Point →+ T)
    [Finite φ.ker] (degree : N = Nat.card φ.ker) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ L : AddSubgroup E.toAffine.Point, Nat.card L = N ∧
        (∀ x, x ∈ L ↔ N • x = 0 ∧ φ (r x) = 0) ∧
        ∃ f : L ≃+ φ.ker, ∀ x, (f x).val = r x.val := by
  have h := exception_separable_degree p φ ss N degree
  have unit : IsUnit (N : B) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff (ResidueField B) p N]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp h
  exact exception_etale_kernel B W E D he hd unit countE countD φ degree

#print axioms exceptionSupersingularLift
end Q484.Crystal
