import Q484.Crystal.ExceptionLiftQuotient
import Q484.MixedSlots.ThreeShiftFixed

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height Q484.MixedSlots IsLocalRing

theorem deuring72_three_lift (k : Type) [Field k] {K : Type} [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B)))
    (φ : Fin 3 → AddMonoid.End D.toAffine.Point)
    (sur : ∀ i, Function.Surjective (φ i))
    (degree : ∀ i, Nat.card (φ i).ker = ((![1,5,14] : Fin 3 → ℕ) i)^2) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ F : IntermediateField k K, FiniteDimensional k F ∧
      ∃ L : Fin 3 → AddSubgroup E.toAffine.Point, ∀ i,
        Nat.card (L i) = ((![1,5,14] : Fin 3 → ℕ) i)^2 ∧
        (∀ x, x ∈ L i ↔ (4900 : ℕ) • x = 0 ∧ φ i (r x) = 0) ∧
        (∀ x : L i, ∀ b, affineCoords E.toAffine x.val b ∈ F) ∧
        ∃ red : E.toAffine.Point ⧸ L i →+ D.toAffine.Point,
          ∀ x, red (QuotientAddGroup.mk x) = φ i (r x) := by
  have unit : IsUnit ((4900 : ℕ) : B) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff (ResidueField B) 3 4900]
    decide
  obtain ⟨r,_,hr,e,her⟩ := jetLabelCount B W E D he hd (N := 4900) unit countE countD
  have card : Nat.card (killedBy 4900 E.toAffine.Point) = 4900^2 := by
    apply countE K E 4900 (by decide)
    exact mt (CharP.cast_eq_zero_iff K (ringChar K) 4900).mpr
      (by simpa only [map_natCast] using (unit.map B.toSubring.subtype).ne_zero)
  obtain ⟨F,hF,hc,_⟩ := exception_kernel_field k E _ card (by decide)
  have kill (i : Fin 3) (y : (φ i).ker) : (4900 : ℕ) • y.val = 0 := by
    have hdv : Nat.card (φ i).ker ∣ 4900 := by rw [degree]; fin_cases i <;> decide
    obtain ⟨n,hn⟩ := hdv
    have h := congrArg (φ i).ker.subtype (show Nat.card (φ i).ker • y = 0 from card_nsmul_eq_zero')
    rw [map_nsmul,map_zero] at h
    rw [hn,Nat.mul_comm,mul_smul,show Nat.card (φ i).ker • y.val = 0 from h,nsmul_zero]
  choose L hL using fun i => exception_etale_points r e her (φ i) (kill i)
  refine ⟨r,hr,F,hF,L,?_⟩
  intro i
  obtain ⟨f,hf⟩ := (hL i).2
  obtain ⟨_,q,t,_,_,comm⟩ := exception_reduce_quotient r (φ i) (sur i) (L i) f hf
  exact ⟨(Nat.card_congr f.toEquiv).trans (degree i), (hL i).1,
    fun x => hc ⟨x.val, ((hL i).1 x.val |>.mp x.property).1⟩,
    t.toAddMonoidHom.comp q,comm⟩

#print axioms deuring72_three_lift
end Q484.CrystalFull

