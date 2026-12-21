import Q484.Crystal.ExceptionEtale
import Q484.Crystal.ExceptionNeroFirstIsogeny

namespace Q484.Crystal
open Q484.CrystalFull Q484.Height IsLocalRing NeroFirstCopy

private theorem firstPeriodKillMultiple {G : Type} [AddCommGroup G]
    (x : G) {m n : ℕ} (dvd : m ∣ n) (h : m • x = 0) : n • x = 0 := by
  obtain ⟨k,rfl⟩ := dvd
  rw [mul_comm,mul_smul,h,smul_zero]

theorem firstPeriodKernelResidue {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B)))
    {T : Fin 4 → Type} [∀ j, AddCommGroup (T j)] (φ : ∀ j, D.toAffine.Point →+ T j)
    (degree : ∀ j, Nat.card (φ j).ker = firstDenominator j ^ 2) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ e : killedBy 4900 E.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
        (∀ P, (e P).val = r P.val) ∧
        ∀ j, ∃ L : AddSubgroup E.toAffine.Point, Nat.card L = firstDenominator j ^ 2 ∧
          (∀ x, x ∈ L ↔ 4900 • x = 0 ∧ φ j (r x) = 0) ∧
          ∃ f : L ≃+ (φ j).ker, ∀ x, (f x).val = r x.val := by
  have unit : IsUnit ((4900 : ℕ) : B) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff (ResidueField B) 3 4900]
    decide
  obtain ⟨r,_,hr,e,he'⟩ := jetLabelCount B W E D he hd unit countE countD
  refine ⟨r,hr,e,he',?_⟩
  intro j
  have dvd : Nat.card (φ j).ker ∣ 4900 := by
    rw [degree]
    fin_cases j <;> decide
  have kill (y : (φ j).ker) : 4900 • y.val = 0 := by
    have hy : Nat.card (φ j).ker • y = 0 := card_nsmul_eq_zero'
    exact firstPeriodKillMultiple y.val dvd (congrArg (fun z : (φ j).ker => z.val) hy)
  obtain ⟨L,hL,f,hf⟩ := exception_etale_points r e he' (φ j) kill
  exact ⟨L,(Nat.card_congr f.toEquiv).trans (degree j),hL,f,hf⟩

#print axioms firstPeriodKernelResidue
end Q484.Crystal
