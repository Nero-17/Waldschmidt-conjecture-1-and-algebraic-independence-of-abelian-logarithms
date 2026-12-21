import JActualHeightFixedChart
namespace Q484.Crystal
open MvPolynomial IsLocalRing
variable {R L J K : Type*} [CommRing R] [IsLocalRing R] [Field L]

theorem actualSpecialDenominator (x : Bool → R) (U : J → Bool → MvPolynomial Bool R)
    (h : ∃ j, eval (residue R ∘ x) (MvPolynomial.map (residue R) (U j true)) ≠ 0) :
    Ideal.span (Set.range fun j => eval x (U j true)) = ⊤ := by
  have natural (P : MvPolynomial Bool R) :
      eval (residue R ∘ x) (MvPolynomial.map (residue R) P) = residue R (eval x P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hp hq => simp only [map_add, hp, hq]
    | mul_X P i hp => simp [hp, Function.comp_apply]
  obtain ⟨j,hj⟩ := h
  rw [natural] at hj
  have hu := (residue_ne_zero_iff_isUnit _).mp hj
  let D := Ideal.span (Set.range fun j => eval x (U j true))
  have mem : eval x (U j true) ∈ D := Ideal.subset_span (Set.mem_range_self j)
  have one : (1:R) ∈ D := by
    have hmul := Ideal.mul_mem_right (↑(hu.unit⁻¹) : R) D mem
    exact (show eval x (U j true) * ↑(hu.unit⁻¹) = (1:R) from hu.unit.val_inv) ▸ hmul
  apply top_unique
  intro y _
  simpa using D.mul_mem_left y one

theorem actualSpecialChartReduction (ι : R →+* L) (inj : Function.Injective ι)
    (I : Ideal R) (x : Bool → R)
    (U : J → Bool → MvPolynomial Bool R) (V : K → Bool → MvPolynomial Bool R)
    (hu : ∃ j, eval (residue R ∘ x) (MvPolynomial.map (residue R) (U j true)) ≠ 0)
    (hv : ∃ k, eval (residue R ∘ x) (MvPolynomial.map (residue R) (V k true)) ≠ 0)
    (cross : ∀ j k, ι (eval x (U j false)) * ι (eval x (V k true)) =
      ι (eval x (V k false)) * ι (eval x (U j true))) :
    ∃ j k, ∀ m : ℕ, let f := Ideal.Quotient.mk (I ^ m)
      ∃ (hb : IsUnit (f (eval x (U j true)))) (hd : IsUnit (f (eval x (V k true)))),
        f (eval x (U j false)) * ↑(hb.unit⁻¹) =
        f (eval x (V k false)) * ↑(hd.unit⁻¹) := by
  exact actualFixedChartReduction ι inj I x U V (actualSpecialDenominator x U hu)
    (actualSpecialDenominator x V hv) cross
end Q484.Crystal

