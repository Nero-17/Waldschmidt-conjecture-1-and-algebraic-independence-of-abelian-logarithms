import Q484.Division.EtaleIndex
import Q484.Division.Ramification
import Q484.Mixed.Etale
namespace Q484.Mixed
open NumberField Q484.Division Polynomial

theorem u11_etale_bound (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsScalarTower ℚ K F] [IsGalois K F]
    (S B : Finset ℕ) (N d : ℕ) (hN : 0 < N)
    (hs : ∀ q ∈ S, Nat.Prime q) (hb : ∀ q ∈ B, Nat.Prime q)
    (hd : Module.finrank K F ≤ N ^ d)
    (model : ∀ q : ℕ, q.Prime → q ∉ S → q ∉ B → ¬ q ∣ N →
      ∀ v : Ideal (𝓞 K), ∀ [v.IsMaximal], v.LiesOver (Ideal.span {(q : ℤ)}) →
      ∀ w : Ideal (𝓞 F), ∀ [w.IsMaximal] [w.LiesOver v],
        let := Localization.AtPrime.algebraOfLiesOver v w
        Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w))
    (fw : fwDifferentBound K F ((S ∪ B) ∪ N.primeFactors)) :
    unramifiedOutside K F ((S ∪ B) ∪ N.primeFactors) ∧
    (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤
      divisionBoundConstant K (S ∪ B) * (N : ℝ) ^ (d + 1) := by
  have hu : unramifiedOutside K F ((S ∪ B) ∪ N.primeFactors) := by
    intro q hq hbad v hv hvq w hw hwv
    simp only [Finset.mem_union,not_or] at hbad
    have hnq : ¬ q ∣ N := fun h => hbad.2 (Nat.mem_primeFactors.mpr ⟨hq,h,hN.ne'⟩)
    exact ramificationIdx_one_of_formallyEtale v w (model q hq hbad.1.1 hbad.1.2 hnq v hvq w)
  exact ⟨hu,division_bound_of_unramified K F (S ∪ B) N d hN hd inferInstance
    (fun q hq => (Finset.mem_union.mp hq).elim (hs q) (hb q)) hu fw⟩

theorem u11_good_radicals {R T : Type*} [CommRing R] (N : ℕ) (hN : 0 < N)
    (hu : IsUnit (N : R)) (a x : T → R) (ha : ∀ i, IsUnit (a i))
    (hx : ∀ i, x i ^ N = a i) :
    ∀ i, IsUnit ((derivative (X ^ N - C (a i))).eval (x i)) :=
  fun i => nthRoot_derivative_unit hN hu (ha i) (hx i)
end Q484.Mixed
