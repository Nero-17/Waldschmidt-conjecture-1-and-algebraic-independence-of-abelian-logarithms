import Q484.Mixed.PrimeSupport
import Q484.Division.Normalization
import U11RadClosureEtale
import U11RadLocalCompare

namespace Q484.Mixed
open NumberField

private theorem u11PlaceQuotient {R D : Type} [CommRing R] [Field D] [Algebra R D]
    {x z : R} (hx : IsUnit x) (hz : IsUnit z) :
    ∃ a : Rˣ, algebraMap R D (a : R) = algebraMap R D x / algebraMap R D z := by
  refine ⟨hx.unit * hz.unit⁻¹, ?_⟩
  apply (eq_div_iff (hz.map (algebraMap R D)).ne_zero).mpr
  rw [← map_mul]
  apply congrArg (algebraMap R D)
  change (x * (↑hz.unit⁻¹ : R)) * z = x
  rw [mul_assoc, hz.val_inv_mul, mul_one]

set_option maxHeartbeats 2400000 in
theorem u11RadPlaceUnits {K D F : Type} [Field K] [Field D] [Field F]
    [NumberField K] [NumberField D] [NumberField F] [Algebra K D] [Algebra D F]
    {t : ℕ} (b c : Fin t → 𝓞 K) (B : Finset ℕ)
    (hB : ∀ q : ℕ, q.Prime → q ∉ B → ∀ v : Ideal (𝓞 K), v.IsMaximal →
      v.LiesOver (Ideal.span {(q : ℤ)}) → ∀ i, b i ∉ v ∧ c i ∉ v)
    (q : ℕ) (hq : q.Prime) (hout : q ∉ B)
    (N : ℕ) (hN : 0 < N) (hn : q ∉ N.primeFactors)
    (v : Ideal (𝓞 K)) [hv : v.IsMaximal] (hvq : v.LiesOver (Ideal.span {(q : ℤ)}))
    (u : Ideal (𝓞 D)) [u.IsMaximal] [hu : u.LiesOver v]
    [Algebra (Localization.AtPrime u) D] [IsFractionRing (Localization.AtPrime u) D]
    [IsScalarTower (𝓞 D) (Localization.AtPrime u) D]
    [Algebra (Localization.AtPrime u) F] [IsScalarTower (Localization.AtPrime u) D F]
    [IsScalarTower (𝓞 D) (Localization.AtPrime u) F]
    (y : Fin t → F)
    (hy : ∀ i, y i ^ N = algebraMap D F (algebraMap K D ((b i : K) / (c i : K))))
    (gen : IntermediateField.adjoin D (Set.range y) = ⊤) :
    let R := Localization.AtPrime u
    IsUnit (N : R) ∧ ∃ a : Fin t → Rˣ,
      (∀ i, algebraMap R D (a i : R) = algebraMap K D ((b i : K) / (c i : K))) ∧
      (∀ i, y i ^ N = algebraMap R F (a i : R)) ∧
      ∀ w : Ideal (𝓞 F), ∀ [w.IsMaximal] [w.LiesOver u],
        letI := Localization.AtPrime.algebraOfLiesOver u w
        Algebra.FormallyEtale R (Localization.AtPrime w) := by
  intro R
  let φ := (algebraMap (𝓞 D) R).comp (algebraMap (𝓞 K) (𝓞 D))
  have unitAt (x : 𝓞 K) (hx : x ∉ v) : IsUnit (φ x) := by
    have hxu : algebraMap (𝓞 K) (𝓞 D) x ∉ u := by
      intro h
      apply hx
      rw [hu.1]
      exact h
    exact IsLocalization.map_units (S := R)
      (⟨algebraMap (𝓞 K) (𝓞 D) x, hxu⟩ : u.primeCompl)
  have unitN : IsUnit (N : R) := by
    simpa only [map_natCast] using unitAt (N : 𝓞 K)
      (Q484.Division.prime_to_level hN hq hn v hvq)
  have comp (x : 𝓞 K) : algebraMap R D (φ x) = algebraMap K D (x : K) := by
    unfold φ
    change _ = algebraMap K D (algebraMap (𝓞 K) K x)
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply (𝓞 D) R D,
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 D) D,
      IsScalarTower.algebraMap_apply (𝓞 K) K D]
  have support := hB q hq hout v hv hvq
  choose a ha using fun i => u11PlaceQuotient (D := D)
    (unitAt (b i) (support i).1) (unitAt (c i) (support i).2)
  have image (i : Fin t) :
      algebraMap R D (a i : R) = algebraMap K D ((b i : K) / (c i : K)) := by
    rw [ha, comp, comp, map_div₀]
  have roots (i : Fin t) : y i ^ N = algebraMap R F (a i : R) := by
    rw [hy, IsScalarTower.algebraMap_apply R D F, image]
  refine ⟨unitN,a,image,roots,?_⟩
  intro w hw hwu
  exact u11_rad_local_model u w
    (u11RadClosureEtale (R := R) (K := D) (L := F) N hN unitN t a y roots gen)

#print axioms u11RadPlaceUnits
end Q484.Mixed
