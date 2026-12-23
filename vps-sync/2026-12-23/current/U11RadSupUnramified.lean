import U11RadSupGeneration
import U11RadPlaceUnits
import Q484.Division.EtaleIndex
import Q484.Division.Ramification

namespace Q484.Mixed
open NumberField Q484.Division
open scoped Classical

set_option maxHeartbeats 2400000 in
private theorem radRelativePlaces {K D F : Type} [Field K] [Field D] [Field F]
    [NumberField K] [NumberField D] [NumberField F] [Algebra K D] [Algebra D F]
    {t : ℕ} (b c : Fin t → 𝓞 K) (B : Finset ℕ)
    (hB : ∀ q : ℕ, q.Prime → q ∉ B → ∀ v : Ideal (𝓞 K), v.IsMaximal →
      v.LiesOver (Ideal.span {(q : ℤ)}) → ∀ i, b i ∉ v ∧ c i ∉ v)
    (N : ℕ) (hN : 0 < N) (y : Fin t → F)
    (hy : ∀ i, y i ^ N = algebraMap D F (algebraMap K D ((b i : K) / (c i : K))))
    (gen : IntermediateField.adjoin D (Set.range y) = ⊤) :
    (∀ q : ℕ, q.Prime → q ∉ B ∪ N.primeFactors →
      ∀ u : Ideal (𝓞 D), ∀ [u.IsMaximal] [u.LiesOver (Ideal.span {(q : ℤ)})],
      ∀ w : Ideal (𝓞 F), ∀ [w.IsMaximal] [w.LiesOver u],
        letI := Localization.AtPrime.algebraOfLiesOver u w
        Algebra.FormallyEtale (Localization.AtPrime u) (Localization.AtPrime w) ∧
          u.ramificationIdx' w = 1) ∧
    unramifiedOutside D F (B ∪ N.primeFactors) := by
  suffices h : ∀ q : ℕ, q.Prime → q ∉ B ∪ N.primeFactors →
      ∀ u : Ideal (𝓞 D), ∀ [u.IsMaximal] [u.LiesOver (Ideal.span {(q : ℤ)})],
      ∀ w : Ideal (𝓞 F), ∀ [w.IsMaximal] [w.LiesOver u],
        letI := Localization.AtPrime.algebraOfLiesOver u w
        Algebra.FormallyEtale (Localization.AtPrime u) (Localization.AtPrime w) ∧
          u.ramificationIdx' w = 1 by
    exact ⟨h, fun q hq hout u hum huq w hwm hwu =>
      (@h q hq hout u hum huq w hwm hwu).2⟩
  intro q hq hout u hum huq w hwm hwu
  have hb : q ∉ B := fun h => hout (Finset.mem_union_left _ h)
  have hn : q ∉ N.primeFactors := fun h => hout (Finset.mem_union_right _ h)
  let v := u.under (𝓞 K)
  have hv : v.IsMaximal := by unfold v; infer_instance
  have hvq : v.LiesOver (Ideal.span {(q : ℤ)}) := by unfold v; infer_instance
  have huv : u.LiesOver v := ⟨rfl⟩
  let R := Localization.AtPrime u
  have hle := u.primeCompl_le_nonZeroDivisors
  letI : Algebra R D := IsLocalization.localizationAlgebraOfSubmonoidLe R D _ _ hle
  have hRD : IsScalarTower (𝓞 D) R D :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R D _ _ hle
  have hfrac : IsFractionRing R D :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization u.primeCompl R D
  letI : Algebra R F := ((algebraMap D F).comp (algebraMap R D)).toAlgebra
  have hRDF : IsScalarTower R D F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hRF : IsScalarTower (𝓞 D) R F := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply (𝓞 D) D F z,
      IsScalarTower.algebraMap_apply R D F, ← IsScalarTower.algebraMap_apply (𝓞 D) R D]
  obtain ⟨_, _, _, _, et⟩ := u11RadPlaceUnits (D := D) (F := F)
    b c B hB q hq hb N hN hn v hvq u y hy gen
  exact ⟨@et w hwm hwu, ramificationIdx_one_of_formallyEtale u w (@et w hwm hwu)⟩

set_option maxHeartbeats 2400000 in
theorem u11RadSupUnramified {K Ω T : Type} [Field K] [Field Ω] [NumberField K]
    [Algebra K Ω] [Fintype T] (D : IntermediateField K Ω) [NumberField D]
    (N : ℕ) (hN : 0 < N) (b c : T → 𝓞 K) (y : T → Ωˣ)
    (hy : ∀ i, (y i : Ω)^N = algebraMap K Ω ((b i : K) / (c i : K)))
    (B : Finset ℕ)
    (hB : ∀ q : ℕ, q.Prime → q ∉ B → ∀ v : Ideal (𝓞 K), v.IsMaximal →
      v.LiesOver (Ideal.span {(q : ℤ)}) → ∀ i, b i ∉ v ∧ c i ∉ v) :
    let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
    let hDF : D ≤ F := le_sup_left
    letI : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
    ∀ [NumberField F], (∀ q : ℕ, q.Prime → q ∉ B ∪ N.primeFactors →
      ∀ u : Ideal (𝓞 D), ∀ [u.IsMaximal] [u.LiesOver (Ideal.span {(q : ℤ)})],
      ∀ w : Ideal (𝓞 F), ∀ [w.IsMaximal] [w.LiesOver u],
        letI := Localization.AtPrime.algebraOfLiesOver u w
        Algebra.FormallyEtale (Localization.AtPrime u) (Localization.AtPrime w) ∧
          u.ramificationIdx' w = 1) ∧
    unramifiedOutside D F (B ∪ N.primeFactors) := by
  intro F hDF nf
  letI : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
  let e := (Fintype.equivFin T).symm
  obtain ⟨z, _, hz, gen⟩ := u11RadSupGeneration D N b c y hy
  exact radRelativePlaces (K := K) (D := ↥D) (F := ↥F) (b ∘ e) (c ∘ e) B
    (fun q hq ho v hv hvq i => hB q hq ho v hv hvq (e i)) N hN z hz gen

#print axioms u11RadSupUnramified
end Q484.Mixed
