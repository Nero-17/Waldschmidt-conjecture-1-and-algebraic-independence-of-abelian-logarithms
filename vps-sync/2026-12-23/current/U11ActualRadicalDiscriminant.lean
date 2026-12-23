import Q484.Mixed.RadicalField
import U11RadSupUnramified
import U11RadIndexedDifferent
import JMapHeightU11RadIndexedNorm

open NumberField Q484.Division Module UniqueFactorizationMonoid IsDedekindDomain
open scoped Classical NumberField
namespace Q484.Mixed
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

theorem u11ActualRadicalDiscriminant {K Ω T : Type} [Field K] [Field Ω] [NumberField K]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω] [Fintype T]
    (D : IntermediateField K Ω) [NumberField D] [Normal K D] [FiniteDimensional K D]
    (S B : Finset ℕ) (primeB : ∀ q ∈ B, Nat.Prime q) (N : ℕ) (hn : 0 < N)
    (hu : unramifiedOutside K D (S ∪ N.primeFactors))
    (hμ : ∀ z : Ω, z ^ N = 1 → z ∈ D)
    (a : T → Kˣ) (b c : T → 𝓞 K) (ha : ∀ i, (a i : K) = (b i : K) / (c i : K))
    (hB : ∀ q : ℕ, q.Prime → q ∉ B → ∀ v : Ideal (𝓞 K), v.IsMaximal →
      v.LiesOver (Ideal.span {(q : ℤ)}) → ∀ i, b i ∉ v ∧ c i ∉ v) :
    ∃ y : T → Ωˣ, (∀ i, (y i : Ω)^N = algebraMap K Ω (a i : K)) ∧
      let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
      let hDF : D ≤ F := le_sup_left
      letI : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
      ∃ _nf : NumberField F, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
        finrank K F ≤ finrank K D * N ^ Fintype.card T ∧
        unramifiedOutside K F ((S ∪ B) ∪ N.primeFactors) ∧
        IsScalarTower ℚ D F ∧ IsGalois D F ∧
        unramifiedOutside D F (B ∪ N.primeFactors) ∧
        (∀ q ∈ B ∪ N.primeFactors, ∀ w ∈ u11Index F q,
          (normalizedFactors (differentIdeal (𝓞 D) (𝓞 F))).count
            (u11Place F (u11Index F) (u11Enumerate F) q w) ≤
          u11RelativeIndex D F (u11Index F) (u11Enumerate F) q w - 1 +
          u11RelativeIndex D F (u11Index F) (u11Enumerate F) q w *
            (u11BaseIndex D F (u11Index F) (u11Enumerate F) q w *
              (finrank D F).factorization q)) ∧
        Q484.Division.rootDiscr F ≤ Q484.Division.rootDiscr D * ↑(finrank D F) *
          ↑(∏ q ∈ B ∪ N.primeFactors, q) ∧
        ∃ z : T → Fˣ, (∀ i, ((z i : F) : Ω) = (y i : Ω)) ∧
          ∀ i, z i ^ N = Units.map (algebraMap K F).toMonoidHom (a i) := by
  choose y hy using fun i => unit_pow_onto N hn (Units.map (algebraMap K Ω).toMonoidHom (a i))
  have eq (i : T) : (y i : Ω) ^ N = algebraMap K Ω (a i : K) :=
    (map_pow (Units.coeHom Ω) (y i) N).symm.trans (congrArg Units.val (hy i))
  let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
  obtain ⟨hf, hd⟩ := radical_degree D hn a y eq
  have : FiniteDimensional K F := hf
  have : Normal K F := radical_normal D hμ a y eq
  have : NumberField F := by
    have : FiniteDimensional ℚ F := Module.Finite.trans K F
    constructor <;> infer_instance
  have : IsGalois K D := by constructor <;> infer_instance
  have : IsGalois K F := by constructor <;> infer_instance
  have hDF : D ≤ F := le_sup_left
  letI : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
  haveI : IsScalarTower K D F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℚ D F := by infer_instance
  haveI : IsGalois D F := IsGalois.tower_top_of_isGalois K D F
  have e (i : T) : (y i : Ω)^N = algebraMap K Ω ((b i : K) / (c i : K)) := by
    rw [eq, ha]
  have rel : unramifiedOutside D F (B ∪ N.primeFactors) :=
    (@u11RadSupUnramified K Ω T _ _ _ _ _ D _ N hn b c y e B hB (inferInstanceAs (NumberField F))).2
  have primes : ∀ q ∈ B ∪ N.primeFactors, Nat.Prime q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hb | hp
    · exact primeB q hb
    · exact (Nat.mem_primeFactors.mp hp).1
  have count := u11RadIndexedDifferent D F (B ∪ N.primeFactors) primes
  have bound := u11RadIndexedNorm D F (B ∪ N.primeFactors) primes rel count
  refine ⟨y, eq, inferInstanceAs (NumberField F), hf, inferInstanceAs (Normal K F), hDF, hd,
    radical_unramified D F S B N hn hu b c y e hB rfl,
    inferInstanceAs (IsScalarTower ℚ D F), inferInstanceAs (IsGalois D F), rel, count, bound, ?_⟩
  have mem (i : T) : (y i : Ω) ∈ F :=
    (show IntermediateField.adjoin K (Set.range (fun j => (y j : Ω))) ≤ F
      from le_sup_right) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
  let r (i : T) : F := ⟨y i, mem i⟩
  have nz (i : T) : r i ≠ 0 := fun h => (y i).ne_zero (congrArg (fun z : F => (z : Ω)) h)
  refine ⟨fun i => Units.mk0 (r i) (nz i), fun _ => rfl, fun i => Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  apply Subtype.ext
  exact (map_pow F.val (r i) N).trans (eq i)

#print axioms u11ActualRadicalDiscriminant
end Q484.Mixed
