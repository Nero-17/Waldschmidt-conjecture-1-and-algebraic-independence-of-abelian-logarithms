import Q484.Crystal.LevelChart
import Q484.Crystal.FullLevel

namespace Q484.Crystal

theorem deuring72_level_prime (p d : ℕ) (hp : 0 < p) (hd : 0 < d) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ.Coprime (p * d) := by
  obtain ⟨ℓ, hlarge, hprime⟩ := Nat.exists_infinite_primes (p * d + 5)
  refine ⟨ℓ, hprime, by omega, hprime.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  have := Nat.le_of_dvd (Nat.mul_pos hp hd) h
  omega

/-- A nonconstant affine function supplies the vanishing element used
for the transcendence test. It need not be a uniformizer. -/
theorem deuring72_chart_j {k R L : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field L] [Algebra k L] (x y : R →ₐ[k] k) (hxy : x ≠ y)
    (j : R) (i : R →ₐ[k] L) (hi : Function.Injective i)
    (T : k → Type*) [∀ b, Finite (T b)]
    (basis : ∀ b, {φ : R →ₐ[k] k // φ j = b} → T b × T b)
    (rigid : ∀ b, Function.Injective (basis b)) :
    Transcendental k (i j) := by
  have hex : ∃ a, x a ≠ y a := by
    by_contra! h
    exact hxy (AlgHom.ext h)
  obtain ⟨a, ha⟩ := hex
  refine full_level_generic_j x (a - algebraMap k R (x a)) ?_ ?_ j i hi T basis rigid
  · intro h
    have hy := congrArg y (sub_eq_zero.mp h)
    exact ha (hy.trans (y.commutes (x a))).symm
  · rw [map_sub, x.commutes]
    exact sub_self (x a)

/-- The coordinate equivalence and the fine moduli classification are
inputs. The quotient with adjusted basis has the prescribed closed point,
so its class determines a unique coordinate in that formal neighbourhood. -/
theorem deuring72_quotient_coordinate {E D W F S : Type*}
    [AddCommGroup E] [AddCommGroup D] [CommRing W] {ℓ : ℕ} [NeZero ℓ]
    (f : E →+ D) (i : LevelPlane ℓ →+ E)
    (C : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ) (β : E →+ E) (h : D ≃+ E)
    (hf : ∀ x, h (f x) = β x) (hC : ∀ x, β (i x) = i (C x))
    (special : F → S) (closed : S) (quotient : F)
    (fine : (∀ v, h (adjustedLevel f i C v) = i v) → special quotient = closed)
    (admissible : PowerSeries W → Prop)
    (chart : {s // admissible s} ≃ {q // special q = closed}) :
    ∃! s : {s // admissible s}, (chart s).val = quotient := by
  let q : {q // special q = closed} := ⟨quotient, fine (adjustedLevel_eq f i C β h hf hC)⟩
  refine ⟨chart.symm q, ?_, ?_⟩
  · exact congrArg Subtype.val (chart.apply_symm_apply q)
  · intro s hs
    apply chart.injective
    rw [chart.apply_symm_apply]
    exact Subtype.ext hs

#print axioms deuring72_level_prime
#print axioms deuring72_chart_j
#print axioms deuring72_quotient_coordinate

end Q484.Crystal
