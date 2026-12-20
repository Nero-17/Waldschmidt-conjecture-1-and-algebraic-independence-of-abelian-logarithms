import Q484.SignedDirection.Leading
import Q484.SignedDirection.Regulator
namespace Q484.Signed
open Module Matrix PowerSeries
open scoped Matrix Classical
set_option maxHeartbeats 1400000
theorem regulator_direction_at_prime {L W E δ R Sha Frac : Type*}
    [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E] [Fintype δ] [DecidableEq δ]
    [CommRing R] [Nonempty Sha] [Field Frac]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries Q T hs b))
    (hrank : 0 < finrank ℚ E)
    (d : L) (hd : d ≠ 0) (C₀ : Matrix (Fin (finrank ℚ E)) δ L) (hinj : Function.Injective C₀.mulVec)
    (hker : ∀ x, (fun i => Q (b i)) ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
    (φ : R →+* L) (V Z : Fin 2 → PowerSeries L) (F : Module.End L W)
    (reg : W) (coord : W ≃ₗ[L] (Fin 2 → L))
    (c tors : ℕ) (logarithm : L) (hc : 0 < c) (htors : 0 < tors)
    (hlog : logarithm ≠ 0) (fin : Finite Sha)
    (ac : Finite Sha →
      (C₀ᵀ * ((-2/d) • (Matrix.of fun i j => T (b i) (b j))) * C₀).det ≠ 0 →
      ∃ u : Rˣ, signedRowCoeff (Fintype.card (Fin (finrank ℚ E))) V =
        coord ((φ (u : R) * bsdScalar Sha c tors logarithm (Fintype.card (Fin (finrank ℚ E)))) •
          (((1-F)^2 : Module.End L W) reg)))
    (low : ∀ k < Fintype.card (Fin (finrank ℚ E)), signedRowCoeff k V = 0)
    (a h g : PowerSeries L) (emb : PowerSeries L →+* Frac) (hemb : Function.Injective emb)
    (fraction : ∀ i, emb (V i) = emb a * emb (Z i) * emb g / emb h) (hh : h ≠ 0)
    (p ap : L) (hp : p ≠ 0) (hpa : p + 1 - ap ≠ 0) (ω : W)
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = (ap/p) • F ω - (1/p) • ω)
    (η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    (raw : rawPR Q T ω η pair (b.map (Submodule.topEquiv).symm) reg (tors : L)) :
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {U : Submodule ℚ E} (u : Basis κ ℚ U),
        U ≠ ⊥ → ∀ (x : W) (m : L), m ≠ 0 → rawPR Q T ω η pair u x m →
          ((∃ s : L, s ≠ 0 ∧ x = s • w) ↔ U = ⊤) := by
  letI : Nonempty (Fin (finrank ℚ E)) := ⟨⟨0,hrank⟩⟩
  letI : Nontrivial E := Module.finrank_pos_iff.mp hrank
  let B := b.map (Submodule.topEquiv).symm
  have ht : (tors : L) ≠ 0 := Nat.cast_ne_zero.mpr htors.ne'
  have hreg := rawPR_coordinates Q T ω η pair B hs e heω heη d hd pω pη pωη pηω
    top_ne_bot reg _ ht raw
  have hr := actual_regulator_ne Q T hs b hi B e top_ne_bot reg hreg
  let H := fun z => directionEntries Q T hs b (.inr z)
  have hi' : AlgebraicIndependent ℚ (Sum.elim (fun i => Q (b i)) H) := by
    have eq : Sum.elim (fun i => Q (b i)) H = directionEntries Q T hs b := by
      funext j
      cases j <;> rfl
    rw [eq]
    exact hi
  obtain ⟨n,lo,hn,hw,t,ht₁,ht₂⟩ := corrected_initial_vector (fun i => Q (b i)) H hi'
    d hd C₀ hinj hker φ V Z F reg hr coord c tors logarithm hc htors hlog fin ac low
    a h g emb hemb fraction hh p ap hp hpa ω hω hF hrel
  refine ⟨n,lo,hn,hw,⟨t,ht₁,ht₂⟩,?_⟩
  intro κ _ _ U u hu x m hm hx
  have hy := rawPR_coordinates Q T ω η pair u hs e heω heη d hd pω pη pωη pηω hu x m hm hx
  apply actual_regulator_iff Q T hs b hi u B e x _ hy
  obtain ⟨r,hr₁,hr₂⟩ := hreg
  refine ⟨t*r,mul_ne_zero ht₁ hr₁,?_⟩
  rw [(signedCoordinates_smul e _ _ _).mp ht₂,hr₂,smul_smul]

#print axioms regulator_direction_at_prime
end Q484.Signed
