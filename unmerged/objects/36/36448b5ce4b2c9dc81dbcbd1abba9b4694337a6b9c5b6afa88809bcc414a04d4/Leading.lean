import Q484.SignedDirection.Strict
import Q484.SignedDirection.Projective
import Q484.SignedDirection.Arithmetic
namespace Q484.Signed
open Module Matrix PowerSeries
open scoped Matrix Classical
set_option maxHeartbeats 1400000
theorem corrected_initial_vector {L W ι δ R Sha Frac : Type*}
    [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype δ] [DecidableEq δ]
    [CommRing R] [Nonempty Sha] [Field Frac]
    (q : ι → L) (H : Sym2 ι → L) (hi : AlgebraicIndependent ℚ (Sum.elim q H))
    (d : L) (hd : d ≠ 0) (C₀ : Matrix ι δ L) (hinj : Function.Injective C₀.mulVec)
    (hker : ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
    (φ : R →+* L) (V Z : Fin 2 → PowerSeries L) (F : Module.End L W)
    (reg : W) (hr : reg ≠ 0) (coord : W ≃ₗ[L] (Fin 2 → L))
    (c tors : ℕ) (logarithm : L) (hc : 0 < c) (htors : 0 < tors)
    (hlog : logarithm ≠ 0) (fin : Finite Sha)
    (ac : Finite Sha →
      (C₀ᵀ * ((-2/d) • (Matrix.of fun i j => H s(i,j))) * C₀).det ≠ 0 →
      ∃ u : Rˣ, signedRowCoeff (Fintype.card ι) V =
        coord ((φ (u : R) * bsdScalar Sha c tors logarithm (Fintype.card ι)) •
          (((1-F)^2 : Module.End L W) reg)))
    (low : ∀ k < Fintype.card ι, signedRowCoeff k V = 0)
    (a h g : PowerSeries L) (emb : PowerSeries L →+* Frac) (hemb : Function.Injective emb)
    (fraction : ∀ i, emb (V i) = emb a * emb (Z i) * emb g / emb h) (hh : h ≠ 0)
    (p ap : L) (hp : p ≠ 0) (hpa : p + 1 - ap ≠ 0) (ω : W)
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = (ap/p) • F ω - (1/p) • ω) :
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      ∃ t : L, t ≠ 0 ∧ w = t • reg := by
  obtain ⟨b,hb,hb'⟩ := strictAC_factor q H hi d hd C₀ hinj hker φ V F reg coord c tors
    logarithm hc htors hlog fin ac
  have hbi := (square_bijective p ap hp hpa F ω coord hω hF hrel).1
  have hv : coord (((1-F)^2 : Module.End L W) reg) ≠ 0 := by
    intro h
    apply hr
    apply hbi
    apply coord.injective
    rw [h,map_zero,map_zero]
  obtain ⟨n,lo,hn,t,ht,he⟩ := fraction_corrected_leading V Z a h g emb hemb fraction hh
    (Fintype.card ι) low _ b hb hv hb'
  have hspec := correctDeRham_spec p ap hp hpa F ω coord hω hF hrel (signedRowCoeff n Z)
  refine ⟨n,lo,hn,hspec,t,ht,hbi (coord.injective ?_)⟩
  rw [hspec,map_smul,map_smul]
  exact he
#print axioms corrected_initial_vector
end Q484.Signed
