import Q484.SignedDirection.BernardiDirection
import Q484.SignedDirection.Generator
import Q484.SignedDirection.Rational
import Q484.SignedDirection.Lift
import Q484.SignedDirection.Kernel
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem local_bernardi_direction {L W Sha Frac : Type} (p : ℕ) [Fact p.Prime] (hp₂ : 2 < p)
    (ap : ℤ) (hap : (p : ℤ) ∣ ap)
    [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    [Nonempty Sha] [Field Frac]
    (q : Wq.Point →+ ℚ_[p]) (height : Wq.Point → ℚ_[p]) (incl : ℚ_[p] →ₐ[ℚ] L)
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (hi : AlgebraicIndependent ℚ (directionEntries (mordellLog q incl) (mordellHeight hhgt incl)
      (mordellHeight_symm hhgt incl) (mordell_basis Wq.Point base points lifted).choose))
    (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hl : NormalizedLog p (RingHom.id ℚ_[p]) l)
    (hrank : 0 < rkMW)
    (d : L) (hd : d ≠ 0)
    (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ) (V Z : Fin 2 → PowerSeries L) (F : Module.End L W)
    (reg : W) (coord : W ≃ₗ[L] (Fin 2 → L))
    {I : Type} (bad : Finset I) (tam : I → ℕ) (hc : ∀ i ∈ bad, 0 < tam i)
    (fin : Finite Sha)
    (ac : ∀ (n₀ : ℕ) (C₀ : Matrix (Fin (finrank ℚ MW)) (Fin n₀) L) , (Function.Injective C₀.mulVec)
    → (∀ x, (fun i => (mordellLog q incl) ((mordell_basis Wq.Point base points lifted).choose i)) ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
      → Finite Sha →
      (C₀ᵀ * ((-2/d) • (Matrix.of fun i j => (mordellHeight hhgt incl) ((mordell_basis Wq.Point base points lifted).choose i) ((mordell_basis Wq.Point base points lifted).choose j))) * C₀).det ≠ 0 →
      ∃ u : ℤ_[p]ˣ, signedRowCoeff (Fintype.card (Fin (finrank ℚ MW))) V =
        coord ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ i ∈ bad, tam i) tors (incl (l (mordellGenerator p)).toAdd) (Fintype.card (Fin (finrank ℚ MW)))) •
          (((1-F)^2 : Module.End L W) reg)))
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), signedRowCoeff k V = 0)
    (r : ℕ) (h g : PowerSeries ℤ_[p]) (emb : PowerSeries L →+* Frac) (hemb : Function.Injective emb)
    (fraction : ∀ i, emb (V i) = emb (C (φ ((p : ℤ_[p]) ^ r))) * emb (Z i) * emb (PowerSeries.map φ g) / emb (PowerSeries.map φ h)) (hh : h ≠ 0)
    (ω : W)
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = ((ap : L)/(p : L)) • F ω - (1/(p : L)) • ω)
    (η : W) (e : W ≃ₗ[L] (Fin 2 → L)) (heω : e ω = ![1,0]) (heη : e η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = d) (pηω : pair η ω = -d)
    (raw : regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm) reg ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)) :
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {U : Submodule ℚ MW} (u : Basis κ ℚ U),
        U ≠ ⊥ → ∀ (x : W) (m : L), m ≠ 0 → regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair u x m →
          ((∃ s : L, s ≠ 0 ∧ x = s • w) ↔ U = ⊤) := by
  obtain ⟨n₀,C₀,hinj,hker⟩ := strictKernel (fun i => mordellLog q incl ((mordell_basis Wq.Point base points lifted).choose i))
  have hlog := mordellGeneratorLog_ne_zero p hl incl
  have ac₀ := ac n₀ C₀ hinj hker
  have hs := mordellHeight_symm hhgt incl
  have hden : PowerSeries.map φ h ≠ 0 := by
    intro hz
    apply hh
    apply PowerSeries.ext
    intro n
    apply hφ
    simpa using congrArg (coeff n) hz
  rw [(mordell_index Wq.Point base points lifted).2] at raw
  obtain ⟨n,lo,hn,hw,pr,all⟩ := regulator_direction_at_prime (mordellLog q incl) (mordellHeight hhgt incl) hs (mordell_basis Wq.Point base points lifted).choose hi
    (by rw [mordell_finrank]; exact hrank) d hd C₀ hinj hker φ V Z F reg coord _
    tors (incl (l (mordellGenerator p)).toAdd) (Finset.prod_pos hc) (Nat.pos_of_ne_zero (mordell_torsion_ne Wq.Point))
    hlog fin ac₀ low _ _ _ emb hemb fraction hden (p : L) (ap : L)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (signedFieldNonzero L hp₂ ap hap).2.2
    ω hω hF hrel η e heω heη pair pω pη pωη pηω
    (regulatorPairing.raw (mordellLog q incl) (mordellHeight hhgt incl) ω η pair hs _ _ _ raw)
  refine ⟨n,lo,hn,hw,pr,?_⟩
  intro κ _ _ U u hu x m hm hreg
  exact all u hu x m hm (regulatorPairing.raw (mordellLog q incl) (mordellHeight hhgt incl) ω η pair hs u x m hreg)

#print axioms local_bernardi_direction
end Q484.Signed
