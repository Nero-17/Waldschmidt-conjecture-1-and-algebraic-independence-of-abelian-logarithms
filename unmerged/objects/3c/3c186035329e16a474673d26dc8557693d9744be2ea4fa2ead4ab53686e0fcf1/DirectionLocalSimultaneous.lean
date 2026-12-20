import Q484.SignedDirection.DirectionSimultaneous
import Q484.SignedDirection.DirectionLocalFull
namespace Q484.Signed
open Q484.Mixed Module Matrix PowerSeries Q484.Height Q484.HeightGrid
open scoped Matrix Classical TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem directionLocalSimultaneous
    {L : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (hi : AlgebraicIndependent ℚ (directionEntries (mordellLog q incl) (mordellHeight hhgt incl)
      (mordellHeight_symm hhgt incl) (mordell_basis Wq.Point base points lifted).choose)) :
  ∀ {W Sha Frac : Type} (hp₂ : 2 < p) (ap : ℤ) (hap : (p : ℤ) ∣ ap)
    [AddCommGroup W] [Module L W] [Nonempty Sha] [Field Frac]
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
    (raw : regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm) reg ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)),
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p ap (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      ∃ R : Submodule ℚ MW → W,
        (∀ U : Submodule ℚ MW, regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl)
          ω η pair (Module.finBasis ℚ U) (R U) 1) ∧
        (∀ U : Submodule ℚ MW, U ≠ ⊥ → R U ≠ 0) ∧
        (∀ U V : Submodule ℚ MW, U ≠ ⊥ → V ≠ ⊥ →
          ((∃ t : L, t ≠ 0 ∧ R U = t • R V) ↔ U = V)) ∧
        ∀ U : Submodule ℚ MW, U ≠ ⊥ → ((∃ t : L, t ≠ 0 ∧ R U = t • w) ↔ U = ⊤) := by
  intro W Sha Frac hp₂ ap hap _ _ _ _ l hl hrank d hd φ hφ V Z F reg coord I bad tam hc fin ac
    low r h g emb hemb fraction hh ω hω hF hrel η e heω heη pair pω pη pωη pηω raw
  have inj : DirectionInjectiveActual Wq q incl hhgt base points lifted := directionInjectiveActual Wq q incl hhgt base points lifted hi
  have full : DirectionLocalFull Wq base points lifted incl q hhgt := directionLocalFull Wq base points lifted incl q hhgt hi
  obtain ⟨R,hR,nz,_,separate⟩ :=
    DirectionInjectiveActual.simultaneous Wq q incl hhgt base points lifted inj
      ω η e heω heη d hd pair pω pη pωη pηω
  obtain ⟨n,zero,nonzero,correct,prop,identify⟩ :=
    full (Sha := Sha) hp₂ ap hap l hl hrank d hd φ hφ V Z F reg coord bad tam hc fin ac
      low r h g emb hemb fraction hh ω hω hF hrel η e heω heη pair pω pη pωη pηω raw
  exact ⟨n,zero,nonzero,correct,prop,R,hR,nz,separate,fun U hu =>
    identify (Module.finBasis ℚ U) hu (R U) 1 one_ne_zero (hR U)⟩

#print axioms directionLocalSimultaneous
end Q484.Signed


