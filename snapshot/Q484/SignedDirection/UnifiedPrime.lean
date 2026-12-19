import Q484.SignedFull.Unified
import Q484.SignedDirection.LocalDirection
namespace Q484.Signed
open PowerSeries Module Filter
open scoped Topology
open scoped Matrix Classical TensorProduct

set_option maxHeartbeats 5800000
set_option maxRecDepth 8192
universe uD uΓ uR uSha uK uL uM
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)

theorem regulator_direction_unified (p : ℕ) [Fact p.Prime] (aₚ : ℤ)
    (Sha : Type uSha) [Nonempty Sha] (hr : 0 < rkMW) (hp₂ : 2 < p) (hap : (p : ℤ) ∣ aₚ)
    {K : Type uK} {L : Type uL} {W : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    [AddCommGroup W] [Module L W]
    (V Z : Fin 2 → PowerSeries L)
    {h g : PowerSeries ℤ_[p]} (e : ℕ)
    (hh : h ≠ 0)
    {Frac : Type*} [Field Frac] (emb : PowerSeries L →+* Frac) (hemb : Function.Injective emb)
    (fraction : ∀ i, emb (V i) = emb (C (φ ((p : ℤ_[p]) ^ e))) * emb (Z i) *
      emb (PowerSeries.map φ g) / emb (PowerSeries.map φ h))
    (Q : MW →ₗ[ℚ] L) (T : MW →ₗ[ℚ] MW →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (base : Basis (Fin rkMW) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin rkMW → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (q : (Fin (finrank ℚ MW)) → L) (H : Sym2 (Fin (finrank ℚ MW)) → L) (hi : AlgebraicIndependent K (Sum.elim q H))
    (entries : Sum.elim q H = directionEntries Q T hs (mordell_basis Wq.Point base points lifted).choose)
    (d : K)
    {ι : Type*} (bad : Finset ι) (tamagawa : ι → ℕ) (logarithm : L)
    (hc : ∀ v ∈ bad, 0 < tamagawa v) (hlog : logarithm ≠ 0)
    (hd : d ≠ 0)
    (low : ∀ k < Fintype.card (Fin (finrank ℚ MW)), signedRowCoeff k V = 0)
    (F : Module.End L W) (ω η reg : W) (coord dω : W ≃ₗ[L] (Fin 2 → L))
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = (algebraMap K L (aₚ : K)/algebraMap K L (p : K)) • F ω -
      (1/algebraMap K L (p : K)) • ω)
    (hdω : dω ω = ![1,0]) (hdη : dω η = ![0,1])
    (pair : W →ₗ[L] W →ₗ[L] L)
    (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = algebraMap K L d) (pηω : pair η ω = -algebraMap K L d)
    (raw : ∀ c : K, pair reg (η + algebraMap K L c • ω) =
      ((-2 : L) • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det /
          (algebraMap K L ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : K))^2 /
          pair ω (η + algebraMap K L c • ω) ^ (Fintype.card (Fin (finrank ℚ MW)) - 1))
    {δ : Type*} [Fintype δ] [DecidableEq δ]
    (C₀ : Matrix (Fin (finrank ℚ MW)) δ L) (hinj : Function.Injective C₀.mulVec)
    (hker : ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C₀ *ᵥ y = x)
    (ac : Finite Sha →
      (Matrix.transpose C₀ * (algebraMap K L (-2/d) • (Matrix.of fun i j => H s(i,j))) * C₀).det ≠ 0 → ∃ u : ℤ_[p]ˣ, signedRowCoeff (Fintype.card (Fin (finrank ℚ MW))) V =
      coord ((φ (u : ℤ_[p]) * bsdScalar Sha (∏ v ∈ bad, tamagawa v) tors logarithm (Fintype.card (Fin (finrank ℚ MW)))) •
        (((1-F)^2 : Module.End L W) reg))) :
    Finite Sha →
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham coord p aₚ (signedRowCoeff n Z)
      coord (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      (∃ t : L, t ≠ 0 ∧ w = t • reg) ∧
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {U : Submodule ℚ MW} (u : Basis κ ℚ U),
        U ≠ ⊥ → ∀ (x : W) (m : L), m ≠ 0 → rawPR Q T ω η pair u x m →
          ((∃ s : L, s ≠ 0 ∧ x = s • w) ↔ U = ⊤) := by
  intro fin
  let b := (mordell_basis Wq.Point base points lifted).choose
  have hq : q = fun i => Q (b i) := funext fun i => congrFun entries (.inl i)
  have hT : (Matrix.of fun i j => H s(i,j)) = Matrix.of fun i j => T (b i) (b j) := by
    ext i j
    exact congrFun entries (.inr s(i,j))
  have hi' : AlgebraicIndependent ℚ (directionEntries Q T hs b) := by
    rw [← entries]
    exact hi.restrictScalars (algebraMap ℚ K).injective
  rw [hq] at hker
  rw [hT, map_div₀, map_neg, map_ofNat] at ac
  rw [hq,hT,(mordell_index Wq.Point base points lifted).2] at raw
  simp only [map_natCast, map_intCast] at hrel raw
  have hden : PowerSeries.map φ h ≠ 0 := by
    intro hz
    apply hh
    apply PowerSeries.ext
    intro n
    apply hφ
    simpa using congrArg (coeff n) hz
  refine regulator_direction_at_prime Q T hs b hi' (by rw [mordell_finrank]; exact hr)
    (algebraMap K L d) (map_ne_zero_iff _ (algebraMap K L).injective |>.mpr hd)
    C₀ hinj hker φ V Z F reg coord _ tors logarithm (Finset.prod_pos hc)
    (Nat.pos_of_ne_zero (mordell_torsion_ne Wq.Point)) hlog fin ac low _ _ _ emb hemb fraction hden
    (p : L) (aₚ : L) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (signedFieldNonzero L hp₂ aₚ hap).2.2 ω hω hF hrel η dω hdω hdη pair pω pη pωη pηω ?_
  intro z hz
  have hb (i) : ((b.map (Submodule.topEquiv).symm i : (⊤ : Submodule ℚ MW)) : MW) = b i := by
    rw [Basis.map_apply]
    rfl
  rcases hz with rfl | rfl
  · simpa only [map_zero, hb] using raw 0
  · simpa only [map_one, hb] using raw 1

#print axioms regulator_direction_unified
end Q484.Signed
