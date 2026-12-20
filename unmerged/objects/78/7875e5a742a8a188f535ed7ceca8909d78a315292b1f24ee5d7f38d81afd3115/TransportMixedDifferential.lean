import Q484.CrystalFull.TransportPDSeries

namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
variable {R U B S : Type*} [CommRing R] [CommRing U] [CommRing B] [CommRing S]
    [Algebra R U] [Algebra R B] [Algebra U S] {N : ℕ}
set_option maxHeartbeats 1800000

theorem transportMixedChain (hs : (N : U) = 0)
    (φ : AdjoinRoot (X^N : U[X]) →ₐ[U] S) (δ : Derivation U S S)
    (hroot : δ (φ (AdjoinRoot.root _)) = 1) (z : AdjoinRoot (X^N : U[X])) :
    δ (φ z) = φ (traceRootDeriv hs z) := by
  induction z using AdjoinRoot.induction_on with
  | ih F =>
    rw [trace_root_deriv_mk, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply,
      Derivation.map_aeval, smul_eq_mul,hroot,mul_one,aeval_algHom_apply,AdjoinRoot.aeval_eq]

theorem transportMixedCoefficients (pos : 0 < N) (hs : (N : U) = 0)
    (φ : AdjoinRoot (X^N : U[X]) →ₐ[U] S) (δ : Derivation U S S)
    (repr : S →ₗ[U] (ℕ →₀ U)) (hroot : δ (φ (AdjoinRoot.root _)) = 1)
    (hshift : ∀ x, pdDiff (repr x) = repr (δ x))
    (hconst : ∀ F : U[X], repr (φ (AdjoinRoot.mk (X^N : U[X]) F)) 0 = F.coeff 0)
    (z : AdjoinRoot (X^N : U[X])) :
    repr (φ z) = PDSeries.truncEmbed pos hs z := by
  induction z using AdjoinRoot.induction_on with
  | ih F =>
    rw [PDSeries.truncEmbed_mk]
    ext m
    rw [PDSeries.embed_apply]
    induction m generalizing F with
    | zero => simp [hconst]
    | succ m ih =>
      rw [← pdDiff_apply,hshift,transportMixedChain hs φ δ hroot,
        trace_root_deriv_mk,ih,coeff_derivative,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc]

theorem transportMixedDifferential [Algebra R S] [IsScalarTower R U S]
    (pos : 0 < N) (hs : (N : U) = 0)
    (path : B →ₐ[R] AdjoinRoot (X^N : U[X]))
    (φ : AdjoinRoot (X^N : U[X]) →ₐ[U] S) (δ : Derivation U S S)
    (repr : S →ₗ[U] (ℕ →₀ U)) (hroot : δ (φ (AdjoinRoot.root _)) = 1)
    (hshift : ∀ x, pdDiff (repr x) = repr (δ x))
    (hconst : ∀ F : U[X], repr (φ (AdjoinRoot.mk (X^N : U[X]) F)) 0 = F.coeff 0)
    (pull : Ω[B⁄R] →ₗ[R] S)
    (hpair : ∀ x y, pull (x • D R B y) = φ (path x) * δ (φ (path y)))
    (ω : Ω[B⁄R]) :
    repr (pull ω) = PDSeries.truncEmbed pos hs (traceTruncForm hs path ω) := by
  rw [← transportMixedCoefficients pos hs φ δ repr hroot hshift hconst]
  apply congrArg repr
  refine kahler_add_ext pull ((φ.restrictScalars R).toLinearMap.comp
    (traceTruncForm hs path)) ?_ ω
  intro x y
  change pull (x • D R B y) = φ (traceTruncForm hs path (x • D R B y))
  rw [hpair,trace_trunc_form_pair,map_mul,transportMixedChain hs φ δ hroot]

#print axioms transportMixedDifferential
end Q484.CrystalFull

