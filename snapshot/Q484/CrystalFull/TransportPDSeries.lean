import Q484.CrystalFull.TransportPrimitiveUnique

namespace Q484.Crystal.PDSeries
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {N : ℕ}

abbrev d : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := pdDiff
abbrev integrate : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := pdPrimitive

def embed : R[X] →ₗ[R] (ℕ →₀ R) where
  toFun := pdExpansion 0
  map_add' F G := by ext m; simp [pdExpansion_apply, add_mul]
  map_smul' a F := by ext m; simp [pdExpansion_apply, mul_assoc]

theorem embed_apply (F : R[X]) (m : ℕ) :
    embed F m = F.coeff m * (m.factorial : R) := by
  change pdExpansion 0 F m = _
  simp [pdExpansion_apply]

theorem d_apply (J : ℕ →₀ R) (m : ℕ) : d J m = J (m+1) := rfl

theorem embed_zero (pos : 0 < N) (hN : (N : R) = 0) (F : R[X]) :
    embed (X^N * F) = 0 := by
  induction F using Polynomial.induction_on' with
  | add P Q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, map_smul, ← pow_add]
    have he : ((N+i).factorial : R) = 0 := by
      obtain ⟨b,hb⟩ := Nat.dvd_factorial pos (Nat.le_add_right N i)
      rw [hb,Nat.cast_mul,hN,zero_mul]
    have hz : embed (X^(N+i) : R[X]) = 0 := by
      ext m
      by_cases eq : N+i = m
      · subst m
        simp [embed_apply,he]
      · simp [embed_apply,coeff_X_pow,eq,Ne.symm eq]
    rw [hz,smul_zero]

theorem embed_congr (pos : 0 < N) (hN : (N : R) = 0) (F G : R[X])
    (eq : AdjoinRoot.mk (X^N : R[X]) F = AdjoinRoot.mk (X^N : R[X]) G) :
    embed F = embed G := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  obtain ⟨Q,hQ⟩ := AdjoinRoot.mk_eq_zero.mp ((map_sub _ F G).trans (sub_eq_zero.mpr eq) :
    AdjoinRoot.mk (X^N : R[X]) (F-G) = 0)
  rw [hQ, embed_zero pos hN]

private theorem rep (x : AdjoinRoot (X^N : R[X])) :
    ∃ F : R[X], AdjoinRoot.mk (X^N : R[X]) F = x := by
  induction x using AdjoinRoot.induction_on with
  | ih F => exact ⟨F,rfl⟩

private def liftEmbed (x : AdjoinRoot (X^N : R[X])) := embed (rep x).choose

private theorem liftEmbed_mk (pos : 0 < N) (hN : (N : R) = 0) (F : R[X]) :
    liftEmbed (AdjoinRoot.mk (X^N : R[X]) F) = embed F :=
  embed_congr pos hN _ _ (rep _).choose_spec

def truncEmbed (pos : 0 < N) (hN : (N : R) = 0) :
    AdjoinRoot (X^N : R[X]) →ₗ[R] (ℕ →₀ R) where
  toFun := liftEmbed
  map_add' a b := by
    obtain ⟨P,rfl⟩ := rep a
    obtain ⟨Q,rfl⟩ := rep b
    rw [← map_add,liftEmbed_mk pos hN,liftEmbed_mk pos hN,liftEmbed_mk pos hN,map_add]
  map_smul' a b := by
    obtain ⟨P,rfl⟩ := rep b
    have e : a • AdjoinRoot.mk (X^N : R[X]) P =
        AdjoinRoot.mk (X^N : R[X]) (a • P) := by
      rw [smul_eq_C_mul,map_mul,Algebra.smul_def]
      rfl
    rw [e,liftEmbed_mk pos hN,liftEmbed_mk pos hN,map_smul,RingHom.id_apply]

variable (pos : 0 < N) (hN : (N : R) = 0)

def truncIntegral (pos : 0 < N) (hN : (N : R) = 0) :
    AdjoinRoot (X^N : R[X]) →ₗ[R] (ℕ →₀ R) := integrate.comp (truncEmbed pos hN)

theorem truncEmbed_mk (F : R[X]) :
    truncEmbed pos hN (AdjoinRoot.mk (X^N : R[X]) F) = embed F :=
  liftEmbed_mk pos hN F

theorem truncIntegral_mk (F : R[X]) :
    truncIntegral pos hN (AdjoinRoot.mk (X^N : R[X]) F) = pdIntegral 0 F :=
  congrArg integrate (truncEmbed_mk pos hN F)

theorem truncIntegral_spec (x : AdjoinRoot (X^N : R[X])) :
    d (truncIntegral pos hN x) = truncEmbed pos hN x ∧ truncIntegral pos hN x 0 = 0 :=
  ⟨pdDiff_primitive _,rfl⟩

theorem truncIntegral_unique (x : AdjoinRoot (X^N : R[X])) (J : ℕ →₀ R)
    (hd : d J = truncEmbed pos hN x) (hz : J 0 = 0) :
    J = truncIntegral pos hN x :=
  pdPrimitive_unique _ _ hd hz

#print axioms truncIntegral_mk
#print axioms truncIntegral_spec
#print axioms truncIntegral_unique
end
end Q484.Crystal.PDSeries
