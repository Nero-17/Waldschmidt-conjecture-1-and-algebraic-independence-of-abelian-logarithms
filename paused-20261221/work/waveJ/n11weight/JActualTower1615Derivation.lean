import Mathlib

namespace Q484.Curve
open MvPolynomial TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {F K : Type*} {J : Type*} [Field F] [Field K] [Algebra F K]

/-- Localizing the polynomial ring and using separable generation over
its perfect fraction field makes the evaluation map formally smooth. -/
private theorem tower1615Smooth [CharZero F] 
    [Algebra (MvPolynomial J F) K] [IsScalarTower F (MvPolynomial J F) K]
    (hinj : Function.Injective (algebraMap (MvPolynomial J F) K)) :
    Algebra.FormallySmooth (MvPolynomial J F) K := by
  letI : FaithfulSMul (MvPolynomial J F) K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  letI : Algebra (FractionRing (MvPolynomial J F)) K := FractionRing.liftAlgebra (MvPolynomial J F) K
  let _ : Algebra.IsAlgebraic (Algebra.adjoin (FractionRing (MvPolynomial J F)) (Set.univ : Set K)) K := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin (FractionRing (MvPolynomial J F)) (Set.univ : Set K) :=
      Algebra.subset_adjoin (Set.mem_univ _)
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin (FractionRing (MvPolynomial J F)) (Set.univ : Set K))
  obtain ⟨s,_,hs⟩ := exists_isTranscendenceBasis_subset (R := FractionRing (MvPolynomial J F)) (Set.univ : Set K)
  have : Algebra.IsAlgebraic
      (IntermediateField.adjoin (FractionRing (MvPolynomial J F)) (Set.range ((↑) : s → K))) K := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mpr
    apply (isAlgebraic_iff_exists_isTranscendenceBasis_subset (R := FractionRing (MvPolynomial J F))
      (s := Set.range ((↑) : s → K))).mpr
    exact ⟨s, fun x hx => ⟨⟨x,hx⟩,rfl⟩, hs⟩
  have : Algebra.FormallySmooth (FractionRing (MvPolynomial J F)) K :=
    .of_algebraicIndependent_of_isSeparable hs.1
  letI : Algebra.FormallySmooth (MvPolynomial J F) (FractionRing (MvPolynomial J F)) :=
    .of_isLocalization (nonZeroDivisors (MvPolynomial J F))
  exact Algebra.FormallySmooth.comp (MvPolynomial J F) (FractionRing (MvPolynomial J F)) K

/-- Lift the identity through dual numbers with the specified first-order
displacement of each independent coordinate. -/
theorem tower1615Derivation [CharZero F] 
    {t : J → K} (ht : AlgebraicIndependent F t) (v : J → K) :
    ∃ D : Derivation F K K, ∀ i, D (t i) = v i := by
  let a : (MvPolynomial J F) →ₐ[F] K := aeval t
  let z : J → TrivSqZeroExt K K := fun i => ⟨t i,v i⟩
  let b : (MvPolynomial J F) →ₐ[F] TrivSqZeroExt K K := aeval z
  letI : Algebra (MvPolynomial J F) K := a.toRingHom.toAlgebra
  letI : IsScalarTower F (MvPolynomial J F) K := IsScalarTower.of_algebraMap_eq fun x =>
    (a.commutes x).symm
  letI : Algebra.FormallySmooth (MvPolynomial J F) K :=
    tower1615Smooth (F := F) (K := K) (algebraicIndependent_iff_injective_aeval.mp ht)
  letI : Algebra (MvPolynomial J F) (TrivSqZeroExt K K) := b.toRingHom.toAlgebra
  have e : (fstHom F K K).comp b = a := by
    ext i
    change (b (X i)).fst = a (X i)
    unfold a b
    rw [aeval_X,aeval_X]
    rfl
  let p : TrivSqZeroExt K K →ₐ[(MvPolynomial J F)] K :=
    { (fstHom F K K).toRingHom with
      commutes' := fun q => DFunLike.congr_fun e q }
  have hp : Function.Surjective p := fun x => ⟨⟨x,0⟩,rfl⟩
  have hnil : IsNilpotent (RingHom.ker p.toRingHom) := ⟨2,kerIdeal_sq K K⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (MvPolynomial J F) K) p hp hnil
  have hs (x : K) : (s x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (MvPolynomial J F) K) p hp hnil x
  have hab (q : (MvPolynomial J F)) : s (a q) = b q := s.commutes q
  have hc (c : F) : s (algebraMap F K c) = algebraMap F (TrivSqZeroExt K K) c := by
    rw [← a.commutes,hab,b.commutes]
  let L : K →ₗ[F] K :=
    { toFun := fun x => (s x).snd
      map_add' := by intro x y; rw [map_add,snd_add]
      map_smul' := by
        intro c x
        change (s (c • x)).snd = c • (s x).snd
        rw [Algebra.smul_def,map_mul,hc,← Algebra.smul_def,snd_smul] }
  have hL (x y : K) : L (x*y) = x • L y + y • L x := by
    change (s (x*y)).snd = x * (s y).snd + y * (s x).snd
    rw [map_mul,snd_mul,hs,hs]
    change x * (s y).snd + (s x).snd * y = _
    rw [mul_comm (s x).snd]
  refine ⟨Derivation.mk' L hL,?_⟩
  intro i
  change (s (t i)).snd = v i
  have h := hab (X i)
  simp only [a,b,aeval_X] at h
  rw [h]
  rfl


end
#print axioms tower1615Derivation
end Q484.Curve

