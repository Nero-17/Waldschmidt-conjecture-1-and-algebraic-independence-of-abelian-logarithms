import Q484.Division.Level
import Q484.Division.Growth

namespace Q484.JointCrystal
open Q484.Division
noncomputable section
set_option maxHeartbeats 1500000
variable (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]

def manyPairRootField (N : ℕ) : IntermediateField K Ω :=
  IntermediateField.fixedField (divStabilizer K Ω (max N 1) (0 : Ω))

private theorem rootFix (N : ℕ) [NeZero N] (g : Ω ≃ₐ[K] Ω)
    (h : ∀ z : Ω, z ^ N = 1 → g z = z) :
    g ∈ divStabilizer K Ω N (0 : Ω) := by
  refine mem_divStabilizer.mpr ⟨?_,smul_zero _,h⟩
  intro z hz
  rw [nsmul_eq_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N)),smul_zero]

private theorem rootFinite (N : ℕ) :
    FiniteDimensional K (manyPairRootField K Ω N) ∧ Normal K (manyPairRootField K Ω N) := by
  classical
  let n := max N 1
  haveI : NeZero n := ⟨by unfold n; omega⟩
  obtain ⟨ζ,hζ⟩ := division_primitive_root Ω n
  let D := IntermediateField.adjoin K (↑({ζ} : Finset Ω) : Set Ω)
  letI : FiniteDimensional K D := IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  letI : (divStabilizer K Ω n (0:Ω)).Normal :=
    divStabilizer_normal (fun _ => by simp)
  have hd : D.fixingSubgroup ≤ divStabilizer K Ω n (0 : Ω) := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    exact rootFix K Ω n g (division_fix_roots hζ g
      (hg ζ (IntermediateField.subset_adjoin K _ (by simp))))
  obtain ⟨hf,hn,_⟩ := fixedField_of_contains _ D hd
  exact ⟨hf,hn⟩

instance manyPairRootFinite (N : ℕ) : FiniteDimensional K (manyPairRootField K Ω N) :=
  (rootFinite K Ω N).1

instance manyPairRootGalois (N : ℕ) : IsGalois K (manyPairRootField K Ω N) := by
  haveI : Normal K (manyPairRootField K Ω N) := (rootFinite K Ω N).2
  constructor <;> infer_instance

instance manyPairRootNumber (N : ℕ) : NumberField (manyPairRootField K Ω N) := by
  haveI : FiniteDimensional ℚ (manyPairRootField K Ω N) := Module.Finite.trans K _
  constructor <;> infer_instance

theorem manyPairRootMem (N : ℕ) [NeZero N] (z : Ω) (hz : z^N = 1) :
    z ∈ manyPairRootField K Ω N := by
  unfold manyPairRootField
  rw [max_eq_left (NeZero.pos N),IntermediateField.mem_fixedField_iff]
  exact fun g hg => (mem_divStabilizer.mp hg).2.2 z hz

theorem manyPairRootCost (N : ℕ) [NeZero N] (S : Finset ℕ) :
    Module.finrank K (manyPairRootField K Ω N) ≤ N^1 ∧
    unramifiedOutside K (manyPairRootField K Ω N) (S ∪ N.primeFactors) := by
  let D := manyPairRootField K Ω N
  have hd : D = IntermediateField.fixedField (divStabilizer K Ω N (0 : Ω)) := by
    unfold D manyPairRootField
    rw [max_eq_left (NeZero.pos N)]
  constructor
  · obtain ⟨ζ,hζ⟩ := division_primitive_root Ω N
    have ex (g : Ω ≃ₐ[K] Ω) : ∃ j : Fin N, ζ^j.val = g ζ := by
      obtain ⟨j,hj,he⟩ := hζ.eq_pow_of_pow_eq_one
        (show (g ζ)^N = 1 by rw [← map_pow,hζ.pow_eq_one,map_one])
      exact ⟨⟨j,hj⟩,he⟩
    choose f hf using ex
    rw [pow_one]
    refine le_trans (finrank_le_card_of_fixedField_encoder D _ hd.le f ?_) (Nat.card_fin N).le
    intro g h eq
    apply rootFix K Ω N
    apply division_fix_roots hζ
    change h.symm (g ζ) = ζ
    rw [← hf g,eq,hf h,AlgEquiv.symm_apply_apply]
  · apply unramifiedOutside_of_inertia
    intro q hq hqS v hv hvq w hw hwv σ hσ y
    have hnq : q ∉ N.primeFactors := fun h => hqS (Finset.mem_union_right _ h)
    have hz := inertia_fix_nth_roots w (natCast_notMem_above (NeZero.pos N) hq hnq v hvq w hwv) σ hσ
    have hg : σ.liftNormal Ω ∈ divStabilizer K Ω N (0 : Ω) := by
      apply rootFix K Ω N
      intro z h
      let a : D := ⟨z,manyPairRootMem K Ω N z h⟩
      have ha : a ^ N = 1 := by
        apply (algebraMap D Ω).injective
        rw [map_pow,map_one]
        exact h
      change σ.liftNormal Ω (algebraMap D Ω a) = algebraMap D Ω a
      rw [AlgEquiv.liftNormal_commutes,hz a ha]
    apply (algebraMap D Ω).injective
    rw [← AlgEquiv.liftNormal_commutes]
    exact (IntermediateField.mem_fixedField_iff _ (y : Ω)).mp (hd.le y.property) _ hg

theorem manyPairRootStandard [Algebra Ω ℂ] (N : ℕ) [NeZero N]
    (M : IntermediateField K Ω) (hDM : manyPairRootField K Ω N ≤ M) :
    ∃ ζ : M, ζ^N = 1 ∧ algebraMap Ω ℂ ζ.val = Complex.exp (2 * Real.pi * Complex.I / N) := by
  obtain ⟨a,ha⟩ := division_primitive_root Ω N
  have hs := ha.map_of_injective (algebraMap Ω ℂ).injective
  obtain ⟨j,_,hj⟩ := hs.eq_pow_of_pow_eq_one (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one
  have hn : (a ^ j) ^ N = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ha.pow_eq_one, one_pow]
  exact ⟨⟨a^j,hDM (manyPairRootMem K Ω N _ hn)⟩,Subtype.ext hn,(map_pow (algebraMap Ω ℂ) a j).trans hj⟩

#print axioms manyPairRootCost
#print axioms manyPairRootStandard
end
end Q484.JointCrystal

