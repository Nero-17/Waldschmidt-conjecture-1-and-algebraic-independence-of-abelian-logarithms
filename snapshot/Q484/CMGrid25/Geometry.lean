import Q484.Signed.CMCharacter
import Q484.Signed.CMDescent
import Q484.Signed.CMPhysicalIndependent

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmGridGeometryPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 3000000 in
theorem cm_scaled_characters {I : Type} [Fintype I] {ι : I → Type}
    [∀ i, Fintype (ι i)]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    {C G : Type*} [Field C] [CharZero C] [Group G]
    (σ : C ≃ₐ[ℚ] C) (hinv : Function.Involutive σ)
    (fixed : ∀ a : C, σ a = a → ∃ b : ℚ, algebraMap ℚ C b = a)
    (z : C) (hz : z ≠ 0) (hs : σ z = -z)
    (χ : I → G →* C)
    (H : I → I → Type*) [∀ i j, AddCommGroup (H i j)] [∀ i j, Module C (H i j)]
    (t : ∀ i j, H i j →+ H i j) (ht : ∀ i j, Function.Involutive (t i j))
    (semi : ∀ i j (a : C) (x : H i j), t i j (a • x) = σ a • t i j x)
    (comp : ∀ i j, χ i = χ j → ∃ x : H i j, x ≠ 0)
    (sep : ∀ i j, i ≠ j → ∀ x : H i j, t i j x = x → x = 0)
    {U : I → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    [∀ i, Module C (U i)] [∀ i, IsScalarTower ℚ C (U i)]
    (τ : ∀ i, U i →+ U i) (hτ : ∀ i (a : C) (x : U i), τ i (a • x) = σ a • τ i x)
    (u : ∀ i, ι i → U i) (hu : ∀ i j, τ i (u i j) = u i j)
    (basis : ∀ i, LinearIndependent ℚ (u i))
    [Module C (TensorProduct ℤ ℚ E'.toAffine.Point)]
    [IsScalarTower ℚ C (TensorProduct ℤ ℚ E'.toAffine.Point)]
    (f : ∀ i, U i →ₗ[C] TensorProduct ℤ ℚ E'.toAffine.Point)
    (hf : ∀ i, Function.Injective (f i))
    (ρ : G → Module.End C (TensorProduct ℤ ℚ E'.toAffine.Point))
    (eigen : ∀ g i j, ρ g (f i (u i j)) = χ i g • f i (u i j))
    (image : ∀ i j, f i (u i j) = rationalTensor E'.toAffine.Point
      ((D i).isog.φ (bernardiShortPoint (W i) (D i).hW K (v i j)))) :
    ∀ m : ℕ, 0 < m → LinearIndependent C (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2)))) := by
  have distinct := cmCharacterInjective χ H σ.toRingEquiv z hz hs t ht semi comp sep
  have joint := cm_character_union σ hinv fixed τ hτ u hu basis f hf χ distinct ρ eigen
  intro m hm
  let physical : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point →+ E'.toAffine.Point :=
    fun i => (D i).isog.φ.comp
      { toFun := bernardiShortPoint (W i) (D i).hW K
        map_zero' := rfl
        map_add' := bernardi_short_add (W i) (D i).hW K }
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  change ∑ j : Σ i, ι i, c j • rationalTensor E'.toAffine.Point
    (physical j.1 (m • v j.1 j.2)) = 0 at hc
  have eq : ∀ j : Σ i, ι i, rationalTensor E'.toAffine.Point
      (physical j.1 (v j.1 j.2)) = f j.1 (u j.1 j.2) :=
    fun j => (image j.1 j.2).symm
  simp only [map_nsmul, eq] at hc
  refine Fintype.linearIndependent_iff.mp joint c ?_ a
  have hr : (m : ℚ) • (∑ j : Σ i, ι i, c j • f j.1 (u j.1 j.2)) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro j _
    exact smul_comm m (c j) (f j.1 (u j.1 j.2))
  exact (smul_eq_zero.mp hr).resolve_left (by exact_mod_cast hm.ne')

end Q484.Signed

