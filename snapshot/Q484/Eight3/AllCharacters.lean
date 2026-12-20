import Q484.Eight3.ActualCharacters
import Q484.Signed.CMDescent
import Q484.Signed.CMPhysicalIndependent

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical

local instance cmAllCharactersPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 3000000 in
theorem cm_all_characters {I : Type} {ι : I → Type}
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
    LinearIndependent ℚ (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2)))) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc a ha
  let b := s.image Sigma.fst
  let embed : ↥s → Σ i : ↥b, ι i.val := fun x =>
    ⟨⟨x.val.1,Finset.mem_image_of_mem Sigma.fst x.property⟩,x.val.2⟩
  have inj : Function.Injective embed := by
    intro x y e
    exact Subtype.ext (congrArg (fun z : Σ i : ↥b, ι i.val => (⟨z.1.val,z.2⟩ : Σ i, ι i)) e)
  have li := cm_actual_characters (I := ↥b) (ι := fun i => ι i.val)
    (fun i => W i.val) p K F E' (fun i => D i.val) (fun i => v i.val)
    σ hinv fixed z hz hs (fun i => χ i.val) (fun i j => H i.val j.val)
    (fun i j => t i.val j.val) (fun i j => ht i.val j.val)
    (fun i j => semi i.val j.val) (fun i j => comp i.val j.val)
    (fun i j h => sep i.val j.val (fun e => h (Subtype.ext e)))
    (U := fun i => U i.val) (fun i => τ i.val) (fun i => hτ i.val)
    (fun i => u i.val) (fun i => hu i.val) (fun i => basis i.val)
    (fun i => f i.val) (fun i => hf i.val) ρ (fun g i => eigen g i.val)
    (fun i => image i.val)
  refine Fintype.linearIndependent_iff.mp (li.comp embed inj) (fun j => c j.val) ?_ ⟨a,ha⟩
  rw [← Finset.sum_attach] at hc
  exact hc

end Q484.Signed

