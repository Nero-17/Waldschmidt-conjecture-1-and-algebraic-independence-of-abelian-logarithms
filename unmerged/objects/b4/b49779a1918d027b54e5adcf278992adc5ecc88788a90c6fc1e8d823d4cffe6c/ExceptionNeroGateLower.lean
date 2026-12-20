import Q484.Crystal.ExceptionNeroGateReverse
import Q484.Crystal.ExceptionNeroGateDescend
namespace Q484.Crystal
open scoped Classical
variable {L I H J Ω : Type} [Field L] [Algebra L ℂ] [Fintype I] [DecidableEq I] [Fintype Ω]

theorem exceptionNeroGateLower (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (g : H → I → NeroSL ℂ) (V : J → H → L)
    (rows : ∀ R U : Fin 4 → Fin 5 → ℂ,
      neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆
        neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c) →
      ∀ Z ∈ neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U,
      ∀ A, (fun h => neroRightTranslate A Z (g h)) ∈
        Submodule.span ℂ (Set.range fun j h => algebraMap L ℂ (V j h)))
    (G : (I → NeroSL ℂ) → ℂ) (hG : G ∈ neroEvenProducts ℂ (fun i => 3*d i))
    (x : H → L) (hx : ∀ h, algebraMap L ℂ (x h) = neroPolarFunction t k ℓ c (g h) * G (g h)) :
    x ∈ Submodule.span L (Set.range V) := by
  obtain ⟨R,U,hr,expand⟩ := exceptionNeroGateReverse w hw ℓ c d t k ht et hk
  obtain ⟨n,b,A,Z,hZ,eq⟩ := expand G hG
  apply exceptionNeroGateDescend (K := ℂ) V
  have he : (fun h => algebraMap L ℂ (x h)) =
      ∑ j, b j • (fun h => neroRightTranslate (A j) (Z j) (g h)) := by
    funext h
    rw [hx]
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply] using (congrFun eq (g h)).symm
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (rows R U hr (Z j) (hZ j) (A j))

#print axioms exceptionNeroGateLower
end Q484.Crystal
