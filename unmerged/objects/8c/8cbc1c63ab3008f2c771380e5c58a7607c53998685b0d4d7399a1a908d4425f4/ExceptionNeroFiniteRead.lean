import Q484.Crystal.ExceptionNeroAllRead
import Q484.Crystal.ExceptionNeroPortSpan
namespace Q484.Crystal
open Finset

theorem exceptionNeroFiniteRead {I R : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {N : ℕ} (d : ℕ) (hd : 8 ≤ d) (nodes : I × Fin 5 → Fin (4*d+1) ↪ ℂ)
    (port : R → Fin N → I) (φ : R → ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (bound : ∀ r i, (univ.filter (fun j => port r j = i)).card ≤ 4*d)
    (w : R → I → Fin (4*d) → Fin 4) (π : R → I → Fin 4 → Bool)
    (hw : ∀ r i, (univ.filter (fun j => π r i (w r i j) = true)).card = 2*d) :
    ∃ (n : ℕ) (row : Fin n → R) (σ : Fin 2 × Fin n → I → Equiv.Perm (Fin (4*d))),
      Function.Injective (fun t i => w (row t.2) i ∘ σ t i) ∧
      LinearMap.range (neroOrderedRead (port ∘ row) (φ ∘ row)) =
        Submodule.span ℂ (Set.range (neroAllRead port φ)) := by
  let T : ((I → NeroSL ℂ) → ℂ) →ₗ[ℂ] ((I × Fin 5 → Fin (4*d+1)) → ℂ) :=
    LinearMap.pi fun b => LinearMap.proj (neroGridShears (fun k => nodes k (b k)))
  obtain ⟨n,row,σ,inj,span⟩ := exceptionNeroOrderedGrid d hd
    (fun r v => T (neroAllRead port φ (r,v))) w π hw
  refine ⟨n,row,σ,inj,?_⟩
  rw [exceptionNeroAllRead]
  refine exceptionNeroSpanLift T (neroAllRead port φ) (neroAllRead (port ∘ row) (φ ∘ row))
    (fun p => ⟨(row p.1,p.2),rfl⟩) ?_ span
  intro x hx hz
  exact exceptionNeroPortSpan d nodes port φ bound x hx (fun b => congrFun hz b)

#print axioms exceptionNeroFiniteRead
end Q484.Crystal
