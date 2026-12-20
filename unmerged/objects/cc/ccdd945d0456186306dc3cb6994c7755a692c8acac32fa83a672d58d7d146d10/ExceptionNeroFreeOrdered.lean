import Q484.Crystal.ExceptionNeroOrderedActive
namespace Q484.Crystal
noncomputable section
variable {I Ω : Type}

theorem exceptionNeroFreeOrdered (i : I) (ℓ : Ω → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (n t M m : ℕ) (bound : t+m ≤ n)
    (p q : Fin 4 → ℂ × ℂ) (R U : Fin 4 → Fin 5 → ℂ)
    (f : Ω × (I → NeroSL ℂ) → ℂ)
    (hf : f ∈ neroFreeTerms (fun x => ℓ x.1) (fun x => x.2 i) n t M m p q R U) :
    ∃ h k e b : ℕ, (e=0 ∨ e=2) ∧ 4*h+4*k+e+2*b=n ∧
    let size := neroActiveSize (h:=h) (k:=k) e
    ∃ (A : Ω → ℂ) (φ : Ω → ∀ j, ((Fin (size j) → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
      (u : ∀ j, Fin (size j) → Fin 2 → ℂ),
    ∀ ω g, f (ω,g) = A ω * ∏ j, φ ω j
      (fun r => ∏ l, (g i).val.mulVec (u j l) (r l)) := by
  obtain ⟨l,len,even,slots,par,_,D,v,a,C,s,V,y,z,rfl⟩ := hf
  let J := min t ((t+M-l)/2)
  let E := l-4*(t-J)
  obtain ⟨b,hb⟩ := even
  have h₁ : 4*(t-J) ≤ l := slots
  have h₂ : Even E := par
  obtain ⟨r,hr⟩ := h₂
  have small : E%4=0 ∨ E%4=2 := by omega
  obtain ⟨φ,u,hu⟩ := exceptionNeroOrderedActive p q R U D v a ℓ C (E%4) small s V y z
  refine ⟨t-J,E/4,E%4,b,small,by omega,fun ω => ∏ j, ℓ ω (Pi.single (a j) 1),φ,u,?_⟩
  exact fun ω g => hu ω (g i)

#print axioms exceptionNeroFreeOrdered
end
end Q484.Crystal
