import Q484.Crystal.ExceptionNeroActiveAll
namespace Q484.Crystal
noncomputable section
variable {I Ω : Type}

theorem exceptionNeroFreeAll (i : I) (ℓ : Ω → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (n t M m : ℕ) (bound : t+m ≤ n)
    (p q : Fin 4 → ℂ × ℂ) (R U : Fin 4 → Fin 5 → ℂ)
    (f : Ω × (I → NeroSL ℂ) → ℂ)
    (hf : f ∈ neroFreeTerms (fun x => ℓ x.1) (fun x => x.2 i) n t M m p q R U) :
    ∃ h k e b : ℕ, (e=0 ∨ e=2) ∧ 4*h+4*k+e+2*b=n ∧
    let size := neroActiveSize (h:=h) (k:=k) e
    ∃ (i₀ : Fin 4) (A : Ω → ℂ) (φ : Ω → ∀ j, ((Fin (size j) → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
      (u : ∀ j, Fin (size j) → Fin 2 → ℂ),
    (∀ ω j, φ ω j ∈ neroModeSpace p q (neroActiveTag e i₀ j)) ∧
    (∀ ω g, f (ω,g) = A ω * ∏ j, φ ω j
      (fun r => ∏ l, (g i).val.mulVec (u j l) (r l))) ∧
    ∀ (x : ∀ j, Fin (size j) → Fin 2 → ℂ),
      (fun z : Ω × (I → NeroSL ℂ) => A z.1 * ∏ j, φ z.1 j
        (fun r => ∏ l, (z.2 i).val.mulVec (x j l) (r l))) ∈
          neroFreeTerms (fun x => ℓ x.1) (fun x => x.2 i) n t M m p q R U := by
  obtain ⟨l,len,even,slots,par,cost,D,v,a,C,s,V,y,z,rfl⟩ := hf
  let J := min t ((t+M-l)/2)
  let E := l-4*(t-J)
  obtain ⟨b,hb⟩ := even
  have h₁ : 4*(t-J) ≤ l := slots
  have h₂ : Even E := par
  obtain ⟨r,hr⟩ := h₂
  have small : E%4=0 ∨ E%4=2 := by omega
  obtain ⟨φ,u,hφ,hu,all⟩ := exceptionNeroActiveAll p q R U D v a ℓ C (E%4) small s V y z
  refine ⟨t-J,E/4,E%4,b,small,by omega,neroQuadraticIndex s,fun ω => ∏ j, ℓ ω (Pi.single (a j) 1),φ,u,hφ,?_,?_⟩
  exact fun ω g => hu ω (g i)
  intro x
  obtain ⟨v₁,V₁,b₁,b₂,eq⟩ := all x
  refine ⟨l,len,⟨b,hb⟩,slots,par,cost,D,v₁,a,C,s,V₁,b₁,b₂,?_⟩
  exact funext fun z => (eq z.1 (z.2 i)).symm

#print axioms exceptionNeroFreeAll
end
end Q484.Crystal


