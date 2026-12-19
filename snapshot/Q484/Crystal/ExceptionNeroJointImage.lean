import Q484.Crystal.ExceptionNeroJointRows
import Q484.Crystal.ExceptionNeroPhysicalConcrete
import Q484.Crystal.ExceptionNeroFreeForward

namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype Ω]

open Classical in
theorem exceptionNeroJointImage (w : K) (hw : w^2 = -3) :
    ∃ R U : Fin 4 → Fin 5 → K,
    ∀ (S : Submodule K ((I → NeroSL K) → K))
      (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
      (n d M : I → ℕ) (t k : Ω → I → ℕ)
      (_ : ∀ i, 4 ∣ n i) (_ : ∀ i, 4*d i ≤ n i)
      (_ : ∀ ω i, t ω i ≤ d i) (_ : ∀ i, M i = n i-d i)
      (_ : ∀ ω i, Even (t ω i)) (_ : ∀ ω i, k ω i ≤ t ω i)
      (_ : ∀ A F, F ∈ S → neroRightTranslate A F ∈ S),
    neroJointRows ℓ c n M t k w R U ⊆ S ↔
      ∀ G ∈ neroEvenProducts K M, neroPolarFunction t k ℓ c * G ∈ S := by
  obtain ⟨R,U,hr,hu,forward⟩ := exceptionNeroPhysicalConcrete (I:=I) (Ω:=Ω) w hw
  refine ⟨R,U,?_⟩
  intro S ℓ c n d M t k hn hb ht hM et hk stable
  refine ⟨exceptionNeroJointRows S ℓ c n d M t k hn hb ht hM et hk w hw R U hr hu, ?_⟩
  rintro mult _ ⟨d₀,k₀,⟨ω₀,ht₀,hk₀⟩,m,hm,em,f,hf,rfl⟩
  simp only [neroFreeTerms, Set.mem_ofPred_eq] at hf
  choose l len even slots par cost D v a C sel W b b' hF using hf
  let J := fun i => min (d₀ i) ((d₀ i+M i-l i)/2)
  let e := fun i => l i-4*(d₀ i-J i)
  let P := neroConcreteNormalize (neroConcreteP w)
  let Q := neroConcreteNormalize (neroConcreteQ w)
  have top (ω : Ω) (i : I) : t ω i ≤ n i := by
    have := ht ω i
    have := hb i
    omega
  have hd : ∀ i, d₀ i ≤ n i := by rw [← ht₀]; exact top ω₀
  have hk' : ∀ i, k₀ i ≤ d₀ i := by rw [← ht₀,← hk₀]; exact hk ω₀
  have hj : ∀ i, J i ≤ d₀ i := fun i => min_le_left _ _
  have bound (i : I) : 3*(d₀ i-J i)+e i+J i ≤ M i ∧ Even (3*(d₀ i-J i)+e i+J i) := by
    have cc : 3*(d₀ i-J i)+J i+e i ≤ M i := cost i
    have ht' : Even (d₀ i) := by rw [← ht₀]; exact et ω₀ i
    have he : Even (e i) := par i
    obtain ⟨z,hz⟩ := ht'
    obtain ⟨y,hy⟩ := he
    have := hj i
    exact ⟨by omega,⟨(d₀ i-J i)+z+y,by omega⟩⟩
  let F := fun g : I → NeroSL K => ∑ ω, (if t ω = d₀ ∧ k ω = k₀ then c ω else 0) *
    ∏ i, ∏ j, ℓ ω i (neroPhysicalH P Q R U (D i) (v i) (a i) (g i) j)
  have mem := exceptionNeroFreeForward (m:=e) S F par (fun _ => P) (fun _ => Q) C sel W b b'
    (fun w' ρ => forward S M n t k top hk ℓ c stable mult d₀ J l k₀ hj hd hk' D v a w' ρ bound)
  change _ ∈ S
  convert mem using 1
  funext g
  change (∑ ω, (if t ω = d₀ ∧ k ω = k₀ then c ω else 0) * (∏ i, f i) (ω,g)) = _
  simp only [Finset.prod_apply, hF, Finset.prod_mul_distrib,F,P,Q,e,J,Finset.sum_mul,mul_assoc]

#print axioms exceptionNeroJointImage
end Q484.Crystal
