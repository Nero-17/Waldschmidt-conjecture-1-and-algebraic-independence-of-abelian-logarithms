import Q484.Crystal.ExceptionNeroGridInitial

namespace Q484.Crystal

variable {I J H C E : Type} [Fintype I] [Finite C] [Field E] [NumberField E]
  [Algebra E ℂ]

/-- Test the whole ordered-word space at once.  The rational equations of
the common orbit kernel also give equations over the initial number field. -/
theorem exceptionNeroOrbitRows
    (ι : (I → E) →ₗ[E] (I → ℂ)) (hi : ∀ v i, ι v i = algebraMap E ℂ (v i))
    (P : Submodule ℂ (I → ℂ)) (h : I → ℂ)
    (initial : ∀ W : Submodule ℂ (I → ℂ), exceptionNeroReadoutRows ι W →
      h ∈ W → P ≤ W)
    (ρ : C → Module.End ℂ (I → ℂ))
    (mat : C → I → I → ℚ)
    (act : ∀ a x i, ρ a x i = ∑ j, (mat a i j : ℂ) * x j)
    (identity : (LinearMap.id : Module.End ℂ (I → ℂ)) ∈
      Submodule.span ℂ (Set.range ρ))
    (products : ∀ a b, (ρ a).comp (ρ b) ∈ Submodule.span ℂ (Set.range ρ))
    (generate : ∀ W : Submodule ℂ (I → ℂ),
      (∃ r : C → I → ℚ, ∀ x, x ∈ W ↔ ∀ a, ∑ i, (r a i : ℂ) * x i = 0) →
      P ≤ W → (∀ a x, x ∈ W → ρ a x ∈ W) → W = ⊤) :
    LinearIndependent ℚ (fun i a => ρ a h i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro b hb i
  let r : (I → ℂ) →ₗ[ℂ] ℂ := ∑ j, (b j : ℂ) • LinearMap.proj j
  have eval (x : I → ℂ) : r x = ∑ j, (b j : ℂ) * x j := by
    simp [r,LinearMap.sum_apply]
  let W := ⨅ a, LinearMap.ker (r.comp (ρ a))
  have mem (x : I → ℂ) : x ∈ W ↔ ∀ a, r (ρ a x) = 0 := by
    simp only [W,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have hh : h ∈ W := by
    apply (mem _).mpr
    intro a
    rw [eval]
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Rat.smul_def] using congrFun hb a
  let q : C → I → ℚ := fun a j => ∑ k, b k * mat a k j
  have rows (x : I → ℂ) : x ∈ W ↔ ∀ a, ∑ j, (q a j : ℂ) * x j = 0 := by
    rw [mem]
    apply forall_congr'
    intro a
    rw [eval]
    simp only [act,q,Rat.cast_sum,Rat.cast_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  have ground : exceptionNeroReadoutRows ι W := by
    refine ⟨C,fun a => ∑ j, (q a j : ℂ) • LinearMap.proj j,
      fun a => ∑ j, (q a j : E) • LinearMap.proj j,?_,?_⟩
    · intro x
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
        smul_eq_mul] using rows x
    · intro a v
      simp [LinearMap.sum_apply,hi]
  have kill (x : I → ℂ) (hx : x ∈ W) (A : Module.End ℂ (I → ℂ))
      (ha : A ∈ Submodule.span ℂ (Set.range ρ)) : r (A x) = 0 := by
    induction ha using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨a,rfl⟩ := hA
      exact (mem x).mp hx a
    | zero => simp
    | add A B _ _ hA hB => simp [hA,hB]
    | smul a A _ hA => simp [hA]
  have top : W = ⊤ := by
    refine generate W ⟨q,rows⟩ (initial W ground hh) ?_
    intro a x hx
    exact (mem _).mpr fun c => kill x hx _ (products c a)
  have hz := kill (Pi.single i 1) (by rw [top]; simp) _ identity
  rw [LinearMap.id_apply,eval] at hz
  have hbi : (b i : ℂ) = 0 := by simpa [Pi.single_apply] using hz
  exact_mod_cast hbi

theorem exceptionNeroGridOrbitRows [Fintype J]
    (ι : (I → E) →ₗ[E] (I → ℂ)) (κ : (J → E) →ₗ[E] (J → ℂ))
    (hi : ∀ v i, ι v i = algebraMap E ℂ (v i))
    (hk : ∀ v j, κ v j = algebraMap E ℂ (v j))
    (T : (I → ℂ) →ₗ[ℂ] (H → ℂ)) (t : (I → E) →ₗ[E] (H → E))
    (B : (J → ℂ) →ₗ[ℂ] (H → ℂ)) (b : (J → E) →ₗ[E] (H → E))
    (ht : ∀ v h, T (ι v) h = algebraMap E ℂ (t v h))
    (hb : ∀ v h, B (κ v) h = algebraMap E ℂ (b v h))
    (lift : LinearMap.range B ≤ LinearMap.range T) (y : J → ℂ) (hne : B y ≠ 0)
    (ρ : C → Module.End ℂ (I → ℂ)) (mat : C → I → I → ℚ)
    (act : ∀ a x i, ρ a x i = ∑ j, (mat a i j : ℂ) * x j)
    (identity : (LinearMap.id : Module.End ℂ (I → ℂ)) ∈
      Submodule.span ℂ (Set.range ρ))
    (products : ∀ a b, (ρ a).comp (ρ b) ∈ Submodule.span ℂ (Set.range ρ))
    (generate : ∀ W : Submodule ℂ (I → ℂ),
      (∃ r : C → I → ℚ, ∀ x, x ∈ W ↔ ∀ a, ∑ i, (r a i : ℂ) * x i = 0) →
      (LinearMap.range B).comap T ≤ W → (∀ a x, x ∈ W → ρ a x ∈ W) → W = ⊤) :
    ∃ h : I → ℂ, (∀ i, IsAlgebraic ℚ (h i)) ∧ T h ∈ LinearMap.range B ∧ T h ≠ 0 ∧
      LinearIndependent ℚ (fun i a => ρ a h i) := by
  obtain ⟨h,ha,hm,hn,initial⟩ := exceptionNeroGridInitial ι κ hi hk T t B b ht hb lift y hne
  exact ⟨h,ha,hm,hn,exceptionNeroOrbitRows ι hi _ h initial ρ mat act identity products generate⟩

#print axioms exceptionNeroOrbitRows
#print axioms exceptionNeroGridOrbitRows
end Q484.Crystal
