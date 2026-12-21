import Q484.Crystal.ExceptionNeroGateSpan

namespace Q484.Crystal
variable {K I : Type} [Field K] [Fintype I]

noncomputable def neroMateSL (bar : K ≃+* K) (g : NeroSL K) : NeroSL K :=
  ⟨(!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) K) * g.val.map bar, by
    rw [Matrix.det_mul]
    have h := congrArg bar g.property
    simp [Matrix.det_fin_two] at h ⊢
    exact h⟩

private theorem mateSpan {X : Type} (bar : K ≃+* K) (k : X → X)
    (S : Set (X → K)) (step : ∀ f ∈ S, (fun x => bar (f (k x))) ∈ S)
    (f : X → K) (hf : f ∈ Submodule.span K S) :
    (fun x => bar (f (k x))) ∈ Submodule.span K S := by
  induction hf using Submodule.span_induction with
  | mem u hu => exact Submodule.subset_span (step u hu)
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, map_add]
    exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (bar c) hu

private theorem mateWord (bar : K ≃+* K) (hb : ∀ x, bar (bar x) = x)
    (n : ℕ) (f : NeroSL K → K)
    (hf : f ∈ exceptionFourWords (neroDropLinear K) {1} n) :
    (fun g => bar (f (neroMateSL bar g))) ∈ exceptionFourWords (neroDropLinear K) {1} n := by
  induction n generalizing f with
  | zero =>
    change f ∈ ({1} : Set (NeroSL K → K)) at hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    simp [exceptionFourWords, Pi.one_def]
  | succ n ih =>
    obtain ⟨u,⟨v,j,rfl⟩,w,hw,rfl⟩ := hf
    fin_cases j
    · refine ⟨_,⟨bar ∘ v,1,rfl⟩,_,ih w hw,?_⟩
      funext g
      simp [neroMateSL, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two,hb]
    · refine ⟨_,⟨fun i => -bar (v i),0,rfl⟩,_,ih w hw,?_⟩
      funext g
      simp [neroMateSL, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two,hb]
      <;> ring <;> exact Or.inl trivial

theorem exceptionNeroEvenProductsMate (bar : K ≃+* K) (hb : ∀ x, bar (bar x) = x)
    (M : I → ℕ) (f : (I → NeroSL K) → K) (hf : f ∈ neroEvenProducts K M) :
    (fun g => bar (f (fun i => neroMateSL bar (g i)))) ∈ neroEvenProducts K M := by
  refine mateSpan bar (fun g i => neroMateSL bar (g i)) _ ?_ f hf
  rintro _ ⟨n,P,hP,rfl⟩
  refine ⟨n,fun i g => bar (P i (neroMateSL bar g)),fun i =>
    ⟨(hP i).1,(hP i).2.1,mateSpan bar (neroMateSL bar) _ (mateWord bar hb (n i))
      (P i) (hP i).2.2⟩,?_⟩
  funext g
  rw [map_prod]

theorem exceptionNeroGateMate (bar : K ≃+* K) (hb : ∀ x, bar (bar x) = x)
    (M : I → ℕ) (F : (I → NeroSL K) → K)
    (fixed : ∀ g, bar (F (fun i => neroMateSL bar (g i))) = F g)
    (f : (I → NeroSL K) → K) (hf : f ∈ neroGateSpan M F) :
    (fun g => bar (f (fun i => neroMateSL bar (g i)))) ∈ neroGateSpan M F := by
  refine mateSpan bar (fun g i => neroMateSL bar (g i)) _ ?_ f hf
  rintro _ ⟨A,G,hG,rfl⟩
  let C : I → NeroSL K := fun i => ⟨(A i).val.map bar, by
    have h := congrArg bar (A i).property
    simpa [Matrix.det_fin_two] using h⟩
  refine ⟨C,_,exceptionNeroEvenProductsMate bar hb M G hG,?_⟩
  funext g
  let y : I → NeroSL K := fun i => ⟨(g i).val * (C i).val, by
    rw [Matrix.det_mul,(g i).property,(C i).property,one_mul]⟩
  have eq : (fun i => (⟨(neroMateSL bar (g i)).val * (A i).val, by
      rw [Matrix.det_mul,(neroMateSL bar (g i)).property,(A i).property,one_mul]⟩ : NeroSL K)) =
      fun i => neroMateSL bar (y i) := by
    funext i
    apply Subtype.ext
    simp only [neroMateSL,y,C,Matrix.mul_assoc]
    congr 1
    ext a b
    simp [Matrix.mul_apply,Fin.sum_univ_two,hb]
  change bar (F _ * G _) = F y * bar (G (fun i => neroMateSL bar (y i)))
  rw [eq,map_mul,fixed y]

#print axioms exceptionNeroEvenProductsMate
#print axioms exceptionNeroGateMate
end Q484.Crystal
