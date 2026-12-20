import Q484.Crystal.ExceptionNeroFillGroups
import Q484.Crystal.ExceptionNeroFreeFill
import Q484.Crystal.ExceptionNeroReverseProduct

namespace Q484.Crystal
noncomputable section
variable {K X : Type} [Field K]

def neroFillMonomials (g : X → NeroSL K) (m : ℕ) : Set (X → K) :=
  {f | ∃ (v : Fin m → Fin 2 → K) (ρ : Fin m → (Fin 2 → K) →ₗ[K] K),
    f = fun x => ∏ j, ρ j ((g x).val.mulVec (v j))}

private theorem flattenRows {D : Type} [Fintype D] (g : X → NeroSL K)
    {m : ℕ} (card : Fintype.card D = m) (v : D → Fin 2 → K)
    (ρ : D → (Fin 2 → K) →ₗ[K] K) :
    (fun x => ∏ j, ρ j ((g x).val.mulVec (v j))) ∈ neroFillMonomials g m := by
  let e : Fin m ≃ D := (Fintype.equivFinOfCardEq card).symm
  exact ⟨v ∘ e, ρ ∘ e, funext fun x =>
    (e.prod_comp (fun j => ρ j ((g x).val.mulVec (v j)))).symm⟩

private theorem groupRows (g : X → NeroSL K) {m k l : ℕ} (card : k*4+l=m)
    (p q : Fin 4 → K × K) (c : Fin k → Fin 5 → K)
    (v : Fin k → Fin 4 → Fin 2 → K) (w : Fin l → Fin 2 → K)
    (τ : Fin l → (Fin 2 → K) →ₗ[K] K) :
    (fun x => (∏ i, fourPolarRead p q (c i) (fun j => (g x).val.mulVec (v i j))) *
      ∏ j, τ j ((g x).val.mulVec (w j))) ∈ Submodule.span K (neroFillMonomials g m) := by
  have H := exceptionNeroFillGroups (Submodule.span K (neroFillMonomials g m))
    (fun _ => 1) (fun x i j => (g x).val.mulVec (v i j))
    (fun x j => (g x).val.mulVec (w j)) p q c τ
  simp only [one_mul] at H
  apply H
  intro ρ
  apply Submodule.subset_span
  simpa only [Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.elim_inl, Sum.elim_inr]
    using flattenRows (D := (Fin k × Fin 4) ⊕ Fin l) g (m := m) (by simp [card])
      (Sum.elim (fun ij => v ij.1 ij.2) w) (Sum.elim (fun ij => ρ ij.1 ij.2) τ)

theorem exceptionNeroFreeMem (g : X → NeroSL K) {m : ℕ} (hm : Even m)
    (p q : Fin 4 → K × K) (c : Fin (m/4) → Fin 5 → K)
    (i : Fin 3) (v : Fin (m/4) → Fin 4 → Fin 2 → K) (a b : Fin 2 → K) :
    (fun x => neroFreeFill p q c (m%4) i v a b (g x)) ∈
      Submodule.span K (neroFillMonomials g m) := by
  by_cases he : m%4 = 0
  · simpa [neroFreeFill, he] using groupRows g (m := m) (k := m/4) (l := 0)
      (by omega) p q c v (fun _ => 0) (fun _ => 0)
  obtain ⟨u, hu⟩ := hm
  let row : K × K → (Fin 2 → K) →ₗ[K] K := fun t =>
    t.1 • LinearMap.proj (0 : Fin 2) + t.2 • LinearMap.proj (1 : Fin 2)
  simpa [neroFreeFill, he, Fin.prod_univ_two, row, exceptionFourLinear] using
    groupRows g (m := m) (k := m/4) (l := 2) (by omega) p q c v ![a,b]
      ![row (p (neroQuadraticIndex i)), row (q (neroQuadraticIndex i))]

theorem exceptionNeroFreeForward {I : Type} [Fintype I] {m : I → ℕ}
    (S : Submodule K ((I → NeroSL K) → K)) (F : (I → NeroSL K) → K)
    (even : ∀ i, Even (m i)) (p q : I → Fin 4 → K × K)
    (c : ∀ i, Fin (m i/4) → Fin 5 → K) (sel : I → Fin 3)
    (v : ∀ i, Fin (m i/4) → Fin 4 → Fin 2 → K) (a b : I → Fin 2 → K)
    (h : ∀ (w : ∀ i, Fin (m i) → Fin 2 → K)
      (ρ : ∀ i, Fin (m i) → (Fin 2 → K) →ₗ[K] K),
      (fun g : I → NeroSL K => F g * ∏ i, ∏ j, ρ i j ((g i).val.mulVec (w i j))) ∈ S) :
    (fun g : I → NeroSL K => F g * ∏ i,
      neroFreeFill (p i) (q i) (c i) (m i%4) (sel i) (v i) (a i) (b i) (g i)) ∈ S := by
  classical
  let E := fun i => neroFillMonomials (fun g : I → NeroSL K => g i) (m i)
  let W := fun i (g : I → NeroSL K) =>
    neroFreeFill (p i) (q i) (c i) (m i%4) (sel i) (v i) (a i) (b i) (g i)
  have hw : ∀ i, W i ∈ Submodule.span K (E i) := fun i =>
    exceptionNeroFreeMem (fun g : I → NeroSL K => g i) (even i)
      (p i) (q i) (c i) (sel i) (v i) (a i) (b i)
  have read : ∀ f : I → (I → NeroSL K) → K, (∀ i ∈ Finset.univ, f i ∈ E i) →
      F * ∏ i, f i ∈ S := by
    intro f hf
    have H := fun i => hf i (Finset.mem_univ i)
    simp only [E, neroFillMonomials, Set.mem_setOf_eq] at H
    choose w ρ eq using H
    convert h w ρ using 1
    funext g
    simp only [Pi.mul_apply, Finset.prod_apply, eq]
  convert exceptionNeroReverseProduct E W hw LinearMap.id S Finset.univ F read using 1
  funext g
  simp only [LinearMap.id_apply, Pi.mul_apply, Finset.prod_apply, W]

#print axioms exceptionNeroFreeForward
end
end Q484.Crystal
