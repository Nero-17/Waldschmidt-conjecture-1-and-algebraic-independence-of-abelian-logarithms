import Q484.Crystal.LocalAreaX23

open TensorProduct
namespace Q484.Crystal.NeroFirstCopy

variable {F D K k H : Type} [Field F] [NormedField D] [NormedField K]
    [Field k] [Algebra k K] [AddCommGroup H] [Module K H]

theorem jointSource24 {α : Type} (t : Finset α) (e : Fin t.card ≃ ↥t)
    (i : F →+* D) (δ : D →+* K) (σ : F →+* K) (hi : DenseRange i)
    (hd : Continuous δ) (hs : σ = δ.comp i)
    (g : (K × K) ≃ₗ[K] H)
    (E : α → Type) [∀ a, AddCommGroup (E a)] [∀ a, Module k (E a)]
    (d : ∀ a, Module.Basis (Fin 2) k (E a)) (x : ∀ a, H ≃ₗ[K] (K ⊗[k] E a))
    (W : Fin t.card → Type) [∀ r, AddCommGroup (W r)] [∀ r, Module D (W r)]
    (f : ∀ r, Module.Basis (Fin 2) D (W r))
    (T : ∀ r, W r →ₛₗ[δ] (K ⊗[k] E (e r)))
    (ht : ∀ r j, T r (f r j) = (d (e r)).baseChange K j)
    {U C : Type} [AddCommGroup U] [Module D U] [AddCommGroup C] [Module K C]
    (lift : U →ₛₗ[δ] C) (yc : C ≃ₗ[K] H)
    (refD : U ≃ₗ[D] (D × D)) (refK : C ≃ₗ[K] (K × K))
    (targetD : ∀ r, U →ₗ[D] W r)
    (targetK : ∀ r : Fin t.card, C →ₗ[K] (K ⊗[k] E (e r)))
    (href : ∀ u, refK (lift u) = (δ (refD u).1, δ (refD u).2))
    (hg : ∀ c, g (refK c) = yc c)
    (hbase : ∀ r u, targetK r (lift u) = T r (targetD r u))
    (hx : ∀ r c, x (e r) (yc c) = targetK r c) :
    ∀ r : Fin t.card, ∀ j a, ((d (e r)).baseChange K).repr
      (x (e r) (cupOrderedBasis23 g j)) a ∈ fixedUniqueClosure σ := by
  let u : Fin 2 → U := fun j => refD.symm (![ ((1 : D), (0 : D)), (0, 1) ] j)
  have hu : ∀ j, cupOrderedBasis23 g j = yc (lift (u j)) := by
    intro j
    rw [← hg, href]
    simp only [u, LinearEquiv.apply_symm_apply]
    fin_cases j <;> simp
  refine localAreaXFamily23 t e i δ σ hi hd hs g E d x W f T ht
    (fun r j => targetD r (u j)) ?_
  intro r j
  rw [hu, hx, hbase]

#print axioms jointSource24
end Q484.Crystal.NeroFirstCopy
