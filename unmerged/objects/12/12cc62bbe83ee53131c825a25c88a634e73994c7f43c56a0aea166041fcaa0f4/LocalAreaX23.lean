import Q484.Crystal.LocalVector23
import Q484.Crystal.LocalVectorBase23
import Q484.Crystal.ExceptionNeroCupOrdered23
import Q484.Crystal.LocalQSource23

open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open Q484.Crystal.NeroFirstCopy
variable {F D K k H : Type} [Field F] [NormedField D] [NormedField K]
    [Field k] [Algebra k K] [AddCommGroup H] [Module K H]

theorem localAreaX23 {E W : Type} [AddCommGroup E] [Module k E]
    [AddCommGroup W] [Module D W]
    (i : F →+* D) (δ : D →+* K) (σ : F →+* K) (hi : DenseRange i)
    (hd : Continuous δ) (hs : σ = δ.comp i)
    (g : (K × K) ≃ₗ[K] H) (d : Module.Basis (Fin 2) k E)
    (x : H ≃ₗ[K] (K ⊗[k] E)) (f : Module.Basis (Fin 2) D W)
    (T : W →ₛₗ[δ] (K ⊗[k] E)) (ht : ∀ j, T (f j) = d.baseChange K j)
    (z : Fin 2 → W) (hz : ∀ j, x (cupOrderedBasis23 g j) = T (z j)) :
    ∀ j a, (d.baseChange K).repr (x (cupOrderedBasis23 g j)) a ∈ fixedUniqueClosure σ := by
  intro j
  exact localVector23 i δ σ hi hd hs (d.baseChange K) _ (fun a => f.repr (z j) a)
    ((hz j).trans (localVectorBase23 δ f (d.baseChange K) T ht (z j)))

theorem localAreaXFamily23 {α : Type} (t : Finset α) (e : Fin t.card ≃ ↥t)
    (i : F →+* D) (δ : D →+* K) (σ : F →+* K) (hi : DenseRange i)
    (hd : Continuous δ) (hs : σ = δ.comp i)
    (g : (K × K) ≃ₗ[K] H)
    (E : α → Type) [∀ a, AddCommGroup (E a)] [∀ a, Module k (E a)]
    (d : ∀ a, Module.Basis (Fin 2) k (E a)) (x : ∀ a, H ≃ₗ[K] (K ⊗[k] E a))
    (W : Fin t.card → Type) [∀ r, AddCommGroup (W r)] [∀ r, Module D (W r)]
    (f : ∀ r, Module.Basis (Fin 2) D (W r))
    (T : ∀ r, W r →ₛₗ[δ] (K ⊗[k] E (e r)))
    (ht : ∀ r j, T r (f r j) = (d (e r)).baseChange K j)
    (z : ∀ r, Fin 2 → W r)
    (hz : ∀ r j, x (e r) (cupOrderedBasis23 g j) = T r (z r j)) :
    ∀ r : Fin t.card, ∀ j a, ((d (e r)).baseChange K).repr
      (x (e r) (cupOrderedBasis23 g j)) a ∈ fixedUniqueClosure σ :=
  fun r => localAreaX23 i δ σ hi hd hs g (d (e r)) (x (e r)) (f r) (T r) (ht r) (z r) (hz r)

#print axioms localAreaX23
#print axioms localAreaXFamily23
end Q484.Crystal.NeroFirstCopy
