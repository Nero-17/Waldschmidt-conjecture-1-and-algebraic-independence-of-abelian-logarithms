import Q484.Crystal.JointSource24
import Q484.Crystal.JointSmallP24

open TensorProduct MulOpposite
namespace Q484.Crystal.NeroFirstCopy

variable {F D K k H : Type} [Field F] [NormedField D] [NormedField K]
    [Field k] [Algebra k K] [AddCommGroup H] [Module K H]

theorem jointCommon24 {α : Type} (t : Finset α) (e : Fin t.card ≃ ↥t)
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
    (hx : ∀ r c, x (e r) (yc c) = targetK r c)
    {A : Type} [Ring A] (p : Aᵐᵒᵖ →+* Module.End K H) (ζ J : A)
    (hζ : ∀ u, ∃ v, yc (lift v) = p (op ζ) (yc (lift u)))
    (hJ : ∀ u, ∃ v, yc (lift v) = p (op J) (yc (lift u))) :
    (∀ l : Fin t.card × Fin 4, ∀ j a, (cupOrderedBasis23 g).repr
      (p (op (firstQuotientArrow (2*ζ+1) J l.2)) (cupOrderedBasis23 g j)) a ∈
        fixedUniqueClosure σ) ∧
    (∀ r : Fin t.card, ∀ j a, ((d (e r)).baseChange K).repr
      (x (e r) (cupOrderedBasis23 g j)) a ∈ fixedUniqueClosure σ) := by
  refine ⟨?_, jointSource24 t e i δ σ hi hd hs g E d x W f T ht lift yc refD refK
    targetD targetK href hg hbase hx⟩
  let L : U →ₛₗ[δ] H := yc.toLinearMap.comp lift
  have hL : ∀ j, L (cupOrderedBasis23 refD.symm j) = cupOrderedBasis23 g j := by
    intro j
    change yc (lift (cupOrderedBasis23 refD.symm j)) = _
    rw [← hg, href]
    fin_cases j <;> simp
  intro l j a
  exact jointSmallP24 i δ σ hi hd hs g (cupOrderedBasis23 refD.symm) L hL
    p ζ J hζ hJ l.2 j a

#print axioms jointCommon24
end Q484.Crystal.NeroFirstCopy
