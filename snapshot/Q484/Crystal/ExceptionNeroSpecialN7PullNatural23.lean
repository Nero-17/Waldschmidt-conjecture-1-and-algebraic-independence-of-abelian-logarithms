import Q484.Crystal.ExceptionNeroSpecialN7LiftRead23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
universe u v

theorem specialN7PullNatural23
    {M : Type u} [Category.{v} M] {k : Type} [Field k]
    {E V : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
    (dr : Mᵒᵖ ⥤ ModuleCat.{0} k) {S T : M} (f : S ⟶ T)
    (sa : dr.obj (Opposite.op S) ≃ₗ[k] V)
    (ta : dr.obj (Opposite.op T) ≃ₗ[k] E)
    (qmap : E →ₗ[k] V) (b : Module.Basis (Fin 2) k E)
    {K L : Type*} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (cl : K →ₗ[k] V) (a target : K) (φ : L →ₐ[k] K)
    (X' : L) (ht : φ X' = target)
    (good : Submodule k L) (one : (1 : L) ∈ good) (negX : -X' ∈ good)
    (clT : good →ₗ[k] E)
    (hf₀ : clT ⟨1,one⟩ = b 0) (hf₁ : clT ⟨-X',negX⟩ = b 1)
    (nat : ∀ g : good, qmap (clT g) = cl (φ g.val * a))
    (actual : ∀ g : good, sa ((dr.map f.op).hom (ta.symm (clT g))) = cl (φ g.val * a)) :
    qmap = sa.toLinearMap.comp ((dr.map f.op).hom.comp ta.symm.toLinearMap) ∧
    qmap (b 0) = cl a ∧ qmap (b 1) = cl (-target * a) := by
  have h₀ : qmap (b 0) = cl a := by
    rw [← hf₀, nat]
    simp
  have h₁ : qmap (b 1) = cl (-target * a) := by
    rw [← hf₁, nat]
    simp only [map_neg, ht]
  refine ⟨specialN7PullRead23 dr f sa ta qmap b cl a (-target * a) h₀ h₁ ?_ ?_, h₀, h₁⟩
  · rw [← hf₀, actual]
    simp
  · rw [← hf₁, actual]
    simp only [map_neg, ht]

#print axioms specialN7PullNatural23
end Q484.Crystal.NeroFirstCopy
