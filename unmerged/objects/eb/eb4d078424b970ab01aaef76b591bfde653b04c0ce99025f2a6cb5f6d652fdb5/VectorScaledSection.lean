import Q484.HeightFull.VectorSection
import Q484.HeightFull.VectorPairScale
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem vectorScaledSection {K I : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (t : ∀ i, standardObject A e i ⟶ E.total)
    (ht : ∀ i, t i ≫ E.projection = standardMap A e i) (i : I)
    (c : Fin E.degree → K) (hc : c ≠ 0) (d : Fin E.degree) :
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i)
    ∃ b₀ : Γ(E.total.left,V),
      (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i),
        ambientEval V x.toMul hy b₀ =
          vectorAt E x (sectionValueAt E e t i (E.project _ x) hy) d / algebraMap K F (c d) ∧
        x = sectionValueAt E e t i (E.project _ x) hy +
          E.ambientKernel F (fun k => algebraMap K F (c k) * ambientEval V x.toMul hy b₀)) ∧
      ∀ [Algebra K ℂ] (x : E.ambientPoints ℂ)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i),
        x = sectionValueAt E e t i (E.project _ x) hy +
          vectorPairMap E (algebraMap K ℂ) c (ambientEval V x.toMul hy b₀) := by
  intro V
  obtain ⟨B,hB⟩ := vectorSection E e t ht i
  let b₀ : Γ(E.total.left,V) := B d * algebraMap K Γ(E.total.left,V) (c d)⁻¹
  have uniq (k : Fin E.degree) : k = d := by apply Fin.ext; omega
  have hd : c d ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hc
    rw [uniq k] at hk
    exact hk
  have val (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
      (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i) :
      ambientEval V x.toMul hy b₀ =
        vectorAt E x (sectionValueAt E e t i (E.project _ x) hy) d / algebraMap K F (c d) := by
    unfold b₀
    rw [map_mul,AlgHom.commutes,map_inv₀,hB F x hy d,div_eq_mul_inv]
  have recov (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
      (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i) :
      x = sectionValueAt E e t i (E.project _ x) hy +
        E.ambientKernel F (fun k => algebraMap K F (c k) * ambientEval V x.toMul hy b₀) := by
    let y := sectionValueAt E e t i (E.project _ x) hy
    have hn : algebraMap K F (c d) ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hd
    have he : (fun k => algebraMap K F (c k) * ambientEval V x.toMul hy b₀) = vectorAt E x y := by
      funext k
      rw [uniq k,val F x hy,mul_div_cancel₀ _ hn]
    rw [he,vectorAt_spec E x y (sectionValueAt_project E e t ht i _ hy).symm,add_comm,sub_add_cancel]
  exact ⟨b₀,fun F _ _ x hy => ⟨val F x hy,recov F x hy⟩,fun x hy => recov ℂ x hy⟩

#print axioms vectorScaledSection
end Q484.HeightFull
