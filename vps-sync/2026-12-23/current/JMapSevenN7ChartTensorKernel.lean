import JMapSevenN7ChartPointRealization
import JMapSevenN7ChartTensorGenerators
import JMapSevenN7FullChartContractionRadius
import JMapSevenN7GraphPointFaithfulIsolated

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem n7TensorValues {K M L B I : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [CommRing B] [Algebra K B] (d : I → B) :
    Set.range (fun φ : B →ₐ[K] L => fun k => φ (d k)) =
      Set.range (fun ψ : M ⊗[K] B →ₐ[M] L => fun k => ψ ((1 : M) ⊗ₜ[K] d k)) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨φ,rfl⟩
    refine ⟨AlgHom.liftEquiv K M B L φ,funext fun k => ?_⟩
    exact (AlgHom.liftEquiv_tmul φ (1 : M) (d k)).trans (one_smul M _)
  · rintro ⟨ψ,rfl⟩
    exact ⟨(AlgHom.liftEquiv K M B L).symm ψ,rfl⟩

private theorem n7PointKernel {M L R I : Type} [Field M] [NontriviallyNormedField L]
    [Algebra M L] [IsAlgClosed L] [CommRing R] [Algebra M R]
    [Algebra.FiniteType M R] [_root_.IsReduced R] (z : I → R) (T : Set (I → L))
    (ht : T = Set.range (fun ψ : R →ₐ[M] L => fun k => ψ (z k))) :
    RingHom.ker (MvPolynomial.aeval (R := M) z) =
      n7FullChartKernel (algebraMap M L) T := by
  let E := MvPolynomial.aeval (R := M) z
  let ev : R →ₐ[M] ((R →ₐ[M] L) → L) := Pi.algHom M _ (fun ψ : R →ₐ[M] L => ψ)
  have faithful : Function.Injective ev :=
    n7_graph_point_faithful ev (fun ψ => ⟨ψ,fun _ => rfl⟩)
  have eval (ψ : R →ₐ[M] L) (q : MvPolynomial I M) :
      n7_chart_map (algebraMap M L) (fun k => ψ (z k)) q = ψ (E q) := by
    have eq : n7_chart_map (algebraMap M L) (fun k => ψ (z k)) =
        ψ.toRingHom.comp E.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [n7_chart_map,E]
      · intro i
        simp [n7_chart_map,E]
    exact DFunLike.congr_fun eq q
  apply Ideal.ext
  intro q
  unfold n7FullChartKernel
  rw [Ideal.mem_iInf]
  change E q = 0 ↔ ∀ t : T, n7_chart_map (algebraMap M L) t.val q = 0
  constructor
  · intro h t
    have mem : t.val ∈ Set.range (fun ψ : R →ₐ[M] L => fun k => ψ (z k)) := by
      rw [← ht]
      exact t.property
    obtain ⟨ψ,he⟩ := mem
    rw [← he,eval,h,map_zero]
  · intro h
    apply faithful
    funext ψ
    have mem : (fun k => ψ (z k)) ∈ T := by rw [ht]; exact ⟨ψ,rfl⟩
    change ψ (E q) = ψ 0
    rw [map_zero,← eval]
    exact h ⟨_,mem⟩

theorem n7ChartTensorKernel {K : Type} [Field K] (M L : Type) [Field M]
    [NontriviallyNormedField L] [Algebra K M] [Algebra K L] [Algebra M L]
    [IsScalarTower K M L] [IsAlgClosed L]
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j : I) :
    let V := f ⁻¹ᵁ U K j
    let d := fun k : I => f.app (U K j) (sectionEquiv K j (ratio K j k))
    let T := {v : I → L | ∃ (P : A.pointsOver L) (h : inChart (P.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (P.toMul.left ≫ f) j h k}
    let R := M ⊗[K] Γ(A.variety.left,V)
    let z := fun k => (1 : M) ⊗ₜ[K] d k
    let E := MvPolynomial.aeval (R := M) z
    let C := n7FullChartKernel (algebraMap M L) T
    RingHom.ker E = C ∧
      ∃ e : (MvPolynomial I M ⧸ C) ≃ₐ[M] R,
        (∀ q, e (Ideal.Quotient.mk C q) = E q) ∧
        ∀ k, e (Ideal.Quotient.mk C (MvPolynomial.X k)) = (1 : M) ⊗ₜ[K] d k := by
  intro V d T R z E C
  obtain ⟨ft,red,surj⟩ := n7ChartTensorGenerators M A f hproj j
  obtain ⟨_,_,_,values⟩ := n7ChartPointRealization L A f hproj j
  have ht : T = Set.range (fun ψ : R →ₐ[M] L => fun k => ψ (z k)) :=
    values.trans (n7TensorValues (K := K) (M := M) (L := L) d)
  have ker : RingHom.ker E = C := n7PointKernel (M := M) z T ht
  refine ⟨ker,?_⟩
  rw [← ker]
  have onto : Function.Surjective E := surj
  refine ⟨Ideal.quotientKerAlgEquivOfSurjective onto,
    fun q => Ideal.quotientKerAlgEquivOfSurjective_mk onto q,?_⟩
  intro k
  rw [Ideal.quotientKerAlgEquivOfSurjective_mk]
  exact MvPolynomial.aeval_X (R := M) z k

#print axioms n7ChartTensorKernel
end Q484.PackSeven
