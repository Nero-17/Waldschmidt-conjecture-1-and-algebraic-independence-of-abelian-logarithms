import Q484.HeightFull.RankArchGeneratedVector
import Q484.AddSection.ChartSection
import Q484.Geometry.AmbientKernel
namespace Q484.Height
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K F G : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
  [AddCommGroup G] {A : AbelianVariety K}

theorem rankArchGeneratedAmbient (E : VectorExtension A) (N : ℕ) (pos : 0 < N)
    (π : G →+ A.pointsOver F) (Q R : G)
    (hQ : N • Q = R) (free : ∀ k : ℤ, k • π R = 0 → k = 0)
    (Y : E.ambientPoints F) (hy : E.project _ Y = π R) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    ∃ h : U →+ E.ambientPoints F, (∀ x, E.project _ (h x) = π x.val) ∧
      (∀ x : U, x.val = R → h x = Y) ∧
      (∀ x : U, ∃ k : ℤ, N • h x = k • Y ∧ N • x.val = k • R) ∧
      (∀ x : U, N • x = 0 → π x.val = 0 → h x = 0) := by
  let T := Over.mk (fieldSpecMap K F)
  have sur : Function.Surjective (E.project T) := by
    intro x
    have : IsAffine T.left := by change IsAffine (Spec (.of F)); infer_instance
    obtain ⟨y,hy'⟩ := Q484.AddSection.chartSection E x.toMul
    exact ⟨Additive.ofMul y,congrArg Additive.ofMul hy'⟩
  let κ : (E.project T).ker ≃+ (Fin E.degree → F) := by
    rw [E.project_kernel]
    let e := (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv.toAddEquiv
    exact (AddMonoidHom.ofInjective (E.faithful T)).symm.trans
      (AddEquiv.piCongrRight fun _ => e)
  exact rankArchGeneratedVector N pos π Q R hQ free (E.project T) sur κ Y hy

#print axioms rankArchGeneratedAmbient
end Q484.Height
