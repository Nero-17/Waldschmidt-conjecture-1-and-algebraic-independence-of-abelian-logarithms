import JXTreeDescent
import JWTreeCompactFinite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {k F : Type} [Field k] [Field F] [Algebra k F] [Algebra k ℂ]
  [Algebra F ℂ] [IsScalarTower k F ℂ] [IsAlgClosed F]

theorem complex_period_two_origin (B : AbelianVariety k) (milne : B.MilneFiniteFlat)
    {V : Type*} [AddCommGroup V] [Module ℚ V] [TopologicalSpace V] [NoncompactSpace V]
    [TopologicalSpace (B.pointsOver ℂ)] [CompactSpace (B.pointsOver ℂ)]
    (expMap : V →+ B.pointsOver ℂ) [Module.Finite ℤ expMap.ker]
    (hc : Continuous expMap) (ho : IsOpenMap expMap) (hs : Function.Surjective expMap) :
    ∃ y : B.pointsOver F, y ≠ 0 ∧ (2 : ℕ) • y = 0 :=
  B.two_origin_descent (C := ℂ) milne
    (Q484.Curve.compact_quotient_finite_period_two_point expMap hc ho hs)

noncomputable def complex_coordinate_extension (R : Type*) [CommRing R]
    [Algebra k R] [Module.Finite k R] :
    (R →ₐ[k] F) ≃ (R →ₐ[k] ℂ) := by
  let j : F →ₐ[k] ℂ := IsScalarTower.toAlgHom k F ℂ
  refine Equiv.ofBijective (fun f : R →ₐ[k] F => j.comp f) ⟨?_, ?_⟩
  · intro f g h
    ext x
    exact (algebraMap F ℂ).injective (DFunLike.congr_fun h x)
  · intro f
    obtain ⟨g, hg⟩ := Q484.JTreeDescent.finite_tower_descent (F := F) f
    exact ⟨g, AlgHom.ext hg⟩

noncomputable def complex_two_kernel_equiv (B : AbelianVariety k)
    (milne : B.MilneFiniteFlat) :
    {y : B.pointsOver F // (2 : ℕ) • y = 0} ≃
      {z : B.pointsOver ℂ // (2 : ℕ) • z = 0} := by
  letI := ((pullback.snd (B.multiplication 2).left
    (0 : B.points).toMul.left).appTop.hom.comp
    (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
  haveI : IsAffine (fieldSource k).left := by change IsAffine (Spec (.of k)); infer_instance
  haveI := B.two_fiber_affine milne (0 : B.points).toMul.left
  haveI := B.two_origin_global_module_finite milne
  exact (B.pointsOver_two_kernel_equiv_global F).trans
    ((complex_coordinate_extension (k := k) (F := F)
      Γ(pullback (B.multiplication 2).left (0 : B.points).toMul.left, ⊤)).trans
      (B.pointsOver_two_kernel_equiv_global ℂ).symm)

theorem complex_two_descent_extension (B : AbelianVariety k) (milne : B.MilneFiniteFlat)
    (y : {y : B.pointsOver F // (2 : ℕ) • y = 0}) :
    (B.complex_two_kernel_equiv (F := F) milne).symm
      (B.complex_two_kernel_equiv (F := F) milne y) = y :=
  Equiv.symm_apply_apply _ _

theorem complex_two_extension_descent (B : AbelianVariety k) (milne : B.MilneFiniteFlat)
    (z : {z : B.pointsOver ℂ // (2 : ℕ) • z = 0}) :
    B.complex_two_kernel_equiv (F := F) milne
      ((B.complex_two_kernel_equiv (F := F) milne).symm z) = z :=
  Equiv.apply_symm_apply _ _

end Q484.Geometry.AbelianVariety
