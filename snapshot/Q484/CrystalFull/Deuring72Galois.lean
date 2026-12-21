import Q484.Crystal.TraceRatBetween
import Q484.Crystal.FrobCofinite
import Q484.Crystal.InfPoints
import Q484.Height.WeierstrassAction

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve.Affine Filter MvPolynomial
attribute [local instance] weierstrassAction
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]

private theorem coords_action (E : WeierstrassCurve.Affine K) (g : L ≃ₐ[K] L)
    (x : Point (E.baseChange L)) :
    affineCoords _ (g • x) = g ∘ affineCoords _ x := by
  funext b
  cases x with
  | zero => exact (map_zero g).symm
  | some x y h => cases b <;> rfl

private theorem eval_action (g : L ≃ₐ[K] L) (P : MvPolynomial Bool L)
    (hg : ∀ d ∈ P.support, g (P.coeff d) = P.coeff d) (x : Bool → L) :
    eval (g ∘ x) P = g (eval x P) := by
  let f := g.toRingEquiv.toRingHom
  have he : MvPolynomial.map f P = P := by
    ext d
    rw [coeff_map]
    by_cases hd : d ∈ P.support
    · exact hg d hd
    · rw [notMem_support_iff.mp hd,map_zero]
  have eq : (eval (f ∘ x)).comp (MvPolynomial.map f) = f.comp (eval x) := by
    ext <;> simp
  exact (congrArg (eval (f ∘ x)) he.symm).trans (DFunLike.congr_fun eq P)

set_option maxHeartbeats 1500000 in
theorem deuring72_galois [IsAlgClosed L] [Infinite L]
    {E D : WeierstrassCurve.Affine K} [(E.baseChange L).IsElliptic] [(D.baseChange L).IsElliptic]
    (q : Point (E.baseChange L) →+ Point (D.baseChange L)) (rat : TraceRationalMap q) :
    ∃ S : Finset L, ∀ g : L ≃ₐ[K] L, (∀ a ∈ S, g a = a) → ∀ x, q (g • x) = g • q x := by
  classical
  by_cases h : q = 0
  · subst q
    exact ⟨∅,fun g _ x => (smul_zero g).symm⟩
  haveI : Infinite (Point (E.baseChange L)) := infinite_affine_points _
  haveI : Finite q.ker := trace_rational_finite q rat h (trace_two_surjective_auto _)
  obtain ⟨P,Q,formula⟩ := rat
  let coeffs (U : MvPolynomial Bool L) := U.support.image (fun d => U.coeff d)
  refine ⟨Finset.univ.biUnion (fun i => coeffs (P i) ∪ coeffs (Q i)),?_⟩
  intro g hg
  have nz : ∀ᶠ x in cofinite, q x ≠ 0 := by
    change Set.Finite {x | ¬ q x ≠ 0}
    exact (Set.finite_coe_iff.mp (inferInstance : Finite (↥q.ker))).subset
      (fun x hx => not_not.mp hx)
  have inj : Function.Injective (fun x : Point (E.baseChange L) => g • x) :=
    fun x y hxy => by simpa using congrArg (fun z => g⁻¹ • z) hxy
  have good : ∀ᶠ x in cofinite, q (g • x) = g • q x := by
    filter_upwards [formula,nz,inj.tendsto_cofinite.eventually formula,
      inj.tendsto_cofinite.eventually nz] with x hx h0 hy h1
    have hn : g • q x ≠ 0 := by
      intro he
      apply h0
      simpa using congrArg (fun z => g⁻¹ • z) he
    apply affineCoords_inj (D.baseChange L) h1 hn
    rw [coords_action]
    funext b
    change affineCoords _ (q (g • x)) b = g (affineCoords _ (q x) b)
    rw [← (hy b).2, ← (hx b).2, coords_action, map_div₀]
    rw [eval_action g (P b) (fun d hd => hg _ (Finset.mem_biUnion.mpr
      ⟨b,Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩)⟩)),
      eval_action g (Q b) (fun d hd => hg _ (Finset.mem_biUnion.mpr
      ⟨b,Finset.mem_univ _,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩)⟩))]
  have eq := addHom_eq_off_finite (q.comp (Point.map (W' := E) g.toAlgHom))
    ((Point.map (W' := D) g.toAlgHom).comp q)
    {x | ¬ q (g • x) = g • q x} good (fun _ hx => not_not.mp hx)
  exact DFunLike.congr_fun eq

#print axioms deuring72_galois
end Q484.CrystalFull
