import Q484.Crystal.ExceptionNeroSpecialN7AdjustMark23
import Q484.Crystal.ExceptionNeroFirstVeluPair

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
variable {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))
set_option maxHeartbeats 2400000

private theorem adjustFinite23 {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (h : Function.Injective f) : Finite f.ker := by
  letI : Subsingleton f.ker := ⟨fun x y => Subtype.ext (h
    ((show f x.val = 0 from x.property).trans (show f y.val = 0 from y.property).symm))⟩
  infer_instance

private theorem adjustCompose23 (V W : WeierstrassCurve.Affine L)
    [V.IsElliptic] [W.IsElliptic] (b b₀ : W.Point ≃+ V.Point)
    (hb : TraceRationalMap b.toAddMonoidHom)
    (hi : TraceRationalMap b₀.symm.toAddMonoidHom) :
    TraceRationalMap (b.toAddMonoidHom.comp b₀.symm.toAddMonoidHom) := by
  classical
  letI := adjustFinite23 b.toAddMonoidHom b.injective
  letI := adjustFinite23 b₀.symm.toAddMonoidHom b₀.symm.injective
  letI := adjustFinite23 (b.toAddMonoidHom.comp b₀.symm.toAddMonoidHom)
    (b.injective.comp b₀.symm.injective)
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨B⟩ := trace_atlas W
  obtain ⟨f, hf⟩ := (trace_rational_map_iff A B b₀.symm.toAddMonoidHom).mp hi
  obtain ⟨g, hg⟩ := (trace_rational_map_iff B A b.toAddMonoidHom).mp hb
  exact (trace_rational_map_iff A A (b.toAddMonoidHom.comp b₀.symm.toAddMonoidHom)).mpr
    ⟨f.comp g, trace_formula_compose A B b₀.symm.toAddMonoidHom b.toAddMonoidHom f g hf hg⟩

theorem specialN7AdjustRational23
    {Z Y : Over (Spec (.of L))} [GrpObj Y] [LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (n₀ : Z ≅ Y) (V W : WeierstrassCurve.Affine L) [V.IsElliptic] [W.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative V.Point)
    (geo : ∀ r : traceEndRing V, ∃ c : Y ⟶ Y,
      ∀ P : U ⟶ Y, (pt (P ≫ c)).toAdd = r.val (pt P).toAdd)
    (b b₀ : W.Point ≃+ V.Point)
    (hb : TraceRationalMap b.toAddMonoidHom)
    (hi : TraceRationalMap b.symm.toAddMonoidHom)
    (hb₀ : TraceRationalMap b₀.toAddMonoidHom)
    (hi₀ : TraceRationalMap b₀.symm.toAddMonoidHom)
    (w : (U ⟶ Z) → W.Point)
    (read : ∀ P, (pt (P ≫ n₀.hom)).toAdd = b₀ (w P)) :
    ∃ n : Z ≅ Y, ∀ P : U ⟶ Z, (pt (P ≫ n.hom)).toAdd = b (w P) := by
  let r : traceEndRing V := ⟨b.toAddMonoidHom.comp b₀.symm.toAddMonoidHom,
    adjustCompose23 V W b b₀ hb hi₀⟩
  let s : traceEndRing V := ⟨b₀.toAddMonoidHom.comp b.symm.toAddMonoidHom,
    adjustCompose23 V W b₀ b hb₀ hi⟩
  refine specialN7AdjustMark23 n₀ V pt geo r s ?_ ?_ (fun P => b (w P)) ?_
  · intro x
    change b₀ (b.symm (b (b₀.symm x))) = x
    rw [b.symm_apply_apply, b₀.apply_symm_apply]
  · intro x
    change b (b₀.symm (b₀ (b.symm x))) = x
    rw [b₀.symm_apply_apply, b.apply_symm_apply]
  · intro P
    change b (b₀.symm (pt (P ≫ n₀.hom)).toAdd) = b (w P)
    rw [read, b₀.symm_apply_apply]

#print axioms specialN7AdjustRational23
end Q484.Crystal.NeroFirstCopy
