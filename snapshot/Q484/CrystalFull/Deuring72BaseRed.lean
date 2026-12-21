import Q484.Crystal.TracePointMap
import Q484.Crystal.TraceChangeResidue

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine

/- Reduction after a field embedding. The common special fibre may have
arbitrary residue coordinates. No choice of sections is required. -/
set_option maxHeartbeats 900000 in
theorem deuring72_base_red {K L k : Type*} [Field K] [Field L] [Field k]
    [Algebra K L] [DecidableEq K] [DecidableEq L]
    (B : ValuationSubring K) (C : ValuationSubring L)
    (s : B →+* k) (t : C →+* k)
    (mem : ∀ x : K, algebraMap K L x ∈ C ↔ x ∈ B)
    (compat : ∀ a : B, t ⟨algebraMap K L (a : K),(mem _).mpr a.property⟩ = s a)
    (E : WeierstrassCurve K) (D : WeierstrassCurve k)
    (r : E.toAffine.Point → D.toAffine.Point)
    (q : (E.map (algebraMap K L)).toAffine.Point → D.toAffine.Point)
    (hr : TracePointResidue (B := ↥B) B.toSubring.subtype s E D r)
    (hq : TracePointResidue (B := ↥C) C.toSubring.subtype t (E.map (algebraMap K L)) D q)
    (x : E.toAffine.Point) : q (traceKernelPointHom E L x) = r x := by
  cases x with
  | zero => exact hq.origin.trans hr.origin.symm
  | some x y h =>
    have hl := (E.toAffine.map_nonsingular (algebraMap K L).injective x y).mpr h
    change q (.some _ _ hl) = r (.some _ _ h)
    by_cases hi : ∃ a b : B, B.toSubring.subtype a = x ∧ B.toSubring.subtype b = y
    · obtain ⟨a,b,rfl,rfl⟩ := hi
      obtain ⟨_,he⟩ := hr.integral a b h
      obtain ⟨_,hf⟩ := hq.integral
        ⟨algebraMap K L (a : K),(mem _).mpr a.property⟩
        ⟨algebraMap K L (b : K),(mem _).mpr b.property⟩ hl
      refine hf.trans (Eq.trans ?_ he.symm)
      rw [Point.some.injEq]
      exact ⟨compat a,compat b⟩
    · have hn : ¬ ∃ a b : C, C.toSubring.subtype a = algebraMap K L x ∧
          C.toSubring.subtype b = algebraMap K L y := by
        rintro ⟨a,b,ha,hb⟩
        apply hi
        have hx : algebraMap K L x ∈ C := by rw [← ha]; exact a.property
        have hy : algebraMap K L y ∈ C := by rw [← hb]; exact b.property
        exact ⟨⟨x,(mem x).mp hx⟩,⟨y,(mem y).mp hy⟩,rfl,rfl⟩
      exact (hq.nonintegral _ _ hl hn).trans (hr.nonintegral _ _ h hi).symm

#print axioms deuring72_base_red

end Q484.CrystalFull
