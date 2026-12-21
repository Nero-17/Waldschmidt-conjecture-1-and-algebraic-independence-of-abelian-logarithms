import Q484.Crystal.TraceValuationModel
import Q484.CrystalFull.Deuring72BaseRed

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

theorem deuring72_local_red {L k : Type*} [Field L] [Field k]
    (C : ValuationSubring L) (t : C →+* k)
    (A : WeierstrassCurve C) (F : WeierstrassCurve L)
    (D : WeierstrassCurve k) [D.IsElliptic]
    (ga : A.map C.toSubring.subtype = F) (sa : A.map t = D) :
    ∃ a, TracePointResidue (B := ↥C) C.toSubring.subtype t F D a := by
  subst F D
  exact (trace_residue_exists_unique (B := ↥C) C.toSubring.subtype t
    Subtype.val_injective A).exists

/- The local model is the coefficientwise image of the global model. -/
theorem deuring72_local_base_extend {K L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring K) (C : ValuationSubring L)
    (t : C →+* ResidueField B)
    (mem : ∀ x : K, algebraMap K L x ∈ C ↔ x ∈ B)
    (compat : ∀ a : B, t ⟨algebraMap K L (a : K),(mem _).mpr a.property⟩ = residue B a)
    (W : WeierstrassCurve B) [W.IsElliptic]
    (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
    (ge : W.map B.toSubring.subtype = E) (sp : W.map (residue B) = D) :
    ∃ A : WeierstrassCurve C, A.IsElliptic ∧
      A.map C.toSubring.subtype = E.map (algebraMap K L) ∧ A.map t = D := by
  let f : B →+* C :=
    { toFun := fun a => ⟨algebraMap K L (a : K),(mem _).mpr a.property⟩
      map_zero' := Subtype.ext (map_zero (algebraMap K L))
      map_one' := Subtype.ext (map_one (algebraMap K L))
      map_add' := fun x y => Subtype.ext (map_add (algebraMap K L) (x : K) (y : K))
      map_mul' := fun x y => Subtype.ext (map_mul (algebraMap K L) (x : K) (y : K)) }
  have h : t.comp f = residue B := RingHom.ext compat
  refine ⟨W.map f, inferInstance, ?_, ?_⟩
  · rw [← ge, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    rfl
  · rw [WeierstrassCurve.map_map, h, sp]

#print axioms deuring72_local_red
#print axioms deuring72_local_base_extend

end Q484.CrystalFull
