import Q484.CrystalFull.LiftFinal
import Q484.Crystal.TraceEndRing
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
set_option maxHeartbeats 1200000

theorem descend72ScalarN7 {K k : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] [Field k] (p : ℕ) (B : ValuationSubring K)
    [hp : CharP (ResidueField B) p] [d : DecidableEq (ResidueField B)]
    [Infinite (ResidueField B)]
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* ResidueField B) (Y : WeierstrassCurve (ResidueField B))
    [hy : Y.IsElliptic] (eq : V.map i = Y) (n : ℤ)
    (graph : represents Y (MvPolynomial.map i ∘ T) (n : AddMonoid.End Y.toAffine.Point)) :
    AtSomePlace (K := K) p V T := by
  obtain ⟨a,ha⟩ := residue_surjective Y.a₁
  obtain ⟨b,hb⟩ := residue_surjective Y.a₂
  obtain ⟨c,hc⟩ := residue_surjective Y.a₃
  obtain ⟨u,hu⟩ := residue_surjective Y.a₄
  obtain ⟨v,hv⟩ := residue_surjective Y.a₆
  let W : WeierstrassCurve B := ⟨a,b,c,u,v⟩
  have sp : W.map (residue B) = Y := by
    ext <;> first | exact ha | exact hb | exact hc | exact hu | exact hv
  haveI good : W.IsElliptic := by
    constructor
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [← WeierstrassCurve.map_Δ,sp]
    exact Y.isUnit_Δ.ne_zero
  let E := W.map B.toSubring.subtype
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  obtain ⟨r,_,res⟩ := trace_valuation_reduction_of_model B W E Y rfl sp.symm
  let S := traceEndRing E.toAffine
  have rat : (n : AddMonoid.End E.toAffine.Point) ∈ S := by
    rw [← map_intCast S.subtype n]
    exact (n : ↥S).property
  refine ⟨B,hp,d,⟨⟨i,Y,hy,eq,_,graph,W,good,E,Y,inferInstance,hy,rfl,sp,
    AddEquiv.refl _,?_,(n : AddMonoid.End E.toAffine.Point),rat,r,res,?_⟩⟩⟩
  · exact ⟨1,0,1,0,0,fun x _ => by simp⟩
  · intro x
    simp only [AddEquiv.refl_apply,AddMonoid.End.intCast_apply,map_zsmul]

#print axioms descend72ScalarN7
end Q484.CrystalFull
