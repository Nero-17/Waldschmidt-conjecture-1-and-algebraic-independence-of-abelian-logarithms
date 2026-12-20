import Q484.CrystalFull.Deuring72AtPlace
import Q484.CrystalFull.Deuring72BaseRed

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve

/- Only the global equation W and the descended rational endomorphism β
are used in the conclusion. The chosen isomorphism v and the original
lift can live over the larger local field L. -/
set_option maxHeartbeats 2400000 in
theorem deuring72_at_place_of_local_pair
    {K L k : Type*} [Field K] [DecidableEq K] [IsAlgClosed K] [Infinite K]
    [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L] [Algebra K L] [Field k]
    (p : ℕ) (B : ValuationSubring K) (C : ValuationSubring L)
    [CharP (ResidueField B) p] [DecidableEq (ResidueField B)]
    [IsAlgClosed (ResidueField B)] [Infinite (ResidueField B)]
    (t : C →+* ResidueField B)
    (mem : ∀ x : K, algebraMap K L x ∈ C ↔ x ∈ B)
    (compat : ∀ a : B, t ⟨algebraMap K L (a : K),(mem _).mpr a.property⟩ = residue B a)
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* ResidueField B) (Y : WeierstrassCurve (ResidueField B))
    [Y.IsElliptic] (eq : V.map i = Y)
    (α : AddMonoid.End Y.toAffine.Point) (graph : represents Y (MvPolynomial.map i ∘ T) α)
    (W : WeierstrassCurve B) [W.IsElliptic] (A U : WeierstrassCurve C)
    [A.IsElliptic] [U.IsElliptic] (E : WeierstrassCurve K) [E.IsElliptic]
    (F : WeierstrassCurve L) [F.IsElliptic] (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (ge : W.map B.toSubring.subtype = E) (sp : W.map (residue B) = D)
    (ga : A.map C.toSubring.subtype = E.map (algebraMap K L)) (sa : A.map t = D)
    (gf : U.map C.toSubring.subtype = F) (sy : U.map t = Y)
    (v : VariableChange L) (gen : v • E.map (algebraMap K L) = F)
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (a : (E.map (algebraMap K L)).toAffine.Point → D.toAffine.Point)
    (u : F.toAffine.Point →+ Y.toAffine.Point)
    (res : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r)
    (ra : TracePointResidue (B := ↥C) C.toSubring.subtype t (E.map (algebraMap K L)) D a)
    (ru : TracePointResidue (B := ↥C) C.toSubring.subtype t F Y u)
    (β : AddMonoid.End E.toAffine.Point) (rat : TraceRationalMap β)
    (γ : AddMonoid.End F.toAffine.Point)
    (conj : ∀ x, traceChangeTo _ v F gen (traceKernelPointHom E L (β x)) =
      γ (traceChangeTo _ v F gen (traceKernelPointHom E L x)))
    (red : ∀ x, u (γ x) = α (u x)) :
    AtSomePlace (K := K) p V T := by
  have rel : v • A.map C.toSubring.subtype = U.map C.toSubring.subtype := by rw [ga,gf,gen]
  obtain ⟨w,hw⟩ := deuring72_change_integral C A U v rel
  have h := (deuring72_neron_models C A U v rel w hw).1
  have spec : w.map t • D = Y := by rw [← sa, ← deuring72_change_base, h, sy]
  subst v
  have hr : Function.Surjective r := TracePointResidue.surjective (B := ↥B)
    B.toSubring.subtype (residue B) res W ge.symm sp.symm
    (show Function.Surjective (residue B) from residue_surjective) (trace_valuation_root B)
  let q := u.comp ((traceChangeTo _ _ F gen).comp (traceKernelPointHom E L))
  have comm (x : E.toAffine.Point) : q x = traceChangeTo D (w.map t) Y spec (r x) := by
    have e := (deuring72_neron_specialization C.toSubring.subtype t w _ F D Y gen spec
      a u ra ru (traceKernelPointHom E L x)).1
    rw [deuring72_base_red B C (residue B) t mem compat E D r a res ra x] at e
    exact e
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨d,rfl⟩ := deuring72_surj D (w.map t) Y spec y
    obtain ⟨x,rfl⟩ := hr d
    exact ⟨x,comm x⟩
  have ker (x : E.toAffine.Point) : r x = 0 ↔ q x = 0 := by
    have e := (deuring72_neron_specialization C.toSubring.subtype t w _ F D Y gen spec
      a u ra ru (traceKernelPointHom E L x)).2
    rw [deuring72_base_red B C (residue B) t mem compat E D r a res ra x] at e
    exact e
  obtain ⟨e,he⟩ := deuring72_neron_quotient r q hr hq ker
  have linear := deuring72_linear_surjective D _ Y spec e r hr (fun x => (he x).trans (comm x))
  refine ⟨B,inferInstance,inferInstance,⟨⟨i,Y,inferInstance,eq,α,graph,W,inferInstance,E,D,
    inferInstance,inferInstance,ge,sp,e,linear,β,rat,r,res,?_⟩⟩⟩
  intro x
  rw [he,he]
  exact (congrArg u (conj x)).trans (red _)

#print axioms deuring72_at_place_of_local_pair
end Q484.CrystalFull
