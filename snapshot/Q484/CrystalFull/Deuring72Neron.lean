import Q484.CrystalFull.LiftSomePlace

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

/-- Descend the generic identification on points via the two reduction
maps. The reverse kernel implication is needed for injectivity. -/
theorem deuring72_neron_quotient {G D Y : Type*}
    [AddCommGroup G] [AddCommGroup D] [AddCommGroup Y]
    (r : G →+ D) (q : G →+ Y) (hr : Function.Surjective r)
    (hq : Function.Surjective q) (kernel : ∀ x, r x = 0 ↔ q x = 0) :
    ∃ e : D ≃+ Y, ∀ x, e (r x) = q x := by
  classical
  choose s hs using hr
  have fibres (x y : G) : r x = r y ↔ q x = q y := by
    simpa only [map_sub, sub_eq_zero] using kernel (x - y)
  have desc (x : G) : q (s (r x)) = q x := (fibres _ _).mp (hs _)
  let f : D →+ Y :=
    { toFun := fun d => q (s d)
      map_zero' := (kernel _).mp (hs 0)
      map_add' := by
        intro d d'
        change q (s (d + d')) = q (s d) + q (s d')
        rw [← map_add]
        apply (fibres _ _).mp
        rw [hs, map_add, hs, hs] }
  have inj : Function.Injective f := by
    intro d d' h
    exact (hs d).symm.trans (((fibres (s d) (s d')).mpr h).trans (hs d'))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨r x, desc x⟩
  exact ⟨AddEquiv.ofBijective f ⟨inj,sur⟩, desc⟩

set_option maxHeartbeats 1200000 in
theorem deuring72_neron_at_place
    {K k : Type*} [Field K] [DecidableEq K] [Field k]
    (p : ℕ) (B : ValuationSubring K) [hp : CharP (ResidueField B) p]
    [d : DecidableEq (ResidueField B)]
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* ResidueField B) (Y : WeierstrassCurve (ResidueField B))
    [hy : Y.IsElliptic] (eq : V.map i = Y)
    (α : AddMonoid.End Y.toAffine.Point)
    (graph : represents Y (MvPolynomial.map i ∘ T) α)
    (W : WeierstrassCurve B) (good : W.IsElliptic)
    (E : WeierstrassCurve K) (D : WeierstrassCurve (ResidueField B))
    [he : E.IsElliptic] [hd : D.IsElliptic]
    (ge : W.map B.toSubring.subtype = E) (sp : W.map (residue B) = D)
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (res : TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r)
    (q : E.toAffine.Point →+ Y.toAffine.Point)
    (hr : Function.Surjective r) (hq : Function.Surjective q)
    (kernel : ∀ x, r x = 0 ↔ q x = 0)
    (coords : ∀ e : D.toAffine.Point ≃+ Y.toAffine.Point,
      (∀ x, e (r x) = q x) → traceLinearCoords e)
    (β : AddMonoid.End E.toAffine.Point) (m : ℤ)
    (rat : TraceRationalMap (β - (m : AddMonoid.End E.toAffine.Point)))
    (shift : ∀ x, q (β x) = α (q x) + m • q x) :
    AtSomePlace (K := K) p V T := by
  obtain ⟨e,comm⟩ := deuring72_neron_quotient r q hr hq kernel
  refine ⟨B,hp,d,⟨⟨i,Y,hy,eq,α,graph,W,good,E,D,he,hd,ge,sp,e,coords e comm,
    β - (m : AddMonoid.End E.toAffine.Point),rat,r,res,?_⟩⟩⟩
  intro x
  rw [comm, comm]
  change q (β x - (m : AddMonoid.End E.toAffine.Point) x) = _
  rw [AddMonoid.End.intCast_apply, map_sub, map_zsmul, shift, add_sub_cancel_right]

#print axioms deuring72_neron_quotient
#print axioms deuring72_neron_at_place

end Q484.CrystalFull
