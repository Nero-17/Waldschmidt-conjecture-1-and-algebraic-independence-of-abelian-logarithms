import Q484.CrystalFull.Deuring72FromRoot
import Q484.CrystalFull.Deuring72GroupAction
import Q484.CrystalFull.Deuring72RedEquiv

open CategoryTheory.Limits CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve Cardinal

set_option maxHeartbeats 5200000 in
theorem deuring72_from_group
    {K L : Type} {k : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K] [Infinite K]
    [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Infinite L] [Algebra K L] [Field k]
    (p : ℕ) (B : ValuationSubring K) (C : ValuationSubring L)
    (hb : B = C.comap (algebraMap K L)) [CharP (ResidueField B) p] [DecidableEq (ResidueField B)]
    [IsAlgClosed (ResidueField B)] [Infinite (ResidueField B)]
    (t : C →+* ResidueField B) [IsLocalHom t]
    (mem : ∀ x : K, algebraMap K L x ∈ C ↔ x ∈ B)
    (compat : ∀ a : B, t ⟨algebraMap K L (a : K),(mem _).mpr a.property⟩ = residue B a)
    (V : WeierstrassCurve k) (G : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* ResidueField B) (Y : WeierstrassCurve (ResidueField B))
    [Y.IsElliptic] (eq : V.map i = Y)
    (α : AddMonoid.End Y.toAffine.Point) (graph : represents Y (MvPolynomial.map i ∘ G) α)
    (U : WeierstrassCurve C) [U.IsElliptic] (F : WeierstrassCurve L) [F.IsElliptic]
    (gf : U.map C.toSubring.subtype = F) (sy : U.map t = Y)

    (τ : ResidueField C ≃+* ResidueField B) (te : t = τ.toRingHom.comp (residue C))
    (ns : ∀ m : ℤ, α ≠ (m : AddMonoid.End Y.toAffine.Point))
    (D : WeierstrassCurve L) [D.IsElliptic]
    (N : WeierstrassCurve C) [N.IsElliptic]
    (gd : N.map C.toSubring.subtype = D) (sd : N.map t = Y)
    (n : ℤ)
    {X T : Scheme.{0}} (j : Spec (.of U.toAffine.CoordinateRing) ⟶ X)
    (l : Spec (.of N.toAffine.CoordinateRing) ⟶ T) [IsOpenImmersion j] [IsOpenImmersion l]
    (m : X ⟶ T) (b : T ⟶ Spec (.of ↥C))
    (hj : j ≫ m ≫ b = Spec.map (CommRingCat.ofHom (algebraMap C U.toAffine.CoordinateRing)))
    (hl : l ≫ b = Spec.map (CommRingCat.ofHom (algebraMap C N.toAffine.CoordinateRing)))
    (o : Spec (.of ↥C) ⟶ X) (o' : Spec (.of ↥C) ⟶ T)
    (ho : Disjoint (Set.range o) (Set.range j))
    (ho' : Disjoint (Set.range o') (Set.range l))
    [IsClosedImmersion o'] (cover : Set.range o' ∪ Set.range l = Set.univ)
    (sectionO : o' ≫ b = 𝟙 _) (zero : o ≫ m = o')
    (μ : pullback (m ≫ b) (m ≫ b) ⟶ X) (ν : pullback b b ⟶ T)
    (square : μ ≫ m = traceCurveSquare (m ≫ b) b m rfl ≫ ν)
    (source : ∀ P Q,
      (traceCanonicalChart C.toSubring.subtype U.toAffine j F gf.symm o ho).point (P+Q) =
        traceCurveAddition (m ≫ b) μ
          ((traceCanonicalChart C.toSubring.subtype U.toAffine j F gf.symm o ho).point P)
          ((traceCanonicalChart C.toSubring.subtype U.toAffine j F gf.symm o ho).point Q))
    (target : ∀ P Q,
      (traceCanonicalChart C.toSubring.subtype N.toAffine l D gd.symm o' ho').point (P+Q) =
        traceCurveAddition b ν
          ((traceCanonicalChart C.toSubring.subtype N.toAffine l D gd.symm o' ho').point P)
          ((traceCanonicalChart C.toSubring.subtype N.toAffine l D gd.symm o' ho').point Q))
    (spec : ∀ P, (traceCanonicalChart t U.toAffine j Y sy.symm o ho).point P ≫ m =
      (traceCanonicalChart t N.toAffine l Y sd.symm o' ho').point (α P + n • P))
    {A R : Type*} [CommRing A] [CommRing R] [IsLocalRing R]
    (ρ : R →+* C) (π : ResidueField R →+* ResidueField B)
    (comm : t.comp ρ = π.comp (residue R))
    (W : WeierstrassCurve (PowerSeries A)) (T₀ : WeierstrassCurve A)
    (a : Fin 5) (g : PowerSeries A →+* R) (e : VariableChange R)
    (shift : e • W.map g = sliceShift ((T₀.map PowerSeries.C).map g) a (g PowerSeries.X))
    (origin : e.map (residue R) = 1)
    (src : U = (sliceShift ((T₀.map PowerSeries.C).map g) a (g PowerSeries.X)).map ρ)
    (tgt : D = ((W.map g).map ρ).map C.toSubring.subtype)
    [DecidableEq ℂ] (card : #L = Cardinal.continuum)
    (cm : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ n : ℤ, a ≠ (n : AddMonoid.End E.toAffine.Point)) →
        IsAlgebraic ℚ E.j)
    (count : TraceTorsionCount.{0} 0) :
    AtSomePlace (K := K) p V G := by
  obtain ⟨u,surj,ru⟩ := deuring72_red_equiv C τ U F Y gf (te ▸ sy)
  obtain ⟨r,_,rv⟩ := deuring72_red_equiv C τ N D Y gd (te ▸ sd)
  rw [← te] at ru rv
  let β := α + (n : AddMonoid.End Y.toAffine.Point)
  have evalβ (x : Y.toAffine.Point) : β x = α x + n • x := by
    change α x + (n : AddMonoid.End Y.toAffine.Point) x = _
    rw [AddMonoid.End.intCast_apply]
  have hn : β ≠ 0 := by
    intro h
    apply ns (-n)
    ext x
    have hx := DFunLike.congr_fun h x
    change α x + (n : AddMonoid.End Y.toAffine.Point) x = 0 at hx
    rw [AddMonoid.End.intCast_apply] at hx
    rw [AddMonoid.End.intCast_apply, neg_smul]
    exact eq_neg_of_add_eq_zero_left hx
  obtain ⟨q,rat,act⟩ := deuring72_group_action C t F D Y u r ru rv surj β hn
    U.toAffine N.toAffine gf.symm gd.symm sy.symm sd.symm j l m b hj hl o o' ho ho'
    cover sectionO zero μ ν square source target (by
      intro P
      rw [evalβ]
      exact spec P)
  refine deuring72_from_root p B C hb t mem compat V G i Y eq α graph U F gf sy u ru surj
    ns D r rv n q rat ?_ ρ π comm W T₀ a g e shift origin src tgt card cm count
  intro x
  exact (act x).trans (evalβ (u x))

#print axioms deuring72_from_group
end Q484.CrystalFull


