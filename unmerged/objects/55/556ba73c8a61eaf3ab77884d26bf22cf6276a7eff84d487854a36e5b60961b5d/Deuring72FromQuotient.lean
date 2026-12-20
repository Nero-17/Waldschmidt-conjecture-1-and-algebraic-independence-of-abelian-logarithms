import Q484.CrystalFull.Deuring72FromLocal
import Q484.CrystalFull.Deuring72QuotientAction
import Q484.CrystalFull.Deuring72Complex

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve
universe u

set_option maxHeartbeats 3000000 in
theorem deuring72_from_quotient
    {K L : Type u} {k : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K] [Infinite K]
    [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Infinite L] [Algebra K L] [Field k]
    (p : ℕ) (B : ValuationSubring K) (C : ValuationSubring L)
    (hb : B = C.comap (algebraMap K L)) [CharP (ResidueField B) p] [DecidableEq (ResidueField B)]
    [IsAlgClosed (ResidueField B)] [Infinite (ResidueField B)]
    (t : C →+* ResidueField B)
    (mem : ∀ x : K, algebraMap K L x ∈ C ↔ x ∈ B)
    (compat : ∀ a : B, t ⟨algebraMap K L (a : K),(mem _).mpr a.property⟩ = residue B a)
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* ResidueField B) (Y : WeierstrassCurve (ResidueField B))
    [Y.IsElliptic] (eq : V.map i = Y)
    (α : AddMonoid.End Y.toAffine.Point) (graph : represents Y (MvPolynomial.map i ∘ T) α)
    (U : WeierstrassCurve C) [U.IsElliptic] (F : WeierstrassCurve L) [F.IsElliptic]
    (gf : U.map C.toSubring.subtype = F) (sy : U.map t = Y)

    (u : F.toAffine.Point →+ Y.toAffine.Point)
    (ru : TracePointResidue (B := ↥C) C.toSubring.subtype t F Y u)
    (surj : Function.Surjective u)
    (ns : ∀ m : ℤ, α ≠ (m : AddMonoid.End Y.toAffine.Point))
    (D : WeierstrassCurve L) [D.IsElliptic]
    (r : D.toAffine.Point → Y.toAffine.Point)
    (rv : TracePointResidue (B := ↥C) C.toSubring.subtype t D Y r)
    (m : ℤ) (q : F.toAffine.Point →+ D.toAffine.Point) (rat : TraceRationalMap q)
    (act : ∀ x, r (q x) = α (u x) + m • u x)
    (w : VariableChange C) (ht : w.map t = 1)
    (he : w.map C.toSubring.subtype • D = F)
    [DecidableEq ℂ] (g : L ≃+* ℂ)
    (cm : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ n : ℤ, a ≠ (n : AddMonoid.End E.toAffine.Point)) →
        IsAlgebraic ℚ E.j)
    (count : TraceTorsionCount.{u} 0) :
    AtSomePlace (K := K) p V T := by
  obtain ⟨γ,rg,red⟩ := deuring72_quotient_action C t F D Y u r ru rv α m q rat act w ht he
  have nonscalar : ∀ n : ℤ, γ ≠ (n : AddMonoid.End F.toAffine.Point) := by
    intro n hn
    apply ns n
    ext y
    obtain ⟨x,rfl⟩ := surj y
    rw [← red, hn, AddMonoid.End.intCast_apply, map_zsmul, AddMonoid.End.intCast_apply]
  have hj := deuring72_complex g F γ rg nonscalar cm
  have fj : F.j = (U.j : L) := by
    subst F
    rw [WeierstrassCurve.map_j]
    rfl
  exact deuring72_from_local p B C hb t mem compat V T i Y eq α graph U F gf sy U.j
    (fj ▸ hj) fj u ru γ rg red count

#print axioms deuring72_from_quotient
end Q484.CrystalFull
