import Q484.CrystalFull.Deuring72LocalLift
import Q484.CrystalFull.Deuring72EndDescent

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve
universe u

set_option maxHeartbeats 2500000 in
theorem deuring72_from_local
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
    (j : C) (hj : IsAlgebraic ℚ (j : L)) (fj : F.j = (j : L))
    (u : F.toAffine.Point →+ Y.toAffine.Point)
    (ru : TracePointResidue (B := ↥C) C.toSubring.subtype t F Y u)
    (γ : AddMonoid.End F.toAffine.Point) (rg : TraceRationalMap γ)
    (red : ∀ x, u (γ x) = α (u x))
    (count : TraceTorsionCount.{u} 0) :
    AtSomePlace (K := K) p V T := by
  refine deuring72_of_algebraic_local_lift p B C hb t mem compat V T i Y eq α graph
    U F gf sy j hj fj u ru γ rg red ?_
  intro E _ b rb
  exact deuring72_end_descent count E b rb

#print axioms deuring72_from_local
end Q484.CrystalFull
