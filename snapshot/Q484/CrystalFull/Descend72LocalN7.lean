import Q484.CrystalFull.Deuring72FromLocal
import Q484.CrystalFull.Deuring72MilneCount
import Q484.CrystalFull.LiftRationalDefinition
import Q484.CrystalFull.LiftFinal
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
set_option maxHeartbeats 2200000

theorem descend72LocalN7 {K L : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L] [Algebra K L]
    (p : ℕ) (B : ValuationSubring K) (C : ValuationSubring L)
    (hb : B = C.comap (algebraMap K L)) [CharP (ResidueField B) p]
    [DecidableEq (ResidueField B)] [Infinite (ResidueField B)]
    (t : C →+* ResidueField B)
    (compat : ∀ a : B, t ⟨algebraMap K L (a : K),by
        exact (congrArg (fun D : ValuationSubring K => (a : K) ∈ D) hb).mp a.property⟩ = residue B a)
    (basis : Deuring72MilneBasis.{0} 0)
    (lift : ∀ (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a →
      (∀ n : ℤ, a ≠ (n : AddMonoid.End Y.toAffine.Point)) →
      ∃ U : WeierstrassCurve C, ∃ _ : U.IsElliptic, U.map t = Y ∧
        ∃ E : WeierstrassCurve L, ∃ he : E.IsElliptic, letI := he
        U.map C.toSubring.subtype = E ∧ IsAlgebraic ℚ E.j ∧
        ∃ r : E.toAffine.Point →+ Y.toAffine.Point,
          TracePointResidue (B := ↥C) C.toSubring.subtype t E Y r ∧
          ∃ b : AddMonoid.End E.toAffine.Point, TraceRationalMap b ∧
            ∀ x, r (b x) = a (r x))
    {k : Type} [Field k] (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (i : k →+* ResidueField B) (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
    (a : AddMonoid.End Y.toAffine.Point) (eq : V.map i = Y)
    (ns : ∀ n : ℤ, a ≠ (n : AddMonoid.End Y.toAffine.Point))
    (graph : represents Y (MvPolynomial.map i ∘ T) a) : AtSomePlace (K := K) p V T := by
  letI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  obtain ⟨U,hU,sy,E,he,ge,alg,r,hr,b,rb,red⟩ := lift Y a (rational_of_graph Y a _ graph) ns
  letI := hU
  letI := he
  have mem (x : K) : algebraMap K L x ∈ C ↔ x ∈ B := by rw [hb]; rfl
  have fj : E.j = (U.j : L) := by
    subst E
    rw [WeierstrassCurve.map_j]
    rfl
  exact deuring72_from_local p B C hb t mem compat V T i Y eq a graph U E ge sy U.j
    (fj ▸ alg) fj r hr b rb red (deuring72_milne_count basis)

#print axioms descend72LocalN7
end Q484.CrystalFull
