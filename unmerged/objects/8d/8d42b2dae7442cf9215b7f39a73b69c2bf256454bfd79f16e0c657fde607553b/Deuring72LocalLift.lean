import Q484.CrystalFull.Deuring72LocalPair
import Q484.CrystalFull.Deuring72LocalRed
import Q484.CrystalFull.Deuring72CMConjugate
import Q484.CrystalFull.Deuring72BaseModel

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve

set_option maxHeartbeats 3000000 in
theorem deuring72_of_algebraic_local_lift
    {K L k : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K] [Infinite K]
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
    (desc : ∀ (E : WeierstrassCurve K) [E.IsElliptic]
      (b : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point), TraceRationalMap b →
      ∃ β : AddMonoid.End E.toAffine.Point, TraceRationalMap β ∧
        ∀ x, traceKernelPointHom E L (β x) = b (traceKernelPointHom E L x)) :
    AtSomePlace (K := K) p V T := by
  subst B
  let B := C.comap (algebraMap K L)
  obtain ⟨_, W, hW, _, _, iso⟩ := deuring72_local_model (algebraMap K L) C j hj
  let E := W.map B.toSubring.subtype
  let D := W.map (residue B)
  obtain ⟨v,hv⟩ := iso F fj
  have gen : v • E.map (algebraMap K L) = F := by
    dsimp only [E]
    rw [WeierstrassCurve.map_map]
    exact hv
  obtain ⟨e,he,_,_,conj⟩ := deuring72_conjugate_rational (E.map (algebraMap K L)) v F gen
  obtain ⟨b,hb,comm,_⟩ := conj γ rg
  obtain ⟨β,rat,act⟩ := desc E b hb
  obtain ⟨r,_,res⟩ := trace_valuation_reduction_of_model B W E D rfl rfl
  let A := W.map (deuring72_inclusion C (algebraMap K L))
  obtain ⟨_,ga,sa⟩ := deuring72_base_model C (algebraMap K L) t compat W E D rfl rfl
  obtain ⟨a,ra⟩ := deuring72_local_red C t A (E.map (algebraMap K L)) D ga sa
  refine deuring72_at_place_of_local_pair p B C t mem compat V T i Y eq α graph W A U E F D
    rfl rfl ga sa gf sy v gen r a u res ra ru β rat γ ?_ red
  intro x
  rw [← he, ← he, act, comm]

#print axioms deuring72_of_algebraic_local_lift
end Q484.CrystalFull
