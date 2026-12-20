import Q484.CrystalFull.Deuring72FromQuotient
import Q484.CrystalFull.Deuring72ComplexEquiv
import Q484.CrystalFull.Deuring72ChangeAtRoot

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve Cardinal

set_option maxHeartbeats 3200000 in
theorem deuring72_from_root
    {K L : Type} {k : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K] [Infinite K]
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
    {A R : Type*} [CommRing A] [CommRing R] [IsLocalRing R]
    (ρ : R →+* C) (π : ResidueField R →+* ResidueField B)
    (comm : t.comp ρ = π.comp (residue R))
    (W : WeierstrassCurve (PowerSeries A)) (T₀ : WeierstrassCurve A)
    (l : Fin 5) (g : PowerSeries A →+* R) (e : VariableChange R)
    (shift : e • W.map g = sliceShift ((T₀.map PowerSeries.C).map g) l (g PowerSeries.X))
    (origin : e.map (residue R) = 1)
    (source : U = (sliceShift ((T₀.map PowerSeries.C).map g) l (g PowerSeries.X)).map ρ)
    (target : D = ((W.map g).map ρ).map C.toSubring.subtype)
    [DecidableEq ℂ] (card : #L = Cardinal.continuum)
    (cm : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ n : ℤ, a ≠ (n : AddMonoid.End E.toAffine.Point)) →
        IsAlgebraic ℚ E.j)
    (count : TraceTorsionCount.{0} 0) :
    AtSomePlace (K := K) p V T := by
  obtain ⟨iso⟩ := deuring72_complex_equiv L card
  obtain ⟨ht,he⟩ := deuring72_change_at_root C ρ t π comm W T₀ l g e shift origin
  have he' : (e.map ρ).map C.toSubring.subtype • D = F := by
    rw [target, he, ← source, gf]
  exact deuring72_from_quotient p B C hb t mem compat V T i Y eq α graph U F gf sy u ru
    surj ns D r rv m q rat act (e.map ρ) ht he' iso cm count

#print axioms deuring72_from_root
end Q484.CrystalFull
