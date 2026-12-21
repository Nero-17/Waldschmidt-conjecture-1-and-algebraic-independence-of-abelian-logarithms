import Q484.CrystalFull.Descend72SliceQuotientN7
import Q484.CrystalFull.Descend72GroupN7
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve
set_option maxHeartbeats 1800000
theorem descend72SliceChosen23 {A F K k : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [NontriviallyNormedField F] [CompleteSpace F]
    [NormedField K] [NormedAlgebra F K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] [Field k] [DecidableEq k] [DecidableEq K] (j : A →+* F)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (j a)‖ < 1)
    (C : ValuationSubring K) (hC : ∀ x : K, x ∈ C ↔ ‖x‖ ≤ 1)
    (τ : ResidueField C ≃+* k) (t : C →+* k) [IsLocalHom t]
    (te : t = τ.toRingHom.comp (residue C))
    (i : A →+* C) (hi : ∀ a : A, (i a : K) = algebraMap F K (j a))
    (T : WeierstrassCurve A) (Y : WeierstrassCurve k) [Y.IsElliptic]
    (base : T.map (t.comp i) = Y)
    (W : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (he : W.map (residue _) = (T.map PowerSeries.C).map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue A)) w j = 0) → w = 0)
    (obstruction : ∀ v : Fin 5 → PowerSeries (ResidueField A),
      (∀ j, PowerSeries.constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift ((T.map PowerSeries.C).map (PowerSeries.map (residue A))) l PowerSeries.X → False) 
    (a : AddMonoid.End Y.toAffine.Point) (m : ℤ)
    (family : ∀ (f : PowerSeries A →+* C) [IsLocalHom f],
      (∀ b : A, f (PowerSeries.C b) = i b) →
      ∀ (U N : WeierstrassCurve C) [U.IsElliptic] [N.IsElliptic],
      U = sliceShift (T.map i) l (f PowerSeries.X) → N = W.map f →
      U.map t = Y → N.map t = Y →
          ∃ q : (U.map C.toSubring.subtype).toAffine.Point →+ (N.map C.toSubring.subtype).toAffine.Point,
          TraceRationalMap q ∧
          ∃ (u : (U.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point)
            (r : (N.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point),
            TracePointResidue (B := ↥C) C.toSubring.subtype t (U.map C.toSubring.subtype) Y u ∧
            TracePointResidue (B := ↥C) C.toSubring.subtype t (N.map C.toSubring.subtype) Y r ∧
            ∀ x, r (q x) = a (u x) + m • u x) :
      ∃ U N : WeierstrassCurve C, ∃ hu : U.IsElliptic, ∃ hn : N.IsElliptic,
        letI := hu
        letI := hn
        U.map t = Y ∧ N.map t = Y ∧
        ∃ (w : VariableChange C)
          (q : (U.map C.toSubring.subtype).toAffine.Point →+ (N.map C.toSubring.subtype).toAffine.Point),
          w.map t = 1 ∧ w • N = U ∧ TraceRationalMap q ∧
          ∀ (u : (U.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point)
            (r : (N.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point),
            TracePointResidue (B := ↥C) C.toSubring.subtype t (U.map C.toSubring.subtype) Y u →
            TracePointResidue (B := ↥C) C.toSubring.subtype t (N.map C.toSubring.subtype) Y r →
            ∀ x, r (q x) = a (u x) + m • u x := by
  refine descend72SliceQuotientN7 j hr C hC τ t te i hi T Y base W l he ht obstruction a m ?_
  intro f hf hc U N hU hN hs hn sy sd
  obtain ⟨q,rat,u,r,ru,rv,act⟩ := family f hc U N hs hn sy sd
  refine ⟨q,rat,?_⟩
  intro u' r' ru' rv' x
  rw [show r' (q x) = r (q x) from congrFun (TracePointResidue.unique C.toSubring.subtype t rv' rv) (q x),
      show u' x = u x from congrFun (TracePointResidue.unique C.toSubring.subtype t ru' ru) x]
  exact act x
#print axioms descend72SliceChosen23
end Q484.CrystalFull
