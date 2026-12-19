import Q484.Crystal.ExceptionNeroFirstCMPlaceNatPD
import Q484.Crystal.ExceptionNeroFirstCMShiftValSepN7
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency true

abbrev firstCMLevelRing {L : Type} [Field L] (B : ValuationSubring L) (n : ℕ) :=
  B ⧸ Ideal.span ({(3:B)^(n+1)} : Set B)

theorem firstCMLevelNil {L : Type} [Field L] (B : ValuationSubring L) (n : ℕ) :
    (3 : firstCMLevelRing B n)^(n+1)=0 := by
  let J := Ideal.span ({(3:B)^(n+1)} : Set B)
  have e : Ideal.Quotient.mk J ((3:B)^(n+1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [map_pow,map_ofNat] at e
  exact e

theorem firstCMLevelOne {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (B : ValuationSubring L) [CharP (ResidueField B) 3] (m : B)
    (layers : ∀ n : ℕ, (-3 : firstCMLevelRing B n) * algebraMap B (firstCMLevelRing B n) m = -3) :
    m = 1 := by
  apply mul_left_cancel₀ (show (-3 : B) ≠ 0 by norm_num)
  rw [mul_one]
  apply firstCMShiftValSepN7 B
  intro n
  rw [map_mul,map_neg,map_ofNat]
  exact layers n

theorem firstCMLevelNatPD {F L K H : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [CharZero K] [AddCommGroup H] [Module K H]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    (A : Matrix (Fin 2) (Fin 2) BV) :
    let v := σ ((-w-1)/2)
    let hv : v^2+v+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    let z := Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2
    ∀ (π : K), π^2=v-1 →
    (∀ n (h : (algebraMap BV (firstCMLevelRing BV n) z)^2 + algebraMap BV (firstCMLevelRing BV n) z + 1 = 0),
      letI := firstCMMapGood BV (algebraMap BV (firstCMLevelRing BV n)) _ h
      firstCMShiftReadN7 (algebraMap BV (firstCMLevelRing BV n) z) h (n+1) (firstCMLevelNil BV n)
        (A.map (algebraMap BV (firstCMLevelRing BV n)))) →
    letI := firstCMCurveEllipticN7 v hv
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∀ (cm : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology)
      (U : Module.End K H),
    let g := (traceTransportBasis W).equiv.trans cm.symm
    A.map (lift.comp BV.toSubring.subtype) = traceTransportRowMatrix
      (g.symm.toLinearMap.comp (U.comp g.toLinearMap)) →
    cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))) ∧
    cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))) := by
  exact firstCMPlaceNatPD BV σ lift hlift w hw (firstCMLevelRing BV)
    (firstCMShiftValSepN7 BV) (fun n => n+1) (firstCMLevelNil BV) A

#print axioms firstCMLevelNatPD
#print axioms firstCMLevelOne
end Q484.Crystal.NeroFirstCopy
