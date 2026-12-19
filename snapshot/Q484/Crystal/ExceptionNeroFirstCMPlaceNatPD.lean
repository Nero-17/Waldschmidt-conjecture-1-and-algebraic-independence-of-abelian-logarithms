import Q484.Crystal.ExceptionNeroFirstCMPlaceModel
import Q484.Crystal.ExceptionNeroFirstCMShiftNatPDN7
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

theorem firstCMMapRoot {O R : Type} [CommRing O] [CommRing R] (f : O →+* R)
    (z : O) (hz : z^2+z+1=0) : (f z)^2 + f z + 1 = 0 := by
  simpa only [map_add,map_pow,map_one,map_zero] using congrArg f hz

theorem firstCMMapGood {L R : Type} [Field L] [CommRing R]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3] (f : BV →+* R)
    (z : R) (hz : z^2+z+1=0) : (firstCMCurve z).IsElliptic := by
  constructor
  rw [firstCMCurveDeltaN7 z hz]
  have hu : IsUnit (16 : BV) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit (16 : BV)).mp
    rw [map_ofNat]
    have h : (3 : ResidueField BV) = 0 := by simpa using (CharP.cast_eq_zero (ResidueField BV) 3)
    have h16 : (16 : ResidueField BV) = 1 := by linear_combination 5 * h
    rw [h16]
    exact one_ne_zero
  simpa only [map_ofNat] using hu.map f

theorem firstCMPlaceNatPD {F L K H : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero K] [AddCommGroup H] [Module K H]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, Algebra BV (R n)]
    (sep : ∀ x y : BV, (∀ n, algebraMap BV (R n) x = algebraMap BV (R n) y) → x = y)
    (a : ℕ → ℕ) (ha : ∀ n, (3:R n)^(a n)=0)
    (A : Matrix (Fin 2) (Fin 2) BV) :
    let v := σ ((-w-1)/2)
    let hv : v^2+v+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    let z := Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2
    ∀ (π : K), π^2=v-1 →
    (∀ n (h : (algebraMap BV (R n) z)^2 + algebraMap BV (R n) z + 1 = 0),
      letI := firstCMMapGood BV (algebraMap BV (R n)) _ h
      firstCMShiftReadN7 (algebraMap BV (R n) z) h (a n) (ha n)
        (A.map (algebraMap BV (R n)))) →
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
  intro v hv z π hp read
  letI : Algebra BV K := (lift.comp BV.toSubring.subtype).toAlgebra
  have ev : algebraMap BV K z = v :=
    (Classical.choose_spec (firstCMPlaceModel BV σ lift hlift w hw).2.2).1
  have hz : z^2+z+1=0 := by
    apply Subtype.ext
    apply lift.injective
    change lift ((z : L)^2 + (z : L) + 1) = lift 0
    change lift (z : L) = v at ev
    rw [map_add,map_add,map_pow,map_one,map_zero,ev]
    exact hv
  letI := firstCMMapGood BV (RingHom.id BV) z hz
  letI := firstCMCurveEllipticN7 v hv
  let u := fun n => algebraMap BV (R n) z
  have hu : ∀ n, (u n)^2+u n+1=0 := fun n => firstCMMapRoot (algebraMap BV (R n)) z hz
  letI : ∀ n, (firstCMCurve (u n)).IsElliptic :=
    fun n => firstCMMapGood BV (algebraMap BV (R n)) (u n) (hu n)
  exact firstCMShiftNatPDN7 z hz v π hv ev hp R sep u hu (fun _ => rfl) A a ha
    (fun n => read n (hu n))

#print axioms firstCMPlaceNatPD
end Q484.Crystal.NeroFirstCopy
