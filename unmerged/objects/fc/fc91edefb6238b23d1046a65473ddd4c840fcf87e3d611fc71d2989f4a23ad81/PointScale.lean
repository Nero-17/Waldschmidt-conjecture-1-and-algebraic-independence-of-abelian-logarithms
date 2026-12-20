import Q484.HeightFull.PointCoordinates
import Q484.HeightFull.PointTransport
import Q484.HeightFull.PointRatios
import Q484.HeightFull.BiextensionFrame
import Q484.Mixed.Divisible
import Q484.SignedFull.PoincareFullScale
import Q484.HeightFull.PoincareModels
import Q484.HeightFull.SingleKernel
import Q484.HeightFull.TowerDivision
import Q484.HeightFull.Tower
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem point_frames
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (D : PointBiextension El L)
    (rigid : ∀ h z, D.trivial (D.sum 0 0 0 h z) =
      D.trivial z.val.1 + D.trivial z.val.2)
    (iso : ∀ j : PairIndex I, D.H (weierstrassBasePoint W L (P j.val.2)) ≃+ fieldRows (S j) L)
    (fi : ∀ j m, (iso j (D.j _ m)).toMul = unitPoint K L Unit (fun _ => m) ≫ incl j)
    (fp : ∀ j y, identify (mapFieldPoints (f j) (iso j y)) = D.π _ y)
    (ρ : ∀ l : Nat.Primes, D.Transport (weierstrassKernel W L l.val))
    (nat : ∀ (l : Nat.Primes) (g : weierstrassKernel W L l.val) (j : PairIndex I)
      (q : PullIndex l.val (weierstrassBasePoint W L (P j.val.2))) (y : D.H q.val),
      iso j (D.power l.val _ _ (pullIndexTranslate l.val _
        (weierstrassKernel_base W L l.val (P j.val.2)) g q).property ((ρ l).act g _ y)) =
      g • iso j (D.power l.val _ _ q.property y))
    (quasi : ℤ × ℤ →+ ℂ)
    (V : D.Coordinates (complexPointEmbedding W L) exp Λ quasi)
    (legendre : quasi (1,0) * Λ (0,1) - quasi (0,1) * Λ (1,0) =
      2 * Real.pi * Complex.I * E 0 1) :
    ∀ incMap : ∀ j, Additive Lˣ →+ fieldRows (S j) L,
      (∀ j z, (incMap j z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl j) →
      let div := divisionOfPeriods W exp Λ hexp hinj exactness
      let tower := markedDivisionTower W P div
      let start := markedDivisionTower_start W P div
      let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
      ∀ᶠ l : Nat.Primes in Filter.cofinite,
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    ∃
    (e : killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ v, e v v = 0)
    (comparison : ∀ (x y : killedBy l.val El),
      x.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 0 →
      y.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 1 →
      algebraMap L ℂ ((e x y).val.toMul : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e v w) =
      e (torsionTranslate l.val g v) (torsionTranslate l.val g w)),
    Nonempty (∀ j : PairIndex I, BiextensionFibres l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (π j) e) := by
  intro incMap hinc
  dsimp only
  apply Eventually.of_forall
  intro l
  have diag (a : killedBy l.val El) : D.Ratio l.val a a 0 := by
    obtain ⟨z,hz⟩ := hexp (complexPointEmbedding W L a.val)
    have hz₀ : exp (l.val • z) = 0 := by
      rw [map_nsmul,hz,← map_nsmul,show l.val • a.val = 0 from a.property,map_zero]
    obtain ⟨v,hv⟩ := (exactness _).mp hz₀
    have h : complexPointEmbedding W L a.val = exp (Λ v / l.val) := by
      rw [hv,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr l.property.ne_zero),hz]
    exact D.cover_diag _ a (PointBiextension.cover_of_coordinates V _ l.property.ne_zero a a v v h h)
  have div : Function.Surjective (fun m : Additive Lˣ => l.val • m) := by
    intro x
    obtain ⟨y,hy⟩ := Q484.Mixed.unit_pow_onto l.val l.property.pos x.toMul
    exact ⟨Additive.ofMul y,congrArg Additive.ofMul hy⟩
  obtain ⟨e,ratio⟩ := D.pointRatios l.val div rigid
  refine ⟨e,fun a => Subtype.ext (D.ratio_unique l.val a a (ratio a a) (diag a)),
    ?_,D.equivariant l.val (ρ l) e ratio,⟨fun j => ?_⟩⟩
  · intro x y hx hy
    suffices hc : D.Cover l.val y x (Λ (1,0)) (Λ (0,1)) (quasi (1,0)) (quasi (0,1)) by
      obtain ⟨m,hm,he⟩ := D.cover_basis l.val y x hc (E 0 1) legendre
      rw [D.ratio_unique l.val y x (ratio y x) hm]
      exact he
    apply PointBiextension.cover_of_coordinates V l.val l.property.ne_zero y x (1,0) (0,1)
    · rw [hy,periodTower_complex,zero_add,pow_one,Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,
        div_eq_mul_inv,mul_comm]
      rfl
    · rw [hx,periodTower_complex,zero_add,pow_one,Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,
        div_eq_mul_inv,mul_comm]
      rfl
  · let q : PullIndex l.val (weierstrassBasePoint W L (P j.val.2)) :=
      ⟨markedDivisionTower W P (divisionOfPeriods W exp Λ hexp hinj exactness) l 0 j.val.2,
        markedDivisionTower_start W P _ l j.val.2⟩
    exact D.fibres l.val _ q _ (incMap j) _ e (iso j)
      (fun m => Additive.toMul.injective ((fi j m).trans (hinc j m).symm)) (fp j)
      (fun g => (ρ l).act g q.val) (fun g y => ((ρ l).base g _ y).symm)
      (fun g => nat l g j q) ratio

end Q484.Height



