import Q484.CrystalFull.TransportArrowScheme
import Q484.CrystalFull.TransportFiniteResidue
import Q484.SingleCrystal.TransportPowerKill
namespace Q484.CrystalFull
open Q484.Crystal Q484.SingleCrystal IsLocalRing Metric Filter
variable {p r : ℕ} [Fact p.Prime] (D : Type*) [NormedField D] [CharZero D]
    [IsUltrametricDist D] [NormedAlgebra ℚ_[p] D] [FiniteDimensional ℚ_[p] D]
local notation "O" => traceTransportBall D
local notation "J" => Ideal.span {(p:O)}
set_option maxHeartbeats 1800000
include ‹NormedAlgebra ℚ_[p] D› ‹FiniteDimensional ℚ_[p] D› in
theorem transportArrowFinite : Finite (O ⧸ J) := by
  classical
  letI : ProperSpace D := FiniteDimensional.proper ℚ_[p] D
  have pos : 0 < ‖(p:D)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : D) 1).elim_finite_subcover
    (fun x : O => ball (x : D) ‖(p:D)‖) (fun _ => isOpen_ball) (by
      intro x hx
      have h : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hx
      exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,mem_ball_self pos⟩)
  refine Finite.of_surjective (fun x : ↥s => Ideal.Quotient.mk J x.val) ?_
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : (x : D) ∈ closedBall (0 : D) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact x.property
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
  refine ⟨⟨y,hy⟩,Eq.symm (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_))⟩
  have hdiv : ((x:D)-(y:D)) / (p:D) ∈ O := by
    change ‖((x:D)-(y:D)) / (p:D)‖ ≤ 1
    rw [norm_div,div_le_one pos]
    rw [mem_ball,dist_eq_norm] at hxy
    exact hxy.le
  refine ⟨⟨_,hdiv⟩,?_⟩
  apply Subtype.ext
  rw [Subring.coe_mul, Subring.coe_natCast]
  change (x:D)-(y:D) = (p:D)*(((x:D)-(y:D)) / (p:D))
  rw [mul_comm,div_mul_cancel₀ _ (norm_pos_iff.mp pos)]

theorem transportArrowFiniteFactor (hq : 1 < p^r) :
    ∃ red : (O ⧸ J) →+* ResidueField O,
      (∀ x, red (Ideal.Quotient.mk J x) = residue O x) ∧
      ∀ᶠ m : ℕ in atTop, ∃ sec : ResidueField O →+* (O ⧸ J),
        ∀ x, sec (red x) = x ^ (p^(r*m)) := by
  haveI : CharP (ResidueField O) p := (transport_finite_residue p D).2
  haveI : Finite (O ⧸ J) := transportArrowFinite (p:=p) D
  have hp : (p : O ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have kle : J ≤ RingHom.ker (residue O) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero]
  let red := Ideal.Quotient.lift J (residue O) (fun _ h => kle h)
  have sur : Function.Surjective red := by
    intro z
    obtain ⟨x,rfl⟩ := residue_surjective z
    exact ⟨Ideal.Quotient.mk J x,rfl⟩
  refine ⟨red,fun _ => rfl,?_⟩
  have kill : ∀ᶠ m : ℕ in atTop, ∀ x : O ⧸ J, red x = 0 → x^(p^(r*m)) = 0 := by
    refine eventually_all.mpr fun x => ?_
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    by_cases h : residue O y = 0
    · have sm := (jetModelBall_residue_zero_iff y).mp h
      filter_upwards [transportPowerKillBall (Fact.out : p.Prime) hq y 0
        (by simpa using sm)] with m hm
      intro _
      rw [pow_mul,← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
        simpa only [zero_pow (pow_ne_zero m (Nat.ne_of_gt (zero_lt_one.trans hq))),sub_zero] using hm)
    · exact Eventually.of_forall fun _ e => (h e).elim
  filter_upwards [kill] with m hm
  let e := RingHom.quotientKerEquivOfSurjective sur
  let g := Ideal.Quotient.lift (RingHom.ker red) (transportArrowPower (r*m) _ hp)
    (fun x h => hm x h)
  refine ⟨g.comp e.symm.toRingHom,fun x => ?_⟩
  change g (e.symm (e (Ideal.Quotient.mk (RingHom.ker red) x))) = _
  rw [e.symm_apply_apply]
  rfl
#print axioms transportArrowFiniteFactor
end Q484.CrystalFull
