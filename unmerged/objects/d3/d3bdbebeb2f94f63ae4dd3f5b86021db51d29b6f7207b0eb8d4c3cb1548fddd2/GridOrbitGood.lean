import Q484.HeightFull.GridOrbitBound
namespace Q484.Height
open Q484.Crystal Q484.HeightDisk SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {D K L : Type} [Field D] [Field K] [CharZero K] [DecidableEq K] [Algebra D K]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (C₀ : WeierstrassCurve.Affine D) [(C₀.baseChange K).IsElliptic]
    (M : WeierstrassCurve K) [M.IsElliptic] (g : K →+* L)
    (h1 : (C₀.baseChange K).a₁ = 0) (h2 : (C₀.baseChange K).a₂ = 0)
    (h3 : (C₀.baseChange K).a₃ = 0) (h4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (h6 : (C₀.baseChange K).a₆ = -M.c₆/864)

include h1 h2 h3 h4 h6
open MarkedProjection
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
    {J : I → Type} [∀ i, Fintype (J i)]

theorem gridOrbitGood (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1)
    (H : AddSubgroup (M.map g).toAffine.Point)
    (mem : ∀ P : (M.map g).toAffine.Point, P ∈ H ↔ P = 0 ∨
      ∃ (x y : L) (h : (M.map g).toAffine.Nonsingular x y), P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖)
    (e : Fin d ≃ Col I (PairIndex I)) (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N U ≃+ ZMod N × ZMod N) (base : E →+ (I → B)) (t : U →+ B)
    (pts : ∀ i, J i → B) (aff : B →+ Point (C₀.baseChange K)) (y : Fin d → ZMod N)
    (hy : y ∉ hpOrbitBallBad e Q basis β base t pts
      (H.comap ((jetPointMap M g).comp
        ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff)))) :
    let a := hpOrbitInput Q basis β e (Multiplicative.ofAdd y)
    let P := combined (base a.2.1) (fun s i => t (a.2.2 s i))
    Good (K := Labels J) (fun i => aff (P i)) (fun i j => aff (marks pts i j)) ∧
    ∀ i, aff (P i) ≠ 0 ∧ ‖g (gridAffineX C₀ (aff (P i)))‖ < (p:ℝ)^12 ∧
      ∀ j, aff (P i) + aff (marks pts i j) ≠ 0 ∧ aff (P i) - aff (marks pts i j) ≠ 0 ∧ ‖g (gridAffineX C₀ (aff (P i) + aff (marks pts i j)))‖ < (p:ℝ)^12 ∧
           ‖g (gridAffineX C₀ (aff (P i) - aff (marks pts i j)))‖ < (p:ℝ)^12 := by
  intro a P
  have nz (i) (r : B) (hr : r ∈ orbitDeleted pts i) : aff (P i-r) ≠ 0 := by
    intro he
    apply hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,r,hr,?_⟩
    change jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm (aff (P i-r))) ∈ H
    rw [he,map_zero,map_zero]
    exact H.zero_mem
  have bound := gridOrbitBound C₀ M g h1 h2 h3 h4 h6 p a1 a2 H mem e Q basis β base t pts aff y hy
  have good : Good (K := Labels J) (fun i => aff (P i)) (fun i j => aff (marks pts i j)) := by
    intro i
    have h0 : (0:B) ∈ orbitDeleted pts i := by cases i <;> simp [orbitDeleted]
    refine ⟨by simpa only [sub_zero] using nz i 0 h0,?_⟩
    intro j
    have hr : marks pts i j ∈ orbitDeleted pts i ∧ -marks pts i j ∈ orbitDeleted pts i := by
      cases i with
      | inr k => exact Empty.elim j
      | inl k =>
        rw [orbitDeleted_mem,orbitDeleted_mem]
        exact ⟨.inr ⟨j,.inl rfl⟩,.inr ⟨j,.inr rfl⟩⟩
    exact ⟨by simpa only [ne_eq,map_sub,sub_eq_zero] using nz i _ hr.1,
      by simpa only [ne_eq,map_sub,map_neg,sub_eq_zero] using nz i _ hr.2⟩
  refine ⟨good,fun i => ⟨(good i).1,(bound i).1,fun j => ?_⟩⟩
  exact ⟨fun he => ((good i).2 j).2 (eq_neg_of_add_eq_zero_left he),
    fun he => ((good i).2 j).1 (sub_eq_zero.mp he),(bound i).2 j⟩
#print axioms gridOrbitGood
end Q484.Height

