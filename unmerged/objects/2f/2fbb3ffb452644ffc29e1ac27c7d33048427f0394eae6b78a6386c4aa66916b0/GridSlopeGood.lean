import Q484.HeightFull.GridOrbitGood
import Q484.HeightFull.HpSlopeWindow
import Q484.HeightFull.MarkedUnitMapWindow
import Q484.HeightFull.MarkedUnitPairClear
import Q484.HeightFull.MarkedCurvePoints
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
open MarkedProjection MarkedUnit Q484.HeightFull
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
    {J : I → Type} [∀ i, Fintype (J i)]

theorem gridSlopeGood (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (a1 : ‖g M.a₁‖ ≤ 1) (a2 : ‖g M.a₂‖ ≤ 1)
    (H : AddSubgroup (M.map g).toAffine.Point)
    (mem : ∀ P : (M.map g).toAffine.Point, P ∈ H ↔ P = 0 ∨
      ∃ (x y : L) (h : (M.map g).toAffine.Nonsingular x y), P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖)
    (e : Fin d ≃ Col I (PairIndex I)) (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N U ≃+ ZMod N × ZMod N) (base : E →+ (I → B)) (t : U →+ B)
    (pts : ∀ i, J i → B) (aux : ∀ i, J i → Fin 3 → B) (aff : B →+ Point (C₀.baseChange K)) (y : Fin d → ZMod N)
    (hy : y ∉ hpWindowBallBad e Q basis β base t (hpSlopeWindow pts aux)
      (H.comap ((jetPointMap M g).comp
        ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff)))) :
    let a := hpOrbitInput Q basis β e (Multiplicative.ofAdd y)
    let P := combined (base a.2.1) (fun s i => t (a.2.2 s i))
    Good (K := Labels J) (fun i => aff (P i)) (fun i j => aff (marks pts i j)) ∧
    (∀ i, aff (P i) ≠ 0 ∧ ‖g (markedX (aff (P i)))‖ < (p:ℝ)^12 ∧
      ∀ j, aff (P i) + aff (marks pts i j) ≠ 0 ∧ aff (P i) - aff (marks pts i j) ≠ 0 ∧ ‖g (markedX (aff (P i) + aff (marks pts i j)))‖ < (p:ℝ)^12 ∧
           ‖g (markedX (aff (P i) - aff (marks pts i j)))‖ < (p:ℝ)^12) ∧
    ∀ i j, ∀ w ∈ slopeWindow (aff (pts i j)) (aff ∘ aux i j),
      aff (P (.inl i)) + w ≠ 0 ∧ ‖g (markedX (aff (P (.inl i)) + w))‖ < (p:ℝ)^12 := by
  intro a P
  have eq : markedX (E := C₀.baseChange K) = gridAffineX C₀ := by
    funext R
    cases R <;> rfl
  rw [eq]
  have sub (i) : orbitDeleted pts i ⊆ hpSlopeWindow pts aux i := by
    intro r hr
    cases i with
    | inr k => simpa [orbitDeleted,hpSlopeWindow] using hr
    | inl k =>
      rcases (orbitDeleted_mem pts k r).mp hr with rfl | ⟨j,rfl|rfl⟩
      · exact hpSlopeWindowZero pts aux _
      · exact hpSlopeWindowSub pts aux k j (by simp [slopeWindow])
      · exact hpSlopeWindowSub pts aux k j (by simp [slopeWindow])
  have old := gridOrbitGood C₀ M g h1 h2 h3 h4 h6 p a1 a2 H mem e Q basis β base t pts aff y (by
    intro h
    obtain ⟨i,r,hr,hb⟩ := (Finset.mem_filter.mp h).2
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,r,sub i hr,hb⟩))
  refine ⟨old.1,old.2,?_⟩
  intro i j w hw
  change w ∈ (↑(slopeWindow (aff (pts i j)) (aff ∘ aux i j)) : Set _) at hw
  rw [← image_slopeWindow] at hw
  obtain ⟨r,hr,rfl⟩ := hw
  have hm := hpSlopeWindowSub pts aux i j (slopeWindow_neg _ _ r hr)
  rw [← map_add, ← sub_neg_eq_add]
  have ho : jetPointMap M g ((gridModelEquiv M.toAffine (C₀.baseChange K) h1 h2 h3 h4 h6).symm
      (aff (P (.inl i) - -r))) ∉ H := fun h =>
    hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl i,-r,hm,h⟩)
  refine ⟨?_,gridOutsideNorm C₀ M g h1 h2 h3 h4 h6 p a1 a2 H mem _ ho⟩
  intro hz
  apply ho
  rw [hz,map_zero,map_zero]
  exact H.zero_mem
#print axioms gridSlopeGood
end Q484.Height
