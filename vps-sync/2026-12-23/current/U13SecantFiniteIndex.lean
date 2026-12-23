import U13SecantContinuity
import Q484.HeightFull.RankStandardTopologyCompact

namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine
open scoped Classical
local instance u13IndexPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem u13SecantSign (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (P B : bernardiFibre W p) (hp : P ≠ 0) (hb : B ≠ 0)
    (eq : bernardiActualX W p.val P = bernardiActualX W p.val B) :
    P = B ∨ P = -B := by
  apply Point.eq_or_eq_neg_of_xRep_eq_xRep
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases B with
    | zero => exact (hb rfl).elim
    | some a b k =>
      change x = a at eq
      rw [Point.xRep_some,Point.xRep_some,eq]

/-- Local constancy needs only one admissible secant at each point outside H. -/
theorem u13_secant_finite_index (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) (H : AddSubgroup (bernardiFibre W p)) :
    letI := rankProjectiveTopology W p
    IsOpen (H : Set (bernardiFibre W p)) → (H : Set (bernardiFibre W p)).Infinite →
    (∀ c : bernardiFibre W p ⧸ H, IsOpen {P | QuotientAddGroup.mk' H P = c}) ∧
      Finite (bernardiFibre W p ⧸ H) ∧ H.FiniteIndex := by
  letI := rankProjectiveTopology W p
  letI : CompactSpace (bernardiFibre W p) := rankStandardTopologyCompact W p hW
  intro hopen hinf
  let q := QuotientAddGroup.mk' H
  have vanishes {P : bernardiFibre W p} (h : P ∈ H) : q P = 0 :=
    (QuotientAddGroup.eq_zero_iff P).mpr h
  have locally : IsLocallyConstant q := by
    apply (IsLocallyConstant.iff_eventually_eq q).mpr
    intro P
    by_cases hP : P ∈ H
    · filter_upwards [hopen.mem_nhds hP] with R hR
      exact (vanishes hR).trans (vanishes hP).symm
    have hp : P ≠ 0 := fun he => hP (he.symm ▸ H.zero_mem)
    obtain ⟨h,hh,avoid⟩ := hinf.exists_notMem_finite
      (Set.finite_singleton (P+P) |>.insert (0 : bernardiFibre W p))
    have h0 : h ≠ 0 := fun he => avoid (Or.inl he)
    have h2 : h ≠ P+P := fun he => avoid (Or.inr he)
    let B := h - P
    have hb : B ≠ 0 := by
      intro e
      have he : h = P := sub_eq_zero.mp e
      exact hP (he ▸ hh)
    have sum : P+B = h := by unfold B; abel
    have sep : bernardiActualX W p.val P ≠ bernardiActualX W p.val B := by
      intro he
      rcases u13SecantSign W p P B hp hb he with eq | eq
      · exact h2 (sum.symm.trans (congrArg (fun x => P+x) eq.symm))
      · exact h0 (sum.symm.trans ((congrArg (fun x => x+B) eq).trans (neg_add_cancel B)))
    have cont : ContinuousAt (fun R => R+B) P :=
      u13_secant_continuity W p hW P B hp hb sep
    have center : P+B ∈ H := sum.symm ▸ hh
    have near : ∀ᶠ R in 𝓝 P, R+B ∈ H := cont.eventually (hopen.mem_nhds center)
    filter_upwards [near] with R hR
    apply add_right_cancel (b := q B)
    rw [← map_add,← map_add,vanishes hR,vanishes center]
  have finite : Finite (bernardiFibre W p ⧸ H) := by
    have range : Set.range q = Set.univ := Set.range_eq_univ.mpr (QuotientAddGroup.mk'_surjective H)
    exact Set.finite_univ_iff.mp (range ▸ locally.range_finite)
  exact ⟨locally.isOpen_fiber,finite,AddSubgroup.finiteIndex_iff_finite_quotient.mpr finite⟩

#print axioms u13_secant_finite_index
end Q484.Height
