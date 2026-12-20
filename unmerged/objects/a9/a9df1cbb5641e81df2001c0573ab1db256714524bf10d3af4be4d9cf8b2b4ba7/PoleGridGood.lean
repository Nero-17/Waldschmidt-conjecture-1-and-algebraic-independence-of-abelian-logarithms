import Q484.HeightComplex.PoleMarks
import Q484.HeightFull.GridPeriodLog
namespace Q484.Height
open ComplexFactor Q484.Crystal MarkedProjection Q484.Mixed Q484.FourierCut
set_option maxHeartbeats 1800000
theorem hpPoleGridGood {I : Type} [LinearOrder I] [Fintype I] {d N : ℕ} [NeZero N]
    (f : Col I (PairIndex I) ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (P : FW.Periods) (period_eq : ∀ k, Λ k = FW.period P k)
    (E : EllipticChart (Labels (upperMarks (I := I))))
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (u : ℂ →+ H) (emb : G →+ H) (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w)
    (D : ∀ i, Labels (upperMarks (I := I)) i → G)
    (hp : ∀ i j, u (E.q i j) = emb (D i j))
    (y : Fin d → ZMod N) (Q : I ⊕ (Bool × Fin 2) → G) :
    letI := modeLabelsFintype (I := I)
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ η) (twistLiftColumns z t) γ) (columnFlip ∘ f.symm)
    let p := fun j => (gridPoint (residuePoint y) j : ℂ)
    let k := gridPeriodCount I (columnSplit I N (y ∘ f)).1.1.val
    (∀ i, u (((k i : ℂ) * Sum.elim z (fun _ => 0) i + Λ (gridPeriodLift f y i)) / N) = emb (Q i)) →
    (∀ i, ∀ a ∈ hpPoleMarks E i, ∀ r, A.z i p - a ≠ FW.period P r) →
    (∀ i, Q i ≠ 0) ∧ (∀ i j, Q i ≠ D i j ∧ Q i ≠ -D i j) := by
  letI := modeLabelsFintype (I := I)
  intro A p k hq hn
  have h (i) : u (A.z i p) = emb (Q i) := by
    have hz := ((gridPeriodLog f Λ η z t γ y).2 0 0).1 i
    rw [← hq i]
    apply congrArg u
    exact (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N))).mpr ((mul_comm _ _).trans hz)
  have avoid (i) (a : ℂ) (ha : a ∈ hpPoleMarks E i) : emb (Q i) ≠ u a := by
    intro he
    obtain ⟨r,hr⟩ := (exactness (A.z i p-a)).mp (by rw [map_sub,h,he,sub_self])
    exact hn i a ha r (hr.symm.trans (period_eq r))
  refine ⟨fun i he => avoid i 0 (hpPoleOrigin E i) (by rw [he,map_zero,map_zero]),?_⟩
  intro i j
  exact ⟨fun he => avoid i _ (hpPoleSigns E i j).1 (by rw [he,hp]),
    fun he => avoid i _ (hpPoleSigns E i j).2 (by rw [he,map_neg,map_neg,hp])⟩
#print axioms hpPoleGridGood
end Q484.Height


