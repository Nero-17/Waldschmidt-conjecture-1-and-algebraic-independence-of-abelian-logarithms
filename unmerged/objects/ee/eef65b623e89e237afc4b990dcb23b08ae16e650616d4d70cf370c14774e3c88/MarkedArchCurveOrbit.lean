import Q484.HeightFull.MarkedArchCurvePhysical
import Q484.HeightFull.MarkedOrbitWindowReceive
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
variable {L I : Type} [Field L] [NumberField L] {K : I → Type}
  [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
open NumberField Q484.Local Q484.Height.MarkedUnit
theorem markedArchCurveOrbit (g₂ g₃ : L) (u t : ∀ i, Labels K i → L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (r : ℝ), 0 ≤ r →
    ∀ {N d : ℕ} [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
      {Z E : Type} [AddCommGroup Z] [AddCommGroup E] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
      (β : killedBy N E ≃+ ZMod N × ZMod N)
      (base : Z →+ (I → E)) (mark : ∀ i, K i → E)
      (aff : E →+ Point ((markedShort g₂ g₃).baseChange F))
      (vec : ZMod N → Z → (Bool → Fin 2 → E) → Idx → F)
      (tor : ZMod N → Z → (Bool → Fin 2 → E) → ∀ i, Labels K i → F)
      (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
      (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
      (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
      (inj : Function.Injective aff)
      (τ : F →+* ℂ) (y : Fin d → ZMod N),
    let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
    let P := combined (base row.2.1) row.2.2
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    (∀ i, P i ≠ 0 ∧ ‖τ (markedX (aff (P i)))‖ ≤ exp r) →
    (∀ i j,
      P i + marks mark i j ≠ 0 ∧ P i - marks mark i j ≠ 0 ∧
      ‖τ (markedX (aff (P i + marks mark i j)))‖ ≤ exp r ∧
      ‖τ (markedX (aff (P i - marks mark i j)))‖ ≤ exp r) →
    ∀ z, markedCurveOutputs (coords row.1 row.2.1 row.2.2) z → ‖τ z‖ ≤ exp (4*(C+r)) := by
  obtain ⟨C,hC,h⟩ := markedArchCurvePhysical g₂ g₃ u t
  refine ⟨C,hC,?_⟩
  intro F _ _ _ r hr
  intro N d _ idx Z E _ _ Q basis β base mark aff vec tor hn hu ht inj τ y row P coords hx both
  refine h F r hr τ row.1.val N (fun i => aff (P i)) (fun i j => aff (marks mark i j))
    (vec row.1 row.2.1 row.2.2) (tor row.1 row.2.1 row.2.2) ?_ hn hu ht (fun i => (hx i).2) ?_ ?_
  · intro i
    refine ⟨fun e => (hx i).1 (inj (e.trans (map_zero aff).symm)),fun j => ⟨?_,?_⟩⟩
    · exact fun e => (both i j).2.1 (sub_eq_zero.mpr (inj e))
    · intro e
      exact (both i j).1 (add_eq_zero_iff_eq_neg.mpr (inj (e.trans (map_neg aff _).symm)))
  · intro i j
    rw [← map_add]
    exact (both i j).2.2.1
  · intro i j
    rw [← map_sub]
    exact (both i j).2.2.2
#print axioms markedArchCurveOrbit
end Q484.HeightFull
