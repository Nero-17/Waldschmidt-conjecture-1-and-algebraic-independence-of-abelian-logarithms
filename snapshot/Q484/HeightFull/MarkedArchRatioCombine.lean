import Q484.HeightFull.MarkedArchCurveOrbit
import Q484.HeightFull.MarkedArchRatio
import Q484.HeightFull.MarkedArchAvoid
import Q484.HeightFull.MarkedOrbitWindowReceive
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
variable {L I : Type} [Field L] [NumberField L] {K : I → Type}
  [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
open NumberField Q484.Local Q484.Height.MarkedUnit
theorem markedArchRatioCombine (g₂ g₃ : L) (u t : ∀ i, Labels K i → L) :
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
    let a := coords row.1 row.2.1 row.2.2
    ∀ {T : Type} [AddCommGroup T] (πT : ℂ →+ T) (emb : E →+ T) {ε : ℝ},
    (∀ b, archAway πT emb ε b → ‖τ (markedX (aff b))‖ ≤ exp r) →
    Good P (marks mark) →
    (∀ i, archAway πT emb ε (P i) ∧ ∀ j,
      archAway πT emb ε (P i + marks mark i j) ∧ archAway πT emb ε (P i - marks mark i j)) →
    ∀ {v s : ℝ}, (∀ i, ‖τ (vec row.1 row.2.1 row.2.2 i)‖ ≤ exp v) →
    (∀ i j, ‖τ (a.Y i j)‖ ≤ exp s ∧ ‖τ ((a.Y i j)⁻¹)‖ ≤ exp s) →
    ∀ i, ‖τ (ratio (orbitProjectiveGrid Q basis β idx 1 (projection base mark coords)
      (Multiplicative.ofAdd y)) i)‖ ≤ exp (max (4*(C+r)) (max v s)) := by
  obtain ⟨C,hC,h⟩ := markedArchCurveOrbit g₂ g₃ u t
  refine ⟨C,hC,?_⟩
  intro F _ _ _ r hr N d _ idx Z E _ _ Q basis β base mark aff vec tor hn hu ht inj τ y
    row P coords a T _ πT emb ε hx good away v s hv hs
  have curve := h F r hr idx Q basis β base mark aff vec tor hn hu ht inj τ y
    (fun i => ⟨(good i).1,hx _ (away i).1⟩)
    (fun i j => ⟨fun he => ((good i).2 j).2 (add_eq_zero_iff_eq_neg.mp he),
      fun he => ((good i).2 j).1 (sub_eq_zero.mp he),
      hx _ ((away i).2 j).1,hx _ ((away i).2 j).2⟩)
  have hc : 0 ≤ 4*(C+r) := by positivity
  have hc' : exp (4*(C+r)) ≤ exp (max (4*(C+r)) (max v s)) := Real.exp_le_exp.mpr (le_max_left _ _)
  have hv' : exp v ≤ exp (max (4*(C+r)) (max v s)) :=
    Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hs' : exp s ≤ exp (max (4*(C+r)) (max v s)) :=
    Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))
  refine markedArchRatio Q basis β idx (markedShort g₂ g₃) base mark aff vec tor τ
    (hc.trans (le_max_left _ (max v s))) y ?_
  intro _ _
  exact ⟨fun i => (hv i).trans hv',
    fun i => (curve (a.W i) (.inl ⟨i,rfl⟩)).trans hc',
    fun i => (curve (a.W' i) (.inr (.inl ⟨i,rfl⟩))).trans hc',
    fun i j => (curve ((a.W i - a.U i j)⁻¹) (.inr (.inr ⟨i,j,rfl⟩))).trans hc',
    fun i j => (hs i j).1.trans hs',fun i j => (hs i j).2.trans hs'⟩
#print axioms markedArchRatioCombine
end Q484.HeightFull
