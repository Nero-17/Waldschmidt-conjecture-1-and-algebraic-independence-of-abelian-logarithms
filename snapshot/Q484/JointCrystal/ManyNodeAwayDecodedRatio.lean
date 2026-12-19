import Q484.JointCrystal.ManyNodeAwayDecoded
import Q484.JointCrystal.ManyNodeAwayWeight
import Q484.JointCrystal.ManyNodeDoubleShiftGeometry
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.HeightFull Finset Q484.Height.MarkedUnit NumberField
open Q484.Local Q484.Height.MarkedProjection Real WeierstrassCurve.Affine Q484.AddChange
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
variable {I A₀ A₁ E F K : Type} [LinearOrder I] [Fintype I] [AddCommGroup A₀] [AddCommGroup A₁]
    [AddCommGroup E] [Field F] [NumberField F] [Field K] [Algebra K F] [DecidableEq F]
    {J : I → Type} [∀ i, Fintype (J i)] {d N : ℕ} [NeZero N]
theorem manyNodeAwayDecodedRatio (idx : Fin d ≃ Col I (PairIndex I))
    (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : E →+ (I → A₁))
    (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z))
    (mark : ∀ i, J i → A₁) (aux : ∀ i, J i → Fin 3 → A₁)
    (X₀ : A₀ → F) (X : A₁ → F) (R : FinitePlace F → ℝ)
    (h₀ : ∀ v : FinitePlace F, ManyNodeAwayModel N (fun a => v (X₀ a)) (R v))
    (h : ∀ v : FinitePlace F, ManyNodeAwayModel N (fun a => v (X a)) (R v))

    (W₀ W₁ : WeierstrassCurve.Affine K)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels J i → F)
    (recv : Finset (FinitePlace F)) (M : ℕ) (hm : 0 < M)
    (b c p δ : FinitePlace F → ℝ) (B C P₁ D : ℝ)
    (hb : ∀ v, 0 ≤ b v) (hc : ∀ v, 0 ≤ c v)
    (hp : ∀ v, 0 ≤ p v) (hd : ∀ v, 0 ≤ δ v)
    (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ B)
    (cc : ∀ s, coefficientCost s c (fun _ => 0) ≤ C)
    (cp : ∀ s, coefficientCost s p (fun _ => 0) ≤ P₁)
    (cd : ∀ s, coefficientCost s δ (fun _ => 0) ≤ D)
    

    (bound : ∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let r := y (idx.symm .scalar)
      let dec := curveModelDecode N P₀ Q hQ basis β₀ β (y ∘ idx.symm)
      let z := curveModelMarked N P₀ dec.1
      let a := fun j => (dec.2.1 j).val
      let t := fun j => (dec.2.2 j).val
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • t j = 0) →
      (∀ i, base z i ≠ 0 ∧ v (X (base z i)) ≤ R v) →
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), base z i + w ≠ 0 ∧ v (X (base z i + w)) ≤ R v) →
      (∀ j, t j ≠ 0 ∧ v (X (t j)) ≤ R v) → (∀ j, a j ≠ 0 ∧ v (X₀ (a j)) ≤ R v) →

      let left := gridPhysical (J:=Labels J) (L:=F) W₁ r.val N
        (fun i => φ₁ (combined (base z) (fun _ => t) i)) (fun i j => φ₁ (marks mark i j))
        (vec r z a t) (tor r z a t)
      let right := gridPhysical (J:=NoLabels) (L:=F) W₀ r.val N (fun i => φ₀ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a t (.inr (false,i))) (fun _ j => Empty.elim j)
      (∀ i, v (vec r z a t i) ≤ exp (b v)) ∧
      (∀ x, markedCurveOutputs left x → v x ≤ exp (c v)) ∧
      (∀ x, markedCurveOutputs right x → v x ≤ exp (c v)) ∧
      (Good (base z) mark → ∀ i k, ∃ u t' : F, left.Y i k = u*t' ∧ v u ≤ exp (p v) ∧ v (u⁻¹) ≤ exp (p v) ∧
         log (max 1 (max (v t') (v (t'⁻¹)))) ≤ 66*δ v + 14*log ((v ((M*N:ℕ):F))⁻¹))) :
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ B+C+P₁+66*D+15*log (M*N:ℕ)) ∧
    ∃ bad : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
      (∀ v r, ∑ j, (bad v j r).card ≤ Fintype.card (CurveBoxBlock I) + 15 * ∑ i, Fintype.card (J i)) ∧
      ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y →
        ∀ i, v (manyNodeDoubleRows P₀ Q hQ basis β₀ β idx (manyNodeDoubleSeparated W₀ W₁ base mark φ₀ φ₁ vec tor) y i) ≤ Real.exp (g v) := by

  obtain ⟨g,hg,cg,apply⟩ := manyNodeAwayWeight M N hm (NeZero.pos N) b c p δ B C P₁ D hb hc hp hd cb cc cp cd
  refine ⟨g,hg,cg,manyNodeAwayDecoded idx P₀ Q hQ basis β₀ β base row mark aux X₀ X R h₀ h
    (manyNodeDoubleSeparated W₀ W₁ base mark φ₀ φ₁ vec tor) g recv ?_⟩
  intro v hv y r dec z a t hz ha ht hx win mov fix
  obtain ⟨vec',left,right,unit⟩ := bound v hv y hz ha ht hx win mov fix
  rintro (i|i)
  · exact apply v _ (Good (base z) mark ∧ ∀ j, t j ≠ 0) r.val rfl
      (fun _ => vec') (fun _ => left) (fun hh => unit hh.1) i
  · exact apply v _ (∀ j, a j ≠ 0) r.val rfl
      (fun _ j => vec' (.inr (false,j))) (fun _ => right) (fun _ _ j => Empty.elim j) i
#print axioms manyNodeAwayDecodedRatio
end Q484.JointCrystal
