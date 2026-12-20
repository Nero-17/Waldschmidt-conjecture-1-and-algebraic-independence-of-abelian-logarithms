import Q484.JointCrystal.ManyNodeDoubleRatio
import Q484.JointCrystal.ManyNodeFrameDouble
import Q484.HeightFull.MarkedPhysicalSection
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Local Q484.Crystal Q484.Upper Q484.AddChange
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
theorem doubleGridJoin_row {F I : Type} [Field F] [NumberField F] {J : I → Type}
    (a : Values (F:=F) (Labels J)) (b : Values (F:=F) NoLabels)
    (ok : Prop) {A B : ℝ}
    (ha : jointEnvelope (fun z => ∃ i, ratio (point ok a) i = z) A)
    (hb : jointEnvelope (fun z => ∃ i, ratio (point ok b) i = z) B) :
    jointEnvelope (fun z => ∃ i, ratio (point ok (doubleGridJoin a b)) i = z) (A+B) := by
  obtain ⟨f,r,hf,hr,fin,inf,cost⟩ := ha
  obtain ⟨f',r',hf',hr',fin',inf',cost'⟩ := hb
  refine ⟨fun v => f v + f' v,fun v => r v + r' v,fun v => add_nonneg (hf v) (hf' v),
    fun v => add_nonneg (hr v) (hr' v),?_,?_,?_⟩
  · rintro v z ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := doubleGridJoin_ratio a b ok ok ok (by simp) i
    cases j with
    | inl j => exact (fin v _ ⟨j,hj⟩).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hf' v)))
    | inr j => exact (fin' v _ ⟨j,hj⟩).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf v)))
  · rintro v z ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := doubleGridJoin_ratio a b ok ok ok (by simp) i
    cases j with
    | inl j => exact (inf v _ ⟨j,hj⟩).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hr' v)))
    | inr j => exact (inf' v _ ⟨j,hj⟩).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hr v)))
  · intro s
    simpa only [coefficientCost_add] using add_le_add (cost s) (cost' s)

theorem manyNodeDoubleRow {I E A₀ A₁ F K : Type} {J : I → Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
(W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels J i → F)

    (H₁ H₀ : ℝ)
    (h : ∀ (r : ZMod N) z (a : Fin 2 → A₀) (b : Fin 2 → A₁),
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • b j = 0) →
      let ok := manyNodeDoubleGood base mark r z a b
      let u := gridPhysical (J:=Labels J) (L:=F) W₁ r.val N (fun i => φ₁ (combined (base z) (fun _ => b) i))
        (fun i j => φ₁ (marks mark i j)) (vec r z a b) (tor r z a b)
      let v := gridPhysical (J:=NoLabels) (L:=F) W₀ r.val N (fun i => φ₀ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j)
      jointEnvelope (fun s => ∃ i, ratio (point ok u) i = s) H₁ ∧
      jointEnvelope (fun s => ∃ i, ratio (point ok v) i = s) H₀) :
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (N:=N) (A₀:=A₀) base mark)
    let values := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (K:=K) (F:=F) (N:=N) (J:=J) W₀ W₁ base mark φ₀ φ₁ vec tor)
    ∀ y, jointEnvelope (fun s => ∃ i, ratio (point (keep y) (values y)) i = s) (H₁+H₀) := by
  intro keep values y
  let z := curveModelDecode N P₀ Q hQ basis β₀ β₁ (y ∘ idx.symm)
  have hz : N • curveModelMarked N P₀ z.1 = (y (idx.symm .scalar)).val • P₀ := by
    let t := (columnSplit I N (y ∘ idx.symm)).1
    change N • curveModelMarked N P₀ ((markedCoordinates N P₀ Q hQ).symm (t.1,basis.symm t.2)) = _
    rw [curveModelMarked_coordinates,smul_add,show N • (basis.symm t.2).val = 0 from
      (basis.symm t.2).property,add_zero,smul_comm N t.1.val,hQ]
    rfl
  obtain ⟨left,right⟩ := h _ _ _ _ hz (fun j => (z.2.1 j).property) (fun j => (z.2.2 j).property)
  exact doubleGridJoin_row _ _ _ left right
#print axioms doubleGridJoin_row
#print axioms manyNodeDoubleRow
end Q484.JointCrystal
