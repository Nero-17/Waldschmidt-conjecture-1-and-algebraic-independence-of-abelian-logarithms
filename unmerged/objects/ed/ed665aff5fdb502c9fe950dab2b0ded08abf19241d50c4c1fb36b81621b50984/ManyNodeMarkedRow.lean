import Q484.JointCrystal.ManyNodeDoubleRow
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Local Q484.Crystal Q484.Upper Q484.AddChange
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
def manyNodeMarkedVector {I F : Type} (B : I ⊕ (Bool × Fin 2) → F) : I ⊕ (Bool × Fin 2) → F :=
  doubleGridReplace B (fun i => B (.inr (true,i)))

theorem manyNodeMarkedVector_join {I F : Type} [Field F] {J : I → Type}
    (a : Values (F:=F) (Labels J)) (b : Values (F:=F) NoLabels) :
    doubleGridJoin (J:=J) {a with B := manyNodeMarkedVector a.B} b = doubleGridJoin a b := by
  have eq : doubleGridReplace (manyNodeMarkedVector a.B) b.B = doubleGridReplace a.B b.B := by
    funext i
    rcases i with i|⟨_|_,j⟩ <;> rfl
  simp only [doubleGridJoin,eq]
theorem manyNodeMarkedRow {I E A₀ A₁ F K : Type} {J : I → Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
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
        (fun i j => φ₁ (marks mark i j)) (manyNodeMarkedVector (vec r z a b)) (tor r z a b)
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
  let a := fun j => (z.2.1 j).val
  let b := fun j => (z.2.2 j).val
  let w := curveModelMarked N P₀ z.1
  let r := y (idx.symm .scalar)
  let u := gridPhysical (J:=Labels J) (L:=F) W₁ r.val N (fun i => φ₁ (combined (base w) (fun _ => b) i))
    (fun i j => φ₁ (marks mark i j)) (vec r w a b) (tor r w a b)
  let v := gridPhysical (J:=NoLabels) (L:=F) W₀ r.val N (fun i => φ₀ (a i))
    (fun _ j => Empty.elim j) (fun i => vec r w a b (.inr (false,i))) (fun _ j => Empty.elim j)
  have both := doubleGridJoin_row (J:=J) {u with B := manyNodeMarkedVector u.B} v (keep y) left right
  rw [manyNodeMarkedVector_join] at both
  exact both
#print axioms manyNodeMarkedVector_join
#print axioms manyNodeMarkedRow
end Q484.JointCrystal
