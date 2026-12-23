import JMapSevenN9ReceivingOffsetCoherence
import Q484.Projection.ProjectiveChartEquiv

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Local
open Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

variable {n N : ℕ} [NeZero N]
local notation "V₉" => (Fin n → ZMod N)
local notation "G₉" => FullGrid (Fin n) N
local notation "C₉" => (Option (Fin n) → V₉)

private theorem n9Partition (P R : V₉ → Prop) (x : G₉) (ok : C₉ → Prop)
    (test : ∀ c, ok c ↔ P (x.2.1 + c none) ∧ ∀ j, R (x.2.2 j + c (some j))) :
    Fintype.card {c // ¬ ok c} +
      Fintype.card {v // P v} * Fintype.card {v // R v} ^ n =
        Fintype.card V₉ ^ (n+1) := by
  have cancelL (v w : V₉) : v + (w - v) = w := by abel
  have cancelR (v w : V₉) : v + w - v = w := by abel
  let back : {v // P v} × (Fin n → {v // R v}) → C₉ :=
    fun y k => match k with
      | none => y.1.val - x.2.1
      | some j => (y.2 j).val - x.2.2 j
  let eqv : {c // ok c} ≃ {v // P v} × (Fin n → {v // R v}) := {
    toFun := fun c => (⟨_,((test c.val).mp c.property).1⟩,
      fun j => ⟨_,((test c.val).mp c.property).2 j⟩)
    invFun := fun y => ⟨back y, (test _).mpr (by
      constructor
      · simpa [back, cancelL, cancelR] using y.1.property
      · intro j
        simpa [back, cancelL, cancelR] using (y.2 j).property)⟩
    left_inv := by
      intro c
      apply Subtype.ext
      funext k
      cases k <;> simp [back, cancelR]
    right_inv := by
      intro y
      apply Prod.ext
      · apply Subtype.ext
        simp [back, cancelL]
      · funext j
        apply Subtype.ext
        simp [back, cancelL] }
  have good := Fintype.card_congr eqv
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at good
  rw [← good, Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le ok),
    Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

variable {K D B I J : Type} [Field K] [Field D] [Field B] [Algebra K D] [Algebra K B]
    {A : AbelianVariety K} (E : VectorExtension A) (σ : D →ₐ[K] B)
    (e : A.variety.left ⟶ space J K) (i : J)

def n9JointHit (y : A.pointsOver B) : Prop :=
  y.toMul.left (⊥ : PrimeSpectrum B) ∈ e ⁻¹ᵁ U K i

def n9JointG (Q : E.ambientPoints D) (a : V₉ →+ E.ambientPoints D) (d : V₉) (m : ℕ) :=
  let hit := fun y => n9JointHit e i (E.project (Over.mk (fieldSpecMap K B)) (receivingPoints E σ y))
  Fintype.card {v : V₉ // hit (m • Q + a v) ∧ hit (a (v + m • d))}

def n9JointBad (Q : E.ambientPoints D) (a : V₉ →+ E.ambientPoints D) (d : V₉) (x : G₉) :=
  Fintype.card {c : C₉ // ¬ (∀ j,
    n9JointHit e i (n9Projected E σ Q a (x + gridTorsionEmbed (Fin n) N c) j) ∧
    n9JointHit e i (n9Projected E σ 0 a (discShear d (x + gridTorsionEmbed (Fin n) N c)) j))}

private theorem n9CardChoice {α : Type} {s t : Fintype α} :
    @Fintype.card α s = @Fintype.card α t :=
  congrArg (@Fintype.card α) (Subsingleton.elim s t)

private theorem n9JointExact (Q : E.ambientPoints D) (a : V₉ →+ E.ambientPoints D)
    (d : V₉) (x : G₉) :
    n9JointBad E σ e i Q a d x + n9JointG E σ e i Q a d x.1.val *
      n9JointG E σ e i Q a d 0 ^ n = Fintype.card V₉ ^ (n+1) := by
  let hit := fun y => n9JointHit e i
    (E.project (Over.mk (fieldSpecMap K B)) (receivingPoints E σ y))
  let row := fun (m : ℕ) (v : V₉) => hit (m • Q + a v) ∧ hit (a (v + m • d))
  let ok := fun c : C₉ => ∀ j,
    n9JointHit e i (n9Projected E σ Q a (x + gridTorsionEmbed (Fin n) N c) j) ∧
    n9JointHit e i (n9Projected E σ 0 a (discShear d (x + gridTorsionEmbed (Fin n) N c)) j)
  have test : ∀ c, ok c ↔ row x.1.val (x.2.1 + c none) ∧
      ∀ j, row 0 (x.2.2 j + c (some j)) := by
    intro c
    simp [ok, row, hit, Option.forall, n9Projected, gridBlock, discShear, gridTorsionEmbed]
  -- The abstract partition uses classical decisions, whereas the concrete
  -- chart tests use finite forall and conjunction decisions.
  refine Eq.trans ?_ (n9Partition (row x.1.val) (row 0) x ok test)
  unfold n9JointBad n9JointG
  refine congrArg₂ Nat.add ?_ (congrArg₂ Nat.mul ?_ (congrArg (fun z : ℕ => z ^ n) ?_))
  · exact n9CardChoice
  · exact n9CardChoice
  · exact n9CardChoice

private theorem n9JointRename (Q P : E.ambientPoints D)
    (a b : V₉ →+ E.ambientPoints D) (d w : V₉) (T : V₉ ≃+ V₉)
    (hw : a w = P - Q) (ht : ∀ v, a (T v) = b v) (m : ℕ) :
    n9JointG E σ e i P b d m = n9JointG E σ e i Q a (T d - w) m := by
  let perm : Equiv.Perm V₉ := {
    toFun := fun v => T v + m • w
    invFun := fun v => T.symm (v - m • w)
    left_inv := by intro v; simp
    right_inv := by intro v; simp }
  unfold n9JointG
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv perm
  intro v
  have h1 : m • Q + a (perm v) = m • P + b v := by
    change m • Q + a (T v + m • w) = _
    rw [map_add, ht, map_nsmul, hw, smul_sub]
    abel
  have h2 : a (perm v + m • (T d - w)) = b (v + m • d) := by
    rw [← ht (v + m • d)]
    apply congrArg a
    change T v + m • w + m • (T d - w) = T (v + m • d)
    rw [map_add, map_nsmul, smul_sub]
    abel
  rw [h1,h2]

/-- Joint chart failures at one receiving map, with one common torsion translate.
No geometric bound on the failures is assumed. -/
theorem n9JointChartCount (Q : I → E.ambientPoints D) (a : I → V₉ →+ E.ambientPoints D)
    (τ : I) (dτ : V₉) (family : N9OffsetFamily E σ Q a τ dτ) :
    ∃ d : I → V₉, d τ = dτ ∧
      (∀ ρ, receivingPoints E σ (Q ρ) - receivingPoints E σ (a ρ (d ρ)) =
        receivingPoints E σ (Q τ) - receivingPoints E σ (a τ dτ)) ∧
      (∀ (ρ : I) (x : G₉) (q : ℕ),
        let H := Fintype.card V₉ ^ (n+1)
        let G := n9JointG E σ e i (Q ρ) (a ρ) (d ρ)
        let bad := n9JointBad E σ e i (Q ρ) (a ρ) (d ρ) x
        bad + G x.1.val * G 0 ^ n = H ∧
        (q * bad ≤ H ↔ q * H ≤ H + q * (G x.1.val * G 0 ^ n))) ∧
      ∀ (ρ κ : I) (w : V₉) (T : V₉ ≃+ V₉), a ρ w = Q κ - Q ρ →
        (∀ v, a ρ (T v) = a κ v) →
        d ρ = T (d κ) - w ∧
        (∀ m, n9JointG E σ e i (Q κ) (a κ) (d κ) m =
          n9JointG E σ e i (Q ρ) (a ρ) (d ρ) m) ∧
        ∀ x, n9JointBad E σ e i (Q κ) (a κ) (d κ) x =
          n9JointBad E σ e i (Q ρ) (a ρ) (d ρ) (n9Rename T w x) := by
  obtain ⟨d,hd,hτ,_,changeRow,_⟩ := family
  refine ⟨d,hτ,hd,?_,?_⟩
  · intro ρ x q H G bad
    have h : bad + G x.1.val * G 0 ^ n = H :=
      n9JointExact E σ e i (Q ρ) (a ρ) (d ρ) x
    refine ⟨h,?_⟩
    have mul : q * (bad + G x.1.val * G 0 ^ n) = q * H := congrArg (fun z => q * z) h
    rw [Nat.mul_add] at mul
    omega
  · intro ρ κ w T hw ht
    have offset := (changeRow ρ κ w T hw ht).1
    have same (m : ℕ) : n9JointG E σ e i (Q κ) (a κ) (d κ) m =
        n9JointG E σ e i (Q ρ) (a ρ) (d ρ) m := by
      rw [offset]
      exact n9JointRename E σ e i (Q ρ) (Q κ) (a ρ) (a κ) (d κ) w T hw ht m
    refine ⟨offset,same,?_⟩
    intro x
    have h := n9JointExact E σ e i (Q κ) (a κ) (d κ) x
    rw [same x.1.val,same 0] at h
    exact Nat.add_right_cancel (h.trans
      (n9JointExact E σ e i (Q ρ) (a ρ) (d ρ) (n9Rename T w x)).symm)

#print axioms n9JointChartCount
end
end Q484.Local
