import JMapSevenN9JointChartCount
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
open Finset

private theorem n9OverlapCard {α : Type} (P : α → Prop) [Fintype {x // P x}]
    (s : Finset α) (h : ∀ x, P x ↔ x ∈ s) :
    Fintype.card {x // P x} = s.card := by
  let eqv : {x // P x} ≃ ↥s := Equiv.subtypeEquiv (Equiv.refl α) h
  exact (Fintype.card_congr eqv).trans
    (Fintype.card_coe s)

variable {K D B J : Type} [Field K] [Field D] [Field B] [Algebra K D] [Algebra K B]
    {A : AbelianVariety K} (E : VectorExtension A) (σ : D →ₐ[K] B)
    (e : A.variety.left ⟶ space J K) (i : J)

def n9BaseHit (y : E.ambientPoints D) : Prop :=
  (E.project (Over.mk (fieldSpecMap K D)) y).toMul.left (⊥ : PrimeSpectrum D) ∈ e ⁻¹ᵁ U K i

private theorem n9BaseHit_iff (y : E.ambientPoints D) :
    n9JointHit e i (E.project (Over.mk (fieldSpecMap K B)) (receivingPoints E σ y)) ↔
      n9BaseHit E e i y := by
  change (E.project (Over.mk (fieldSpecMap K D)) y).toMul.left
    ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum B)) ∈ e ⁻¹ᵁ U K i ↔ _
  rw [show (Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum B) =
      (⊥ : PrimeSpectrum D) from Subsingleton.elim _ _]
  rfl

theorem n9AcceptedJointOverlap (Q : E.ambientPoints D) (a : V₉ →+ E.ambientPoints D)
    (d : V₉) (m : ℕ) (x : G₉) (accept : G₉ → Prop) :
    let Bm := univ.filter fun v : V₉ => ¬ n9BaseHit E e i (m • Q + a v)
    let Bzero := univ.filter fun v : V₉ => ¬ n9BaseHit E e i (a v)
    let shifted := univ.filter fun v : V₉ => v + m • d ∈ Bzero
    let y := fun c : C₉ => x + gridTorsionEmbed (Fin n) N c
    let chart := fun c : C₉ => ∀ j,
      n9JointHit e i (n9Projected E σ 0 a (discShear d (y c)) j)
    let reject := univ.filter fun c : C₉ => ¬ accept (y c)
    let lost := univ.filter fun c : C₉ => accept (y c) ∧ ¬ chart c
    let fail := univ.filter fun c : C₉ => ¬ (accept (y c) ∧ chart c)
    (∀ v, v ∈ Bm ∪ shifted ↔ ¬ (
      n9JointHit e i (E.project (Over.mk (fieldSpecMap K B)) (receivingPoints E σ (m • Q + a v))) ∧
      n9JointHit e i (E.project (Over.mk (fieldSpecMap K B)) (receivingPoints E σ (a (v + m • d)))))) ∧
    shifted.card = Bzero.card ∧
    n9JointG E σ e i Q a d m + (Bm ∪ shifted).card = Fintype.card V₉ ∧
    n9JointG E σ e i Q a d m + Bm.card + Bzero.card =
      Fintype.card V₉ + (Bm ∩ shifted).card ∧
    Disjoint reject lost ∧ fail = reject ∪ lost ∧ fail.card = reject.card + lost.card := by
  intro Bm Bzero shifted y chart reject lost fail
  let good := fun v : V₉ =>
    n9JointHit e i (E.project (Over.mk (fieldSpecMap K B)) (receivingPoints E σ (m • Q + a v))) ∧
    n9JointHit e i (E.project (Over.mk (fieldSpecMap K B)) (receivingPoints E σ (a (v + m • d))))
  have hb (v : V₉) : v ∈ Bm ∪ shifted ↔ ¬ good v := by
    simp only [Bm, shifted, Bzero, mem_union, mem_filter, mem_univ, true_and, good,
      n9BaseHit_iff]
    tauto
  have hs : shifted.card = Bzero.card := by
    apply card_bij (fun v _ => v + m • d)
    · exact fun v hv => (mem_filter.mp hv).2
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro v hv
      refine ⟨v - m • d, mem_filter.mpr ⟨mem_univ _, ?_⟩, sub_add_cancel _ _⟩
      rwa [sub_add_cancel]
  have hcount : n9JointG E σ e i Q a d m + (Bm ∪ shifted).card = Fintype.card V₉ := by
    have he : n9JointG E σ e i Q a d m = (univ.filter good).card := by
      unfold n9JointG
      apply n9OverlapCard
      intro v
      exact (show good v ↔ v ∈ univ.filter good by simp)
    have hu : Bm ∪ shifted = univ.filter (fun v => ¬ good v) := by
      ext v
      simp only [hb, mem_filter, mem_univ, true_and]
    rw [he, hu, card_filter_add_card_filter_not, card_univ]
  have hd : Disjoint reject lost := by
    apply disjoint_left.mpr
    intro c hr hl
    exact (mem_filter.mp hr).2 (mem_filter.mp hl).2.1
  have hf : fail = reject ∪ lost := by
    ext c
    simp only [fail, reject, lost, mem_union, mem_filter, mem_univ, true_and]
    tauto
  refine ⟨hb, hs, hcount, ?_, hd, hf, ?_⟩
  · have h := card_union_add_card_inter Bm shifted
    omega
  · exact (congrArg Finset.card hf).trans (card_union_of_disjoint hd)

#print axioms n9AcceptedJointOverlap
end
end Q484.Local
