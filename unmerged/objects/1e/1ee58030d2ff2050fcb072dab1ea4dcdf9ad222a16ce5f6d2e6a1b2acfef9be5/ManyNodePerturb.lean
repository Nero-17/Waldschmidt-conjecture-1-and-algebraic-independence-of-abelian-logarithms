import Q484.JointCrystal.ManyNodeGap
import Q484.JointCrystal.ManyNodePhaseError
noncomputable section
namespace Q484.JointCrystal
open Q484.Compression Q484.Smooth
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N d m : ℕ} [NeZero N]
  (H : AddSubgroup (ι → ZMod N)) [Fintype H]
  (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
  (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
  (hm : m * Nat.card H = d * N ^ Fintype.card ι)

set_option maxHeartbeats 1800000
theorem manyNodePerturb {σ : Type} [Fintype σ] [DecidableEq σ] (full : Finset σ)
    (u : ↥full → ((ι → ℤ) →+ ℂ)) (axis : ι) (M : ℕ)
    (hw : ∀ i, (if i = axis then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (η : ℝ) (hη : 0 < η) :
    let s := gridFrequencySet N d q axis
    let err := fun x : ι → ℤ => (s.card : ℝ)^2 * η *
      (2 * (M : ℝ) + 1)^Fintype.card ι * ∑ i, ‖(x i : ℂ)‖
    ∃ v : ↥full → ((ι → ℤ) →+ ℂ),
      (∀ j, ∀ x, ‖v j x - u j x‖ ≤ err x) ∧
      (∀ j, ∀ R : ℝ, 1 ≤ R → (∀ x ∈ s, ‖u j x‖ + err x ≤ R) →
    (∀ φ : AddChar H ℂ, ∀ k : Fin m,
      ‖v j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q axis r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)‖ ≤ R) ∧
    (∀ φ : AddChar H ℂ, ∀ i k : Fin m, i ≠ k →
      η / 3 ≤ ‖v j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q axis r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val) -
        v j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q axis r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,i)).val)‖)) ∧
    ∀ {T X : Type} [Fintype T] [DecidableEq T]
    (J : ℕ)
    (C : Matrix X (RetainedBox full m J × T) ℂ)
    (R : Matrix (RetainedBox full m J × T) X ℂ)
    (scalar : T → ℂ) (proper : T → σ → ℂ)
    (δ : T → ↥full → ι → ℤ) (a b B L E : ℝ)
    (hC : ∀ i j, ‖C i j‖ ≤ a) (hR : ∀ i j, ‖R i j‖ ≤ b)
    (hB : 0 ≤ B) (hL : 1 ≤ L) (hE : 0 ≤ E)
    (hc : ∀ t, ‖Complex.exp (scalar t)‖ ≤ B)
    (hu : ∀ t j, ‖u j (δ t j)‖ + E ≤ L)
    (hp : ∀ t i, i ∉ full → ‖proper t i‖ ≤ L)
    (he : ∀ t j, err (δ t j) ≤ E)
    (x y : X),
    let z := fun t => (scalar t, atomLinear full u (δ t) (proper t))
    let z' := fun t => (scalar t, atomLinear full v (δ t) (proper t))
    let K := J + full.card * (m-1)
    let A := fun u : T → ℂ × (σ → ℂ) => C *
      Matrix.blockDiagonal (fun t => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun j => Complex.exp (u t).1 * expWeight j)
          (phaseLinear (u t).2)))) * R
    ‖A z' x y - A z x y‖ ≤
      (Fintype.card (RetainedBox full m J × T) : ℝ)^2 * a * b *
        (B * K * (max 1 ((Fintype.card σ : ℝ) * L))^K * E) := by
  intro s err
  choose v hv using fun j => manyNodeGap H q hq hsize hm axis (u j) M hw η hη
  refine ⟨v,fun j => (hv j).1,fun j => (hv j).2.2,?_⟩
  intro T X _ _ J C R scalar proper δ a b B L E hC hR hB hL hE hc hu hp he x y
  exact manyNodePhaseError full m J C R scalar proper u v δ a b B L E hC hR hB hL hE
    hc hu hp (fun t j => ((hv j).1 _).trans (he t j)) x y

end Q484.JointCrystal
