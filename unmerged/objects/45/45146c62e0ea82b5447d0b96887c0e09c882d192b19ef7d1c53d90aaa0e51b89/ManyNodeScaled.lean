import Q484.JointCrystal.ManyNodeCompression
import Q484.JointCrystal.ManyNodeEvent

noncomputable section
namespace Q484.JointCrystal
open scoped Classical Kronecker
open Q484.Tensor Q484.Compression Q484.CrystalFull Q484.General Q484.Main Q484.Stopping Q484.Upper
variable {σ J L P η G : Type} [Fintype σ] [DecidableEq σ] [Fintype J] [DecidableEq J]
    [Fintype P] [DecidableEq P] [Fintype L] [Group G]
    {N h aux : ℕ} [NeZero N] (e : Words σ h) (pool : Finset ℕ)
    [inst : ∀ p : ↥pool, Fact p.val.Prime]
    (hqN : aux ∣ N) (hdv : ∀ p : ↥pool, p.val ∣ N)
    (eqns : Set (Words σ h → ℤ))
    (comp : ∀ p : ↥pool, Submodule (ZMod p.val) (Words σ h → ZMod p.val))
    (hc : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val eqns) (comp p))
    (Z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns)
    (act : G →* CoordinateAut (Words σ h) N) (g : G)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000

def manyScaledBound {ι : Type} [DecidableEq ι] [Fintype ι]
    (H : AddSubgroup (ι → ZMod N)) [Fintype H]
    (d : ℕ) (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)] : Prop :=

    let m := d * H.index
    let hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card (ι) := by
      simp [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]
    let hm : m * Nat.card H = d * N ^ Fintype.card (ι) := by
      rw [← hsize,show m = d * H.index from rfl,Nat.mul_assoc]
      exact congrArg (d * ·) H.index_mul_card
    ∀
    (base : J → Fin (tileRows d (∏ i, q i)) → ι → ℤ)
    (z : J → ((ι → ℤ) →+ ℂ))
    (L₀ ε : ℝ) (hL : 1 ≤ L₀) (hε : 0 < ε)
    (hbnd : ∀ j, ∀ φ : AddChar H ℂ, ∀ k : Fin m,
      ‖z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,k)).val)‖ ≤ L₀)
    (hgap : ∀ j, ∀ φ : AddChar H ℂ, ∀ a b : Fin m, a ≠ b →
      ε ≤ ‖z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,b)).val) -
        z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid ι N) hsize hm (φ,a)).val)‖)
    (δ : L → η → J → ι → ℤ) (c : L → η → J → ℂ)
    (indices : L → Finset η) (Q : L → η → Matrix P P ℂ)
    (n : ℕ),
    let X := ((J → H × Fin m) × P)
    let V := fun l => ∑ k ∈ indices l,
      piMatrix (fun j => truncatedProductMatrix (m := m)
        (fun t a => c l k j * gridLabel H (δ l k j) t * z j (δ l k j)^a.val / (a.val.factorial : ℂ))) ⊗ₖ
        Q l k
    let I := Fin (tileRows d (∏ i, q i))
    let A := AddChar (faceBox (fun i => N * q i)) ℂ
    let v := fun l k j (a : A) => c l k j * a (-(signedFaceShift (fun i => N * q i) (δ l k j)))
    let r := fun l k j => (paddedExceptions (fun i => N * q i) (δ l k j) (tileRows d (∏ i, q i))).card
    let cost := fun l =>
      ∑ k ∈ indices l, (∑ j, r l k j * ∏ _j ∈ Finset.univ.erase j, Fintype.card (I × A)) * (Q l k).rank
    let M := fun l (a : J → A) => ∑ k ∈ indices l, (∏ j, v l k j (a j)) • Q l k
    let Y := (P × (J → A)) × (J → I)
    let fee := Finset.univ.sup cost
     ∃ i : Matrix Y X ℂ, ∃ p : Matrix X Y ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ (Fintype.card ((J → H × Fin m) × P) : ℝ) *
        ((∏ _j : J, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) *
        (1 * (((L₀+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) * 1)) ∧
      (∀ x y, ‖p x y‖ ≤ (Fintype.card ((J → H × Fin m) × P) : ℝ) *
        (1 * ∏ _j : J, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) * (L₀ ^ m * 1))) ∧
      ∀ w : List L, w.length ≤ n → (i * (w.map V).prod * p -
        repeatedBlock (J → I) (Matrix.blockDiagonal
          (fun a => (w.map fun l => M l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y - Fintype.card X else 0) + n * fee

theorem manyScaledBound_proof {ι : Type} [DecidableEq ι] [Fintype ι]
    (H : AddSubgroup (ι → ZMod N)) [Fintype H]
    (d : ℕ) (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)] :
    manyScaledBound (J:=J) (L:=L) (P:=P) (η:=η) H d q hq := by
  unfold manyScaledBound
  intro m hsize hm base z L₀ ε hL hε hbnd hgap δ c indices Q n
  intro X V I A v r cost M Y fee
  exact manyNodeCompression H q hq hsize hm base z L₀ ε hL hε hbnd hgap δ c indices Q fee n
    (fun l => Finset.le_sup (f := cost) (Finset.mem_univ l))

theorem manyNodeScaled
    (d : ℕ) (q : Words σ h → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)] :
    let S := samplingSubgroup e pool hqN hdv (fun p => pulledGraph (hc p) (Z p))
    let H := S.map (act g).toAddEquiv.toAddMonoidHom
    manyScaledBound (J:=J) (L:=L) (P:=P) (η:=η) H d q hq := by
  intro S H
  exact manyScaledBound_proof H d q hq

end Q484.JointCrystal


