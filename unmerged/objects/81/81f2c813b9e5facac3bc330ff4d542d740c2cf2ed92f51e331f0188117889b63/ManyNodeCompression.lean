import Q484.Compression.OrbitExactBound
noncomputable section
namespace Q484.JointCrystal
open scoped Classical Kronecker
open Q484.Tensor Q484.Compression

variable {ι J L X P η : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    {N d m : ℕ} [NeZero N] (H : AddSubgroup (ι → ZMod N)) [Fintype H]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (ι → ZMod N) = N ^ Fintype.card ι)
    (hm : m * Nat.card H = d * N ^ Fintype.card ι)

set_option maxHeartbeats 1000000 in
theorem manyNodeCompression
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
    (fee n : ℕ) :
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
    (∀ l, cost l ≤ fee) → ∃ i : Matrix Y X ℂ, ∃ p : Matrix X Y ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ (Fintype.card ((J → H × Fin m) × P) : ℝ) *
        ((∏ _j : J, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) *
        (1 * (((L₀+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) * 1)) ∧
      (∀ x y, ‖p x y‖ ≤ (Fintype.card ((J → H × Fin m) × P) : ℝ) *
        (1 * ∏ _j : J, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) * (L₀ ^ m * 1))) ∧
      ∀ w : List L, w.length ≤ n → (i * (w.map V).prod * p -
        repeatedBlock (J → I) (Matrix.blockDiagonal
          (fun a => (w.map fun l => M l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y - Fintype.card X else 0) + n * fee := by
  intro X V I A v r cost M Y hfee
  have h1 : ∀ x y : X, ‖(1 : Matrix X X ℂ) x y‖ ≤ 1 := by
    intro x y
    simp only [Matrix.one_apply]
    split <;> simp
  obtain ⟨i,p,hp,hi,hp₀,hw⟩ := orbit_exact_bound H q hq hsize hm base z L₀ ε hL hε hbnd hgap
    δ c indices Q (Equiv.refl X) (1 : Matrix X X ℂ) 1 (one_mul _) (one_mul _) 1 1 h1 h1 V
    (by intro l; change (V l - V l).rank = 0; rw [sub_self,Matrix.rank_zero])
  refine ⟨i,p,hp,hi,hp₀,fun w hn => ?_⟩
  have h := hw w
  simp only [Matrix.one_mul,Matrix.mul_one] at h
  refine h.trans (Nat.add_le_add le_rfl (le_trans ?_ (Nat.mul_le_mul_right fee hn)))
  clear hn h
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm _ fee]
    exact Nat.add_le_add (hfee l) ih

end Q484.JointCrystal
