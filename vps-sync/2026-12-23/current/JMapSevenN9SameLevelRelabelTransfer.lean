import U3SameLevelRelabel
import U10SameLevelCharacterGrid
import Q484.Division.ReceivingGrid
import Q484.Local.DiscReceivingRows

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Local
open Q484.Geometry Q484.Division Q484.Readout Q484.U3Common Finset
noncomputable section
set_option maxHeartbeats 2400000

variable {n N : ℕ} [NeZero N]
local notation "V₉" => (Fin n → ZMod N)
local notation "G₉" => FullGrid (Fin n) N
local notation "C₉" => (Option (Fin n) → V₉)

def n9Rename (T : V₉ ≃+ V₉) (w : V₉) : Equiv.Perm G₉ where
  toFun x := (x.1, T x.2.1 + x.1.val • w, fun j => T (x.2.2 j))
  invFun x := (x.1, T.symm (x.2.1 - x.1.val • w), fun j => T.symm (x.2.2 j))
  left_inv x := by simp
  right_inv x := by simp

theorem n9Rename_translate (T : V₉ ≃+ V₉) (w : V₉) (x : G₉) (c : C₉) :
    n9Rename T w (x + gridTorsionEmbed (Fin n) N c) =
      n9Rename T w x + gridTorsionEmbed (Fin n) N (T ∘ c) := by
  change (x.1 + 0, T (x.2.1 + c none) + (x.1 + 0).val • w,
    fun j => T (x.2.2 j + c (some j))) =
    (x.1 + 0, T x.2.1 + x.1.val • w + T (c none),
      fun j => T (x.2.2 j) + T (c (some j)))
  simp only [add_zero, map_add, add_right_comm (T x.2.1) (T (c none))]

theorem n9Rename_shear (T : V₉ ≃+ V₉) (w d : V₉) (x : G₉) :
    n9Rename T 0 (discShear d x) = discShear (T d - w) (n9Rename T w x) := by
  change (x.1, T (x.2.1 + x.1.val • d) + x.1.val • (0 : V₉), _) =
    (x.1, T x.2.1 + x.1.val • w + x.1.val • (T d - w), _)
  rw [smul_zero, add_zero, map_add, map_nsmul, smul_sub, add_assoc, add_comm (x.1.val • w),
    sub_add_cancel] <;> rfl

variable {K D L : Type} [Field K] [Field D] [Field L] [Algebra K D] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) (σ : D →ₐ[K] L)

def n9Projected (P : E.ambientPoints D) (b : V₉ →+ E.ambientPoints D) (x : G₉)
    (j : Option (Fin n)) : A.pointsOver L :=
  E.project (Over.mk (fieldSpecMap K L)) (receivingPoints E σ (gridBlock P b x j))

def n9Reject (P : E.ambientPoints D) (b : V₉ →+ E.ambientPoints D)
    (accept : (Option (Fin n) → A.pointsOver L) → Prop) (x : G₉) : ℕ :=
  (univ.filter fun c : C₉ =>
    ¬ accept (n9Projected E σ P b (x + gridTorsionEmbed (Fin n) N c))).card

private theorem n9Count (Q P : E.ambientPoints D) (a b : V₉ →+ E.ambientPoints D)
    (T : V₉ ≃+ V₉) (w : V₉)
    (blocks : ∀ x : G₉, gridBlock Q a (n9Rename T w x) = gridBlock P b x)
    (accept : (Option (Fin n) → A.pointsOver L) → Prop) (x : G₉) :
    n9Reject E σ P b accept x = n9Reject E σ Q a accept (n9Rename T w x) := by
  let U : Equiv.Perm C₉ :=
    ⟨fun c => T ∘ c, fun c => T.symm ∘ c,
      fun c => by funext j; simp, fun c => by funext j; simp⟩
  unfold n9Reject
  apply Finset.card_equiv U
  intro c
  have eq : n9Projected E σ Q a (n9Rename T w x + gridTorsionEmbed (Fin n) N (U c)) =
      n9Projected E σ P b (x + gridTorsionEmbed (Fin n) N c) := by
    change n9Projected E σ Q a (n9Rename T w x + gridTorsionEmbed (Fin n) N (T ∘ c)) = _
    rw [← n9Rename_translate]
    funext j
    unfold n9Projected
    rw [blocks]
  simp only [mem_filter, mem_univ, true_and, eq]

theorem n9SameLevelRelabelTransfer
    (Q P : E.ambientPoints D) (a b : V₉ →+ E.ambientPoints D)
    (h : GridRelabel Q P a b) (d : V₉) :
    ∃ (w : V₉) (T : V₉ ≃+ V₉),
      let R := n9Rename T w
      let R₀ := n9Rename T 0
      let dQ := T d - w
      a w = P - Q ∧ (∀ v, a (T v) = b v) ∧
      a dQ = b d - (P - Q) ∧ Q - a dQ = P - b d ∧
      receivingPoints E σ Q - receivingPoints E σ (a dQ) =
        receivingPoints E σ P - receivingPoints E σ (b d) ∧
      Function.Bijective R ∧ Function.Bijective R₀ ∧
      (∀ x : G₉, (R x).1 = x.1 ∧ (R₀ x).1 = x.1) ∧
      (∀ (x : G₉) (c : C₉), R (x + gridTorsionEmbed (Fin n) N c) =
        R x + gridTorsionEmbed (Fin n) N (T ∘ c)) ∧
      (∀ x : G₉, R₀ (discShear d x) = discShear dQ (R x)) ∧
      (∀ x : G₉, gridBlock Q a (R x) = gridBlock P b x) ∧
      (∀ y : G₉, gridBlock 0 a (R₀ y) = gridBlock 0 b y) ∧
      (∀ x : G₉, gridBlock 0 a (discShear dQ (R x)) = gridBlock 0 b (discShear d x)) ∧
      ∀ (accept : (Option (Fin n) → A.pointsOver L) → Prop) (q : ℕ) (x : G₉),
        n9Reject E σ P b accept x * q = n9Reject E σ Q a accept (R x) * q ∧
        n9Reject E σ 0 b accept x * q = n9Reject E σ 0 a accept (R₀ x) * q ∧
        n9Reject E σ 0 b accept (discShear d x) * q =
          n9Reject E σ 0 a accept (discShear dQ (R x)) * q := by
  obtain ⟨w, ⟨hw,T,ht,_,hp,_⟩, _⟩ := h
  have hm (x : G₉) : gridBlock Q a (n9Rename T w x) = gridBlock P b x := by
    funext j
    cases j with
    | none => exact congrArg (fun z : Fin N × E.ambientPoints D × (Fin n → E.ambientPoints D) =>
        z.2.1) (hp x.1 x.2.1 x.2.2)
    | some j => exact ht (x.2.2 j)
  have hz (x : G₉) : gridBlock 0 a (n9Rename T 0 x) = gridBlock 0 b x := by
    funext j
    cases j with
    | none =>
      change x.1.val • (0 : E.ambientPoints D) + a (T x.2.1 + x.1.val • (0 : V₉)) =
        x.1.val • 0 + b x.2.1
      simp only [smul_zero, add_zero, ht]
    | some j => exact ht (x.2.2 j)
  have hd : a (T d - w) = b d - (P - Q) := by rw [map_sub, ht, hw]
  have hpoint : Q - a (T d - w) = P - b d := by rw [hd]; abel
  refine ⟨w, T, ?_⟩
  dsimp only
  refine ⟨hw, ht, hd, hpoint, ?_, (n9Rename T w).bijective, (n9Rename T 0).bijective,
    fun _ => ⟨rfl,rfl⟩, n9Rename_translate T w, n9Rename_shear T w d, hm, hz, ?_, ?_⟩
  · rw [← map_sub, ← map_sub, hpoint]
  · intro x
    rw [← n9Rename_shear, hz]
  · intro accept q x
    rw [← n9Rename_shear, n9Count E σ Q P a b T w hm accept x,
      n9Count E σ 0 0 a b T 0 hz accept x,
      n9Count E σ 0 0 a b T 0 hz accept (discShear d x)]
    exact ⟨rfl,rfl,rfl⟩

#print axioms n9SameLevelRelabelTransfer
end
end Q484.Local
