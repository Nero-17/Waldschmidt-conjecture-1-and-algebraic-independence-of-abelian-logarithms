import U30_budget
import Q484.Perimeter.Limits
namespace Q484.Perimeter.Scalar
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
open Real
open Q484.Spectral (cartesianLength)
open scoped Classical
theorem u30_marginal_test {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    {s : Set (ℝ × ℝ)} {a b x} (hs : s.Finite) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hx : x ∉ s) (m q : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    (m : ℝ) * log q * (Δ (insert x s) + cartesianLength a b) ≤
      (m : ℝ) * log q * Δ s +
      ((m : ℝ) * log (7 * q) + log (7 * m * (q : ℝ)^2)) * Δ {a,b,x} := by
  letI : NeZero q := ⟨by omega⟩
  letI := (hs.insert x).fintype
  let p : ↥(insert x s) → ℝ × ℝ := Subtype.val
  let V := p ⁻¹' s
  let A : ↥(insert x s) := ⟨a,Set.mem_insert_of_mem x ha⟩
  let B : ↥(insert x s) := ⟨b,Set.mem_insert_of_mem x hb⟩
  let X : ↥(insert x s) := ⟨x,Set.mem_insert _ _⟩
  have hi : Function.Injective p := Subtype.val_injective
  have ap : 0 < Δ (Set.range p) :=
    pos _ (Set.finite_range p) ⟨a,⟨A,rfl⟩,b,⟨B,rfl⟩,hab⟩
  have hv : p '' V = s := by
    ext y
    constructor
    · rintro ⟨i,h,rfl⟩
      exact h
    · intro h
      exact ⟨⟨y,Set.mem_insert_of_mem x h⟩,h,rfl⟩
  let P := G.atSites _ p hi ap
  have law (I : Set ↥(insert x s)) (hn : I.Nonempty) (D : Type) [Fintype D] [Nonempty D] :
      Δ (Set.range p) * log (P.value (fun i => i ∈ I → D) (fullDiagonal I D)) =
      log (Fintype.card D) * Δ (p '' I) := by
    have hl := diag _ p hi ap I hn D
    rw [← mul_div_assoc, ← mul_div_assoc] at hl
    rw [mul_comm (log _)]
    exact (div_left_inj₀ (log_pos (show (1 : ℝ) < 2 by norm_num)).ne').mp hl
  obtain ⟨hn,hd⟩ := u30_budget P (V := V) (a := A) (b := B) (x := X) ha hb hx
    (fun e => hab (congrArg p e)) m q hm hq
  unfold readerValue at hn
  have h1 := fullDiagonal_positive P (insert X V) (Fin m → Fin q)
  have h2 := fullDiagonal_positive P {A,B} (Fin m → Fin q)
  have h3 := fullDiagonal_positive P V (Fin m → Fin q)
  have h4 := fullDiagonal_positive P {A,B,X} (ReaderLabel m q)
  have hl := mul_le_mul_of_nonneg_left (log_le_log (mul_pos h1 h2) hn) ap.le
  rw [log_mul h1.ne' h2.ne', log_mul h3.ne' h4.ne', mul_add, mul_add,
    law (insert X V) ⟨X,Set.mem_insert _ _⟩ (Fin m → Fin q),
    law {A,B} ⟨A,Set.mem_insert _ _⟩ (Fin m → Fin q),
    law V ⟨A,ha⟩ (Fin m → Fin q),
    law {A,B,X} ⟨A,Set.mem_insert _ _⟩ (ReaderLabel m q)] at hl
  have hc : log (Fintype.card (Fin m → Fin q)) = (m : ℝ) * log q := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, log_pow]
  simp only [hc, Set.image_insert_eq, Set.image_singleton, hv,
    show p A = a from rfl, show p B = b from rfl, show p X = x from rfl, pair] at hl
  rw [mul_add]
  rw [← mul_div_assoc, ← add_div] at hd
  have cost := (div_le_div_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2))).mp hd
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right cost
    (pos {a,b,x} (by simp) ⟨a,by simp,b,by simp,hab⟩).le))

theorem u30_marginal {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane 𝕜 Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    {s : Set (ℝ × ℝ)} {a b x} (hs : s.Finite) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hx : x ∉ s) :
    Δ (insert x s) - Δ s ≤ Δ {a,b,x} - cartesianLength a b :=
  twoReaderLimit (C := 7) (by norm_num)
    (u30_marginal_test G diag pos pair hs ha hb hab hx)
end Q484.Perimeter.Scalar
