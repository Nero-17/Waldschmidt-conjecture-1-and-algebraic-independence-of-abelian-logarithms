import JVShiftKernel
import JVShiftDen

namespace JXShiftSampling
open Finset
variable {G : Type*} [Fintype G] [DecidableEq G] {k m M : ℕ}

def badSamples (B : Finset G) (k : ℕ) : Finset (Fin k → G) :=
  univ.filter fun x => ∀ i, x i ∈ B

theorem badSamples_le (B : Finset G) (h : B.card ≤ M) :
    (badSamples B k).card ≤ M ^ k := by
  calc
    (badSamples B k).card = Fintype.card {x : Fin k → G // ∀ i, x i ∈ B} := by
      simp only [badSamples, Fintype.card_subtype]
    _ = B.card ^ k := JTShiftRare.bad_tuple_count B k
    _ ≤ M ^ k := Nat.pow_le_pow_left h k

theorem union_le (B : Fin m → Finset G) (h : ∀ j, (B j).card ≤ M) :
    (univ.biUnion fun j => badSamples (B j) k).card ≤ m * M ^ k := by
  calc
    _ ≤ ∑ j : Fin m, (badSamples (B j) k).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin m, M ^ k := Finset.sum_le_sum fun j _ => badSamples_le (B j) (h j)
    _ = m * M ^ k := by simp

theorem union_strict (B : Fin m → Finset G) (h : ∀ j, (B j).card ≤ M)
    (hsize : m * M ^ k < Fintype.card G ^ k) :
    (univ.biUnion fun j => badSamples (B j) k).card < Fintype.card (Fin k → G) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact lt_of_le_of_lt (union_le B h) hsize
end JXShiftSampling

namespace Q484.JTShiftHom
open scoped Classical

lemma joint_product_den_subrows {ρ : Type*} (rows sub : Finset ρ)
    (hsub : sub ⊆ rows) (P Q : ρ → Prop)
    (h : rows.filter P = rows.filter Q) : sub.filter P = sub.filter Q := by
  apply Finset.filter_congr
  intro r hr
  have hm : r ∈ rows.filter P ↔ r ∈ rows.filter Q := by rw [h]
  simpa only [Finset.mem_filter, hsub hr, true_and] using hm

lemma joint_product_den_subrows_cost {ρ M : Type*} [AddCommMonoid M]
    (rows sub : Finset ρ) (hsub : sub ⊆ rows) (P Q : ρ → Prop)
    (h : rows.filter P = rows.filter Q) (fee : M) (cost : ρ → M) :
    fee + (∑ r ∈ sub.filter P, cost r) = fee + (∑ r ∈ sub.filter Q, cost r) := by
  rw [joint_product_den_subrows rows sub hsub P Q h]

theorem joint_den_fee {K ι τ ρ σ M : Type*} [Field K] [Fintype ι] [AddCommMonoid M]
    (rows : Finset ρ) (terms : σ → Finset τ) (a : σ → τ → K)
    (e : σ → τ → ι → ℕ) (d : σ → ℕ)
    (hd : ∀ s, ∀ t ∈ terms s, ∑ i, e s t i = d s)
    (x : ρ → ι → K) (b : ρ → K) (hb : ∀ r ∈ rows, b r ≠ 0)
    (fee : K → M) (cost : ρ → M) :
    ∃ u : ρ → K, (∀ r ∈ rows, (∏ j ∈ rows, b j) = b r * u r) ∧
      (∀ r ∈ rows, u r ≠ 0) ∧
      ∀ sub : Finset ρ, sub ⊆ rows →
        fee (∏ j ∈ rows, b j) + (∑ r ∈ sub.filter (fun r => ∀ s,
          test (terms s) (a s) (e s) (fun i => u r * x r i) = 0), cost r) =
        fee (∏ j ∈ rows, b j) + (∑ r ∈ sub.filter (fun r => ∀ s,
          test (terms s) (a s) (e s) (x r) = 0), cost r) := by
  obtain ⟨u, hu, hn, he⟩ := joint_product_den_rows rows terms a e d hd x b hb
  refine ⟨u, hu, hn, ?_⟩
  intro sub hs
  exact joint_product_den_subrows_cost rows sub hs _ _ he (fee (∏ j ∈ rows, b j)) cost
end Q484.JTShiftHom
#print axioms Q484.JTShiftHom.joint_den_fee
#print axioms JXShiftSampling.union_strict
