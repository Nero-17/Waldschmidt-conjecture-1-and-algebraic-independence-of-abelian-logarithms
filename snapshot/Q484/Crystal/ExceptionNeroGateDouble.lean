import Mathlib

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open Finset

variable {I J H L : Type} {k : ℕ} [Field L]
    (w : J → Fin k → I × Fin 4) (w₀ : L)
    (Φ M : J → (Fin k → Fin 2) → L)
    (B : J → (Fin k → Fin 2) → H → L)

def doubleWord (p : Bool × J) : Fin k → I × Fin 4 := w p.2

def doubleRow (p : Bool × J) (a : Fin k → Fin 2) : L :=
  if p.1 then (Φ p.2 a - M p.2 a) / (2 * w₀) else (Φ p.2 a + M p.2 a) / 2

def gateColumn (j : J) (h : H) : L := ∑ a, Φ j a * B j a h

def doubleColumn : Bool × J → H → L :=
  gateColumn (doubleRow w₀ Φ M) (fun p => B p.2)

def doubleBaseRead [Fintype J] : (J → L) →ₗ[L] (H → L) where
  toFun x := ∑ j, x j • gateColumn Φ B j
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum, RingHom.id_apply]

theorem doubleColumns (j : J) :
    doubleColumn w₀ Φ M B (false,j) =
      (2 : L)⁻¹ • (gateColumn Φ B j + gateColumn M B j) ∧
    doubleColumn w₀ Φ M B (true,j) =
      (2 * w₀)⁻¹ • (gateColumn Φ B j - gateColumn M B j) := by
  constructor
  · funext h
    simp only [doubleColumn, gateColumn, doubleRow, Bool.false_eq_true, if_false,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · funext h
    simp only [doubleColumn, gateColumn, doubleRow, if_true,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

variable [CharZero L]

theorem doubleRecover (hw : w₀ ≠ 0) (j : J) :
    gateColumn Φ B j = doubleColumn w₀ Φ M B (false,j) +
      w₀ • doubleColumn w₀ Φ M B (true,j) ∧
    gateColumn M B j = doubleColumn w₀ Φ M B (false,j) -
      w₀ • doubleColumn w₀ Φ M B (true,j) := by
  obtain ⟨hp,hq⟩ := doubleColumns w₀ Φ M B j
  rw [hp,hq]
  constructor <;> funext h <;>
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply] <;>
    field_simp <;> ring

theorem doubleSpan (hw : w₀ ≠ 0) :
    Submodule.span L (Set.range (gateColumn Φ B) ∪ Set.range (gateColumn M B)) =
      Submodule.span L (Set.range (doubleColumn w₀ Φ M B)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    let W := Submodule.span L (Set.range (doubleColumn w₀ Φ M B))
    have h (b : Bool) (j : J) : doubleColumn w₀ Φ M B (b,j) ∈ W :=
      Submodule.subset_span ⟨(b,j),rfl⟩
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · rw [(doubleRecover w₀ Φ M B hw j).1]
      exact W.add_mem (h false j) (W.smul_mem _ (h true j))
    · rw [(doubleRecover w₀ Φ M B hw j).2]
      exact W.sub_mem (h false j) (W.smul_mem _ (h true j))
  · apply Submodule.span_le.mpr
    let W := Submodule.span L (Set.range (gateColumn Φ B) ∪ Set.range (gateColumn M B))
    rintro _ ⟨⟨b,j⟩,rfl⟩
    have hp : gateColumn Φ B j ∈ W := Submodule.subset_span (Or.inl ⟨j,rfl⟩)
    have hm : gateColumn M B j ∈ W := Submodule.subset_span (Or.inr ⟨j,rfl⟩)
    cases b
    · rw [(doubleColumns w₀ Φ M B j).1]
      exact W.smul_mem _ (W.add_mem hp hm)
    · rw [(doubleColumns w₀ Φ M B j).2]
      exact W.smul_mem _ (W.sub_mem hp hm)

theorem doubleBalance [DecidableEq I]
    (hΦ : ∀ j a, Φ j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card)
    (hM : ∀ j a, M j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card) :
    ∀ p a, doubleRow w₀ Φ M p a ≠ 0 → ∀ i,
      ((univ.filter fun t => (doubleWord w p t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (doubleWord w p t).1 = i).filter fun t => a t = 1).card := by
  intro p a h
  by_cases hp : Φ p.2 a = 0
  · have hm : M p.2 a ≠ 0 := by
      intro hm
      exact h (by simp [doubleRow,hp,hm])
    exact hM p.2 a hm
  · exact hΦ p.2 a hp

#print axioms doubleColumns
#print axioms doubleRecover
#print axioms doubleSpan
#print axioms doubleBalance
end
end Q484.Crystal.NeroFirstCopy
