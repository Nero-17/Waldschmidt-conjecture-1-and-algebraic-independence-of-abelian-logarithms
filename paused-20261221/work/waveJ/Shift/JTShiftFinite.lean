import JSTorFinite
import JSShiftMarked
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Finset

variable {K E : Type} [Field K] [Field E]
    (V : AbelianVariety K) (p : Spec (.of E) ⟶ Spec (.of K))
    {Grid F : Type} [Fintype Grid] (N : ℕ)
    (label : F → Grid → ↥(fwPointKernel V p N))
    (inj : ∀ t, Function.Injective (label t))
    (base : F → (Over.mk p ⟶ V.variety))
    (Z : F → Set (Over.mk p ⟶ V.variety))
    (B : F → Finset Grid)
    (cover : ∀ t, ∀ x ∈ B t, (label t x).val * base t ∈ Z t)
    (M : ℕ)
    (count : ∀ t, ∃ T : Finset (Over.mk p ⟶ V.variety),
      (∀ y : Over.mk p ⟶ V.variety, y ^ N = (base t) ^ N → y ∈ Z t → y ∈ T) ∧ T.card ≤ M)

include inj cover count in
theorem jt_shift_finite_card (t : F) : (B t).card ≤ M := by
  obtain ⟨T, hT, hc⟩ := count t
  refine le_trans ?_ hc
  apply Finset.card_le_card_of_injOn (fun x => (label t x).val * base t)
  · intro x hx
    exact hT _ (fwPoint_translate_pow V p N (base t) (label t x)) (cover t x hx)
  · exact ((fwPoint_translate_injective V p N (base t)).comp (inj t)).injOn

include inj cover count in
theorem jt_shift_finite_risk [Fintype F] [Nonempty Grid] (L H c : ℕ) (a : ℝ)
    (hN : (3:ℝ) ≤ N) (tf : (Fintype.card F : ℝ) ≤ (N:ℝ)^a)
    (finite : M*N^2 ≤ H*Fintype.card Grid)
    (lf : (L:ℝ)*H ≤ (N:ℝ)) (cf : a+1 < 1*(c:ℝ)) (t : F) :
    (Fintype.card F : ℝ) * (L:ℝ)^c * (((B t).card:ℝ)/Fintype.card Grid)^c < 1/3 := by
  have hb := jt_shift_finite_card V p N label inj base Z B cover M count t
  exact shift_bound_risk (Fintype.card F) L (B t).card (Fintype.card Grid) N a H 1 c hN tf
    (shift_finite_ratio N _ _ H hN Fintype.card_pos
      ((Nat.mul_le_mul_right _ hb).trans finite)) (by simpa using lf) cf

include inj cover count in
theorem jt_shift_finite_cost
    {Row Inc I Place X : Type} [Fintype Row] [Fintype Inc]
    [Fintype F] [Fintype I] [Nonempty Grid] [DecidableEq Row] [DecidableEq Grid]
    [Fintype Place] {n : ℕ} (v : Row ≃ (Fin (n+1) → Grid))
    (i : F → Fin (n+1)) (j : I → Fin (n+1))
    (L c P g C H : ℕ) (hg : 0 < g) (size : Fintype.card Grid = N^(2*g))
    (bad : Inc → Finset (Fin L → Row))
    (inc : (∑ t, (bad t).card) * N^2 ≤
      (n+1) * L.choose (g+1) * C * Fintype.card (Fin L → Row))
    (D : I → Finset Grid)
    (hd : ∀ t, (D t).card ≤ P)
    (a b ε J : ℝ) (hN : (3:ℝ) ≤ N)
    (geom : (((n+1 : ℕ) : ℝ) * C * (L : ℝ) ^ (g + 1) + (L : ℝ) ^ 2) * 3 < (N : ℝ)^2)
    (tf : (Fintype.card F : ℝ) ≤ (N:ℝ)^a)
    (ti : (Fintype.card I : ℝ) ≤ (N:ℝ)^b)
    (finite : M*N^2 ≤ H*Fintype.card Grid)
    (infinite : (P:ℝ)/Fintype.card Grid ≤ J*(N:ℝ)^(-ε))
    (lf : (L:ℝ)*H ≤ (N:ℝ)) (li : (L:ℝ)*J ≤ (N:ℝ)^(ε/2))
    (cf : a+1 < 1*(c:ℝ)) (ci : b+1 < ε/2*(c:ℝ))
    (weight : Place → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (adj det aux : (Fin L → Row) → Finset (Fin L) → Place → ℝ)
    (proximity : (Fin L → Row) → X → Place → Fin L → ℝ)
    (A Ecost U : ℝ)
    (cert : ∀ s, (∀ t, s ∉ bad t) → Function.Injective s →
      ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      (∀ w, 0 ≤ adj s t w ∧ 0 ≤ det s t w ∧ 0 ≤ aux s t w) ∧
      (∑ w, weight w * adj s t w) ≤ A ∧ (∑ w, weight w * det s t w) ≤ Ecost ∧
      (∑ w, weight w * aux s t w) ≤ U ∧
      ∀ x w, ∃ k ∈ t, proximity s x w k ≤ adj s t w + det s t w + aux s t w) :
    ∃ s : Fin L → Row, (∀ t, s ∉ bad t) ∧ Function.Injective s ∧
      (∀ t, (univ.filter (fun k => v (s k) (i t) ∈ B t)).card < c) ∧
      (∀ t, (univ.filter (fun k => v (s k) (j t) ∈ D t)).card < c) ∧
      ∃ cost : Place → ℝ, (∑ w, weight w * cost w) ≤
        (L.choose (g+1) : ℝ) * (A+Ecost+U) ∧
      ∀ x w, (univ.filter (fun k => cost w < proximity s x w k)).card ≤ g := by
  exact shift_marked_cost v i j L c M P N g C H hg size bad inc B D
    (jt_shift_finite_card V p N label inj base Z B cover M count) hd
    a b ε J hN geom tf ti finite infinite lf li cf ci weight hw adj det aux proximity
    A Ecost U cert
end Q484.Main
#print axioms Q484.Main.jt_shift_finite_risk
#print axioms Q484.Main.jt_shift_finite_cost
