import JTShiftFinite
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
theorem jv_shift_actual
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
    (incBudget : 6 * ((n+1 : ℕ) : ℝ) * C * (L : ℝ) ^ (g+1) < (N : ℝ)^2)
    (collisionBudget : 6 * (L : ℝ)^2 < (N : ℝ)^2)
    (fTests iTests : ℕ) (enumF : F ↪ Fin fTests) (enumI : I ↪ Fin iTests)
    (hfTests : (fTests : ℝ) ≤ (N : ℝ)^a)
    (hiTests : (iTests : ℝ) ≤ (N : ℝ)^b)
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
  have geom : (((n+1 : ℕ) : ℝ) * C * (L : ℝ) ^ (g + 1) + (L : ℝ) ^ 2) * 3 < (N : ℝ)^2 := by
    linarith only [incBudget, collisionBudget]
  have tf : (Fintype.card F : ℝ) ≤ (N : ℝ)^a := by
    have h : Fintype.card F ≤ fTests := by
      simpa using Fintype.card_le_of_injective enumF enumF.injective
    exact le_trans (by exact_mod_cast h : (Fintype.card F : ℝ) ≤ fTests) hfTests
  have ti : (Fintype.card I : ℝ) ≤ (N : ℝ)^b := by
    have h : Fintype.card I ≤ iTests := by
      simpa using Fintype.card_le_of_injective enumI enumI.injective
    exact le_trans (by exact_mod_cast h : (Fintype.card I : ℝ) ≤ iTests) hiTests
  exact jt_shift_finite_cost V p N label inj base Z B cover M count v i j L c P g C H
    hg size bad inc D hd a b ε J hN geom tf ti finite infinite lf li cf ci
    weight hw adj det aux proximity A Ecost U cert
end Q484.Main
#print axioms Q484.Main.jv_shift_actual
