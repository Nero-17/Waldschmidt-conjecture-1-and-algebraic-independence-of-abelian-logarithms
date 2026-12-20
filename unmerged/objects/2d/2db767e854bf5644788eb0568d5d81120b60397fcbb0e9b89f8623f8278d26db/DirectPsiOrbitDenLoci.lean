import Q484.HeightFull.ChosenManyPsiReindex
import Q484.HeightFull.OrbitShiftSelect
import Q484.JointCrystal.CurveBoxChart
namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal Q484.Height NumberField Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {I F : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F]
    {d N count : ℕ} [NeZero N]
local notation "Grid" => (Fin d → ZMod N)
local notation "Axes" => (I ⊕ (Bool × Fin 2))
theorem psiOrbitDenLoci (e : Fin d ≃ Col I (PairIndex I))
    (recv : Finset (FinitePlace F))
    (locus : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
    (bad : FinitePlace F → Finset Grid)
    (card : ∀ v ∉ recv, ∀ r, ∑ b, (locus v b r).card ≤ count)
    (keep : ∀ v ∉ recv, ∀ y, y ∉ bad v ↔ curveBoxChartKeep e (locus v) y) :
    ∃ loci : FinitePlace F → Grid → Axes → Finset (ZMod N × ZMod N),
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ count) ∧
      (∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) := by
  let pair := fun a : Fin 2 → ZMod N => (a 0,a 1)
  let idx : Axes ≃ CurveBoxBlock I := psiAxisEquiv I
  have read (j : Axes) (x : Grid) : orbitShiftPair e j x = pair (curveBoxPair e (idx j) x) := by
    rcases j with i | ⟨b,i⟩
    · rfl
    · cases b <;> rfl
  refine ⟨fun l x j => (locus l (idx j) (x (e.symm .scalar))).image pair,?_,?_⟩
  · intro l hl x
    refine le_trans (sum_le_sum fun j _ => card_image_le) ?_
    exact le_trans (Equiv.sum_comp idx (fun b => (locus l b (x (e.symm .scalar))).card)).le
      (card l hl _)
  · intro l hl x y hy _ hxy
    have h : ¬ curveBoxChartKeep e (locus l) (x+y) := fun h => (keep l hl _).mpr h hxy
    unfold curveBoxChartKeep at h
    push Not at h
    obtain ⟨b,hb⟩ := h
    refine ⟨idx.symm b,?_⟩
    rw [read,idx.apply_symm_apply]
    apply mem_image_of_mem
    simpa only [Pi.add_apply,hy,add_zero,idx.apply_symm_apply] using hb
#print axioms psiOrbitDenLoci
end Q484.Signed.Direct

