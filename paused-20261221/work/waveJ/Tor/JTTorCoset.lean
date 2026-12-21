import JSTorArch

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
variable {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    [Fintype (fwPointKernel A s N)]
    (b : Over.mk s ⟶ A.variety)
    (height : (Over.mk s ⟶ A.variety) → ℝ)

noncomputable def fwCosetLow : Finset (Over.mk s ⟶ A.variety) :=
  (fwArchBad A s N b height).image (fun t => t.val * b)

theorem fwCosetLow_mem (x : Over.mk s ⟶ A.variety) :
    x ∈ fwCosetLow A s N b height ↔
      (∃ t : fwPointKernel A s N, t.val * b = x) ∧ height x ≤ 1 / (N : ℝ) := by
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨t, rfl⟩, (Finset.mem_filter.mp ht).2⟩
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩

theorem fwCosetLow_card :
    (fwCosetLow A s N b height).card = (fwArchBad A s N b height).card :=
  Finset.card_image_of_injective _ (fwPoint_translate_injective A s N b)

theorem fwCosetLow_bound {Idx : Type} (base : Idx → (Over.mk s ⟶ A.variety))
    (f : Idx → (Over.mk s ⟶ A.variety) → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ j, ((fwCosetLow A s N (base j) (f j)).card : ℝ) ≤
      r * Fintype.card (fwPointKernel A s N)) :
    ∃ P : ℕ, (∀ j, (fwArchBad A s N (base j) (f j)).card ≤ P) ∧
      (P : ℝ) / Fintype.card (fwPointKernel A s N) ≤ r := by
  simp only [fwCosetLow_card] at h
  obtain ⟨hp, _, hratio⟩ := fwProjectedFloorBudget
    (fun j => fwArchBad A s N (base j) (f j)) r hr h
  exact ⟨_, hp, hratio⟩
end Q484.Local
