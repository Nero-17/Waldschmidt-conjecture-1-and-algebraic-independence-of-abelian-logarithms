import N50_Cells
import Q484.Spectral.LatticeChamberChoice
namespace Q484.Spectral
open MeasureTheory
open scoped Classical

theorem n50_generic {r : ℕ} (x : Fin r → ℝ × ℝ) (hx : Function.Injective x) :
    ∀ᵐ t : ℝ, Function.Injective (fun i => (x i).1 + t * (x i).2) := by
  have h : ∀ᵐ t : ℝ, ∀ i j : Fin r, (x i).1 + t * (x i).2 = (x j).1 + t * (x j).2 → i = j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases he : (x i).2 = (x j).2
    · exact Filter.Eventually.of_forall fun t ht => hx (Prod.ext (by linarith [congrArg (fun z : ℝ => t*z) he]) he)
    · have hne : ∀ᵐ t : ℝ, t ≠ ((x j).1 - (x i).1) / ((x i).2 - (x j).2) :=
        by simp [ae_iff]
      filter_upwards [hne] with t ht
      intro eq
      exact (ht ((eq_div_iff (sub_ne_zero.mpr he)).mpr (by linarith))).elim
  exact h.mono fun _ ht _ _ he => ht _ _ he

theorem n50_chambers {r : ℕ} {J : Type} (P : ∀ R, J → FixedPorts r R)
    (sites : J → Finset (Fin r)) (same : ∀ R j, (P R j).sites = sites j)
    (hne : ∀ j, (sites j).Nonempty) (g : Fin r → ℝ) (hg : Function.Injective g) :
    ∃ star : J → Fin r, ∀ (h : Fin r → ℝ), (∀ i j, g i < g j ↔ h i < h j) →
      ∀ R, ∃ c : PortChoice (P R) h, c.star = star ∧
        (∀ d : PortChoice (P R) h, d.star = star) ∧
        ∀ j i, i ∈ sites j → i ≠ star j → ∀ o : Fin r → Fin R,
          latticePoint h 0 (checkAt i o) < latticePoint h 0 (checkAt (star j) o) := by
  obtain ⟨base⟩ := latticeChamberChoice (P 0) g (fun j => by rw [same]; exact hne j) hg
  refine ⟨base.star,?_⟩
  intro h order R
  have best (j : J) (i : Fin r) (hi : i ∈ sites j) (hn : i ≠ base.star j) :
      h i < h (base.star j) :=
    (order _ _).mp (base.largest j i (by rw [same]; exact hi) hn)
  let c : PortChoice (P R) h :=
    ⟨base.star,fun j => by rw [same, ← same 0 j]; exact base.mem j,
      fun j i hi hn => best j i (by rw [← same R j]; exact hi) hn⟩
  refine ⟨c,rfl,fun d => d.star_eq_of_order c (fun _ _ => Iff.rfl),?_⟩
  intro j i hi hn o
  rw [latticePoint_checkAt,latticePoint_checkAt]
  linarith [best j i hi hn]
#print axioms n50_chambers
end Q484.Spectral
