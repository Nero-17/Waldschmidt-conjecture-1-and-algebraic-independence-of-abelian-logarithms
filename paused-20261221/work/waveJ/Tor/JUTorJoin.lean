import JTTorArch
import JSTorJoin
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
variable {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    [Fintype (fwPointKernel A s N)]

open Finset
theorem fwArchBad_power_budget {Idx : Type} (b : Idx → (Over.mk s ⟶ A.variety))
    (height : Idx → (Over.mk s ⟶ A.variety) → ℝ)
    (C ε : ℝ) (hc : 0 ≤ C)
    (cover : ∀ j, ∃ T : Finset (Over.mk s ⟶ A.variety),
      (∀ x : Over.mk s ⟶ A.variety, x ^ N = b j ^ N →
        height j x ≤ 1 / (N : ℝ) → x ∈ T) ∧
      (T.card : ℝ) ≤ C * (N : ℝ) ^ (-ε) * Fintype.card (fwPointKernel A s N)) :
    ∃ P : ℕ, (∀ j, (fwArchBad A s N (b j) (height j)).card ≤ P) ∧
      (P : ℝ) / Fintype.card (fwPointKernel A s N) ≤ C * (N : ℝ) ^ (-ε) :=
  fwArchBad_bound A s N b height _ (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) cover

theorem fwMarkedSample_arch_actual
    {Row F I : Type} [Fintype Row] [Fintype F] [Fintype I]
    [Nonempty (fwPointKernel A s N)] [DecidableEq Row] [DecidableEq (fwPointKernel A s N)]
    {n : ℕ} (v : Row ≃ (Fin (n+1) → fwPointKernel A s N))
    (i : F → Fin (n+1)) (j : I → Fin (n+1))
    (L₀ c d M g C : ℕ) (hg : 0 < g) (hn : 0 < N)
    (size : Fintype.card (fwPointKernel A s N) = N^(2*g))
    (P : (Fin (g+1) → fwPointKernel A s N) → Prop)
    (hc : (univ.filter P).card * N^2 ≤ C * Fintype.card (fwPointKernel A s N) ^ (g+1))
    (B : F → Finset (fwPointKernel A s N)) (hb : ∀ t, (B t).card ≤ M)
    (b : I → (Over.mk s ⟶ A.variety))
    (height : I → (Over.mk s ⟶ A.variety) → ℝ)
    (R : ℝ) (hr : 0 ≤ R)
    (cover : ∀ t, ∃ T : Finset (Over.mk s ⟶ A.variety),
      (∀ x : Over.mk s ⟶ A.variety, x ^ N = b t ^ N →
        height t x ≤ 1 / (N : ℝ) → x ∈ T) ∧
      (T.card : ℝ) ≤ R * (N : ℝ) ^ (2 * (g - 1)))
    (geom : (((n+1 : ℕ) : ℝ) * C * (L₀ : ℝ) ^ (g + 1) + (L₀ : ℝ) ^ 2) * 3 < (N : ℝ)^2)
    (hf : (Fintype.card F : ℝ) * (L₀ : ℝ)^c * ((M : ℝ) / Fintype.card (fwPointKernel A s N))^c < 1 / 3)
    (hi : (Fintype.card I : ℝ) * (L₀ : ℝ)^d * (R / (N : ℝ)^2)^d < 1 / 3) :
    ∃ x : Fin L₀ → Row, (∀ t : fwIndex n g L₀, x ∉ fwIncEvent v P t) ∧ Function.Injective x ∧
      (∀ t, (univ.filter (fun k => v (x k) (i t) ∈ B t)).card < c) ∧
      (∀ t, (univ.filter (fun k => v (x k) (j t) ∈ fwArchBad A s N (b t) (height t))).card < d) := by
  obtain ⟨p, hp, hratio⟩ := fwArchBad_real_rate A s N b height hg hn hr size cover
  refine fwMarkedSample_actual v i j L₀ c d M N g C hg size P hc B
    (fun t => fwArchBad A s N (b t) (height t)) hb (R / (N : ℝ)^2)
    (div_nonneg hr (sq_nonneg _)) ?_ geom hf hi
  intro t
  have hpos : (0 : ℝ) < Fintype.card (fwPointKernel A s N) := by positivity
  exact (Nat.cast_le.mpr (hp t)).trans ((div_le_iff₀ hpos).mp hratio)
end Q484.Local
