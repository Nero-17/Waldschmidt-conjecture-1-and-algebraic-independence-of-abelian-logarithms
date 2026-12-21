import Q484.HeightFull.MarkedRowBudget

namespace Q484.HeightFull
open NumberField Q484.Local Q484.Height Q484.Height.MarkedProjection Q484.AddChange Real
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000

variable {I L : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
    [Field L] [NumberField L]

theorem markedActualRow (g₂ g₃ : I → L) (u t : ∀ i, K i → L) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (a : Values (F:=F) K) (ok : Prop) (xp xm : ∀ i, K i → F)
    (geo : ok → (∀ i j, a.U i j = algebraMap L F (u i j)) ∧ ∃
    (h : ∀ i, (markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))).Nonsingular
      (a.W i) (a.W' i/2))
    (k : ∀ i j, (markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))).Nonsingular
      (algebraMap L F (u i j)) (algebraMap L F (t i j)/2)), (∀ i j, a.W i ≠ algebraMap L F (u i j)) ∧
      (∀ i j, (2:ℕ) • Point.some _ _ (k i j) ≠ 0) ∧

      xp = (fun i j => markedX (Point.some _ _ (h i) + Point.some _ _ (k i j))) ∧
      xm = (fun i j => markedX (Point.some _ _ (h i) - Point.some _ _ (k i j))))
    (N : ℕ) (hN : 0 < N)
    (T B : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hx : ok → ∃ j : ℕ, j ≤ N ∧ (j:F) / N = a.X)
    (habs : ok → jointEnvelope (markedAbscissas a xp xm) T)
    (hvec : ok → jointEnvelope (fun z => ∃ i, a.W i = z) T →
      jointEnvelope (fun z => ∃ i, a.B i = z) (B*(1+log N)))
    (c : FinitePlace F → ℝ) (b : InfinitePlace F → ℝ)
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : ∀ v, 0 ≤ c v) (hb : ∀ v, 0 ≤ b v)
    (fixed : ∀ s, coefficientCost s c b ≤ C)
    (fin : ok → ∀ (v : FinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaFinite (markedXs a xp xm) v ∧
      log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤ c v + M * l)
    (arch : ok → ∀ (v : InfinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaInfinite (markedXs a xp xm) v ∧
      log (max 1 (max ‖v.embedding (a.Y i j)‖ ‖v.embedding ((a.Y i j)⁻¹)‖)) ≤ b v + M * l),
    let D := C + M * ((Fintype.card (I ⊕ (Σ i, K i) ⊕ (Σ i, K i)) : ℝ) / 2 * T)
    jointEnvelope (fun z => ∃ j, ratio (point ok a) j = z)
      (7 * ((1 + B + 4*(A+T) + D) * (1+log N))) := by
  obtain ⟨M₀,C₀,hM₀,hC₀,all⟩ := markedActualCurve g₂ g₃ u t
  refine ⟨log M₀ + C₀, add_nonneg (log_nonneg (by exact_mod_cast hM₀)) hC₀,?_⟩
  intro F _ _ _ a ok xp xm geo N hN T B hT hB hx habs hvec c b C M hC hM hc hb fixed fin arch
  refine markedRowBudget a xp xm N hN T (log M₀ + C₀) B hT
    (add_nonneg (log_nonneg (by exact_mod_cast hM₀)) hC₀) hB hx habs ?_ hvec c b C M hC hM hc hb fixed fin arch
  intro hok env
  obtain ⟨hu,h,k,hx',hn,rfl,rfl⟩ := geo hok
  exact (all F a hu h k hx' hn).1 T env

#print axioms markedActualRow
end Q484.HeightFull
