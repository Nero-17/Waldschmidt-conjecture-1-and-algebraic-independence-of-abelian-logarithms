import Q484.Unnumbered20.NormalExtend
import Q484.Spectral.EndpointFactor
import Q484.Spectral.StepRestriction
import Q484.Spectral.PlacedInstance
import Q484.Spectral.PlacedPositive
import Q484.Tensor.ProbeImage

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

private theorem u29RepeatedLogContract {s t : ℕ} {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (g : Fin s ⊕ Bool → ℝ) (hn : ∀ j, 0 ≤ g j)
    (bound : v ≤ ∏ k : Fin t × (Fin s ⊕ Bool), g k.2)
    (step : Fin s → ℝ) (last : ℝ)
    (first : g (.inr false) ≤ 1)
    (hs : ∀ j, 0 < g (.inl j) → a * (log (g (.inl j)) / log 2) ≤ step j)
    (hl : 0 < g (.inr true) → a * (log (g (.inr true)) / log 2) ≤ last) :
    a * (log v / log 2) ≤ (t:ℝ) * ((∑ j, step j) + last) := by
  let cost : Fin s ⊕ Bool → ℝ := Sum.elim step (fun b => if b then last else 0)
  have pos (k : Fin t × (Fin s ⊕ Bool)) : 0 < g k.2 := by
    refine (hn _).lt_of_ne ?_
    intro h
    have hz : (∏ i : Fin t × (Fin s ⊕ Bool), g i.2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) h.symm
    exact hv.not_ge (bound.trans_eq hz)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log hv bound) h₂.le) ha).trans ?_
  have hnz : ∀ k ∈ (Finset.univ : Finset (Fin t × (Fin s ⊕ Bool))), g k.2 ≠ 0 :=
    fun k _ => (pos k).ne'
  rw [Real.log_prod hnz, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  simp only [← div_eq_mul_inv]
  trans ∑ k : Fin t × (Fin s ⊕ Bool), cost k.2
  · refine Finset.sum_le_sum fun k _ => ?_
    have h := pos k
    rcases k with ⟨i,j | b⟩
    · exact hs j h
    · cases b
      · exact mul_nonpos_of_nonneg_of_nonpos ha
          (div_nonpos_of_nonpos_of_nonneg (log_nonpos (hn _) first) h₂.le)
      · exact hl h
  · rw [Fintype.sum_prod_type]
    simp [Fintype.sum_sum_type, cost, nsmul_eq_mul, mul_add]

theorem u29_actual_step_contract {s d t : ℕ} {C H : Type}
    [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H] (_hs : 0 < s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (U : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (hm : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v)
    {f : ProbeImage} {x : ExtendedSites s → ℝ × ℝ}
    {G : OrdinarySystem (ExtendedSites s)} {a : ℝ}
    (normal : ProbeNormal f.cost x G a)
    (hne : chainOutput (t := t) M R L ≠ 0) :
    G.value (transferInput s d C H) (chainFactor M R L (.inr false)) ≤ 1 ∧
    f.cost (ChainSites s) (fun i => x (.inl i)) (siteBasis s d t) (chainOutput M R L) ≤
      (t:ℝ) * ((∑ j : Fin s, f.cost (Bool × Bool) (fun i => x (stepSite j i))
        (correctionTarget C H) (actualStep (U j) (A j) (B j))) +
          f.cost (ExtendedSites s) x (transferInput s d C H) (chainFactor M R L (.inr true))) := by
  have first : G.value (transferInput s d C H) (chainFactor M R L (.inr false)) ≤ 1 := by
    rw [← endpointFactorRestriction M R L]
    exact (G.mono _ (fun _ => Unit) _ _).trans_eq (G.unit 1 one_ne_zero)
  refine ⟨first,?_⟩
  rw [normal.placed Sum.inl (siteBasis s d t) _ hne]
  have hv := G.placedPositive Sum.inl (siteBasis s d t) _ hne
  obtain ⟨P,hP⟩ := chainNetwork t M R L
  have bound := G.mono (extendedBasis s d t)
    (fun i => Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) P
    (siteProduct (d := fun _ => transferInput s d C H)
      (fun j : Fin t × (Fin s ⊕ Bool) => chainFactor M R L j.2))
  rw [G.mult (Fin t × (Fin s ⊕ Bool)) (fun _ => transferInput s d C H),
    ← hP, ← normal_insert_units G] at bound
  refine u29RepeatedLogContract (s := s) (t := t) normal.nonneg hv
    (fun j => G.value (transferInput s d C H) (chainFactor M R L j))
    (fun _ => G.nonneg _ _) bound
    (fun j => f.cost (Bool × Bool) (fun i => x (stepSite j i)) (correctionTarget C H)
      (actualStep (U j) (A j) (B j))) _ first ?_ ?_
  · intro j hj
    obtain ⟨X,hX⟩ := stepRestriction M R L j (U j) (A j) (B j) (hm j)
    have step : G.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
        G.placed (stepSite j) (correctionTarget C H) (actualStep (U j) (A j) (B j)) := by
      rw [hX]
      exact G.placeExplicit _ _ _ X _
    have nz : actualStep (U j) (A j) (B j) ≠ 0 := by
      intro hz
      have hp := hj.trans_le step
      rw [hz,probePlacedZero] at hp
      exact lt_irrefl _ hp
    rw [normal.placed (stepSite j) _ _ nz]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (log_le_log hj step)
      (Real.log_nonneg (by norm_num))) normal.nonneg
  · intro hl
    have nz : chainFactor M R L (.inr true) ≠ 0 := by
      intro hz
      change 0 < G.value (transferInput s d C H) (chainFactor M R L (.inr true)) at hl
      rw [hz,G.zero] at hl
      exact lt_irrefl _ hl
    exact (normal.value _ _ nz).symm.le

#print axioms u29_actual_step_contract
end Q484.Unnumbered20
