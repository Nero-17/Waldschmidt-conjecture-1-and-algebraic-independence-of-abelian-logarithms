import JActualAppPositiveSum
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1200000

private theorem placedExplicit29 {X S : Type} [Fintype X] [Fintype S]
    (H : OrdinarySystem X) (p : S → X) (D : S → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) (F : ∀ x, Fintype (incidenceBasis p D x)) :
    @OrdinarySystem.value X _ H (incidenceBasis p D) F (incidenceTensor p D V) =
      H.placed p D V := by
  unfold OrdinarySystem.placed
  exact congrArg (fun F' => @OrdinarySystem.value X _ H (incidenceBasis p D) F'
    (incidenceTensor p D V)) (Subsingleton.elim _ _)

theorem actualChainContract29 (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    {X I S : Type} [Fintype X] [Nontrivial X] [Fintype I] [Fintype S]
    (y : X → ℝ × ℝ) (inc : S → X) (sites : I → Fin 4 → X)
    (d : I → Fin 4 → Type) [∀ i j, Fintype (d i j)]
    (B : ∀ i, (∀ j, d i j) → ℂ)
    (D : S → Type) [∀ i, Fintype (D i)] (Z : (∀ i, D i) → ℂ)
    (M : ∀ x, Matrix (incidenceBasis inc D x)
      (∀ i, incidenceBasis (sites i) (d i) x) ℂ)
    (hZ : incidenceTensor inc D Z = contractSites M
      (siteProduct (fun i => incidenceTensor (sites i) (d i) (B i)))) :
    f.cost S (fun j => y (inc j)) D Z ≤
      ∑ i, f.cost (Fin 4) (fun j => y (sites i j)) (d i) (B i) := by
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨H,t,hn⟩ := net.normal f hf X y
  have single (i : I) : f.cost (Fin 4) (fun j => y (sites i j)) (d i) (B i) =
      t * (log (H.placed (sites i) (d i) (B i)) / log 2) := by
    by_cases h : B i = 0
    · obtain ⟨T,ht,a,g,hg⟩ := hf
      rw [h,hg.value,ht.1.zero]
      rw [← placedExplicit29 H (sites i) (d i) 0 (fun x => inferInstance)]
      change a * 0 = t * (log (H.value (incidenceBasis (sites i) (d i)) 0) / log 2)
      rw [H.zero, log_zero, zero_div, mul_zero, mul_zero]
    exact hn.placed _ _ _ h
  have h2 : 0 < log 2 := log_pos (by norm_num)
  by_cases hz : Z = 0
  · subst Z
    obtain ⟨T,ht,a,g,hg⟩ := hf
    rw [hg.value,ht.1.zero,mul_zero]
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨Q,b,hb⟩ := net.normal f ⟨T,ht,a,g,hg⟩ (Fin 4) (fun j => y (sites i j))
    by_cases h : B i = 0
    · rw [h,hg.value,ht.1.zero,mul_zero]
    rw [hb.value _ _ h]
    exact mul_nonneg hb.nonneg (div_nonneg (log_nonneg
      (ordinary_one_le _ h (Q.value (d i)) (Q.value (fun _ => Unit)) (Q.mono _ _) Q.unit)) h2.le)
  rw [hn.placed inc D Z hz]
  have hnz : incidenceTensor inc D Z ≠ 0 := by
    intro h
    apply hz
    funext z
    exact congrFun h (fun _ i => z i.val)
  have hp := zero_lt_one.trans_le (ordinary_one_le _ hnz (H.value (incidenceBasis inc D))
    (H.value (fun _ => Unit)) (H.mono _ _) H.unit)
  have bound := H.mono (incidenceBasis inc D) (fun x => ∀ i, incidenceBasis (sites i) (d i) x)
    M (siteProduct (fun i => incidenceTensor (sites i) (d i) (B i)))
  rw [← hZ, H.mult I (fun i => incidenceBasis (sites i) (d i))
    (fun i => incidenceTensor (sites i) (d i) (B i))] at bound
  have hp' := Finset.prod_ne_zero_iff.mp (hp.trans_le bound).ne'
  have hl := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log hp bound) h2.le) hn.nonneg
  rw [Real.log_prod hp', Finset.sum_div, Finset.mul_sum] at hl
  refine hl.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [single i, placedExplicit29]

#print axioms actualChainContract29
end Q484.Spectral
