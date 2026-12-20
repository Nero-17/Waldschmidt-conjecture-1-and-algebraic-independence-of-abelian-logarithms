import Q484.CompareFull.PrincipalNorm
import Q484.CompareFull.InstallBudget
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000

theorem chosenInstallPrice {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) {d d₀ : ℕ} (hd : 0 < d) (hd₀ : 47 ≤ d₀) (A C₀ : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let β := Fin ⌈X m ^ 3⌉₊
    let N := m^k
    let J := jetOrder m
    let L := ⌈(m:ℝ)*R^20⌉₊
    let H := R^2
    let z := (2:ℝ)^((m:ℝ)*R^45)
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let T := L+(collapsedFull P (Fin k → β)).card*(m-1)
    let B := (m:ℝ)^A
    let b := B
    8 ≤ R ∧ 2^22*C₀ ≤ R ∧ Fintype.card (Fin k × β) ≤ ⌈R⌉₊^2 ∧
    (2*⌈R⌉₊^19)*(k*m) ≤ N ∧ 1 ≤ B ∧ 0 ≤ b ∧
      0 ≤ H ∧ 1 ≤ z ∧ 0 < J ∧
      1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H ∧
      (d:ℝ)*(B*m) ≤ Real.exp H ∧ Real.exp ((J:ℝ)*H) ≤ z ∧
      (∀ f : ℕ, f ≤ (J^d*N^d)^Fintype.card (Fin k × β) →
        (f:ℝ)*(Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β) *
          simplexLoss d J B^Fintype.card (Fin k × β)) ≤ z) ∧
      (T:ℝ)*(1+(Fintype.card (P ⊕ (Fin k → β)):ℝ)*
        (Fintype.card (↥(allSelections (Fin k) (β × Fin d)))*(Real.exp H)^Fintype.card (Fin k × β)*b))^T ≤ z ∧
      ∀ n : ℕ, n ≤ 2^(auxU k m/2) →
        max z ((n:ℝ)*(((n:ℝ)*(z*z))*z))+1 ≤ (2:ℝ)^((m:ℝ)*R^d₀) := by
  filter_upwards [principalNorm scale (show 0 < k by omega) d A,
    principalInstallBudget scale hk hd C₀] with i norms bud
  intro m R β N J L H z P T B b
  obtain ⟨hr,hc,hn,hedge,_,hm,hmax,_⟩ := bud
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hB : 1 ≤ B := Real.one_le_rpow hm₁ hA
  have hb : 0 ≤ b := zero_le_one.trans hB
  obtain ⟨hH,hz,hJ,hr',hs,he,hcost,hmask,hend⟩ :=
    norms (B:=B) (b:=b) hB le_rfl hb le_rfl
  refine ⟨hr,hc,hn,hedge,hB,hb,hH,hz,hJ,hr',hs,he,hcost,hmask,?_⟩
  intro n h
  have hu := hend n (Nat.cast_nonneg _) (hmax n h)
  have hr₈ : 8 ≤ R := hr
  have hr₁ : 1 ≤ R := by linarith
  have hv : 1 ≤ (m:ℝ)*R^46 := one_le_mul_of_one_le_of_one_le hm₁ (one_le_pow₀ hr₁)
  have ht : (m:ℝ)*R^46 + 1 ≤ (m:ℝ)*R^d₀ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ hd₀) (Nat.cast_nonneg m))
    rw [pow_succ R 46,← mul_assoc]
    nlinarith only [hv,hr₈]
  refine (add_le_add hu (hz.trans ((le_max_left _ _).trans hu))).trans ?_
  rw [← two_mul,mul_comm]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]
#print axioms chosenInstallPrice
end Q484.CompareFull
